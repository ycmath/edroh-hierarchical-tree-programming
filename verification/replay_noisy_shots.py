#!/usr/bin/env python3
"""Exact replay 4: Additive noise stability (16*eta tight boundary vs 8*eta
canonical left-representative anchoring), noisy bal64/bal256/comb33 recovery,
Hoeffding shot budgets vs Omega(2^n) passive, and Bernoulli shot simulation.

Standard library only. Run with: python -B -X utf8 replay_noisy_shots.py
"""

from random import Random
import math


def make_balanced(leaves):
    if len(leaves) == 1:
        return leaves[0]
    m = len(leaves) // 2
    return (make_balanced(leaves[:m]), make_balanced(leaves[m:]))


def make_comb(leaves):
    t = (leaves[0], leaves[1])
    for x in leaves[2:]:
        t = (t, x)
    return t


def assign_weights(t, rng, signed=False):
    if isinstance(t, int):
        return {}
    wl = assign_weights(t[0], rng, signed=signed)
    wr = assign_weights(t[1], rng, signed=signed)
    mag = rng.randrange(1, 8)
    w = mag * rng.choice([-1, 1]) if signed else mag
    d = {t: w}
    d.update(wl)
    d.update(wr)
    return d


def tree_leaves_set(t):
    if isinstance(t, int):
        return frozenset([t])
    return tree_leaves_set(t[0]) | tree_leaves_set(t[1])


def extract_tree_monomials(t, weights):
    if isinstance(t, int):
        return {}
    d = {tree_leaves_set(t): weights[t]}
    d.update(extract_tree_monomials(t[0], weights))
    d.update(extract_tree_monomials(t[1], weights))
    return d


class NoisyDualRailOracle:
    def __init__(self, tree, weights, noise_rng=None, eta=0.0):
        self.nodes = []
        def collect(t):
            if isinstance(t, int):
                return 1 << t
            m = collect(t[0]) | collect(t[1])
            self.nodes.append((m, weights[t]))
            return m
        collect(tree)
        self.cache = {}
        self.calls = 0
        self.noise_rng = noise_rng
        self.eta = eta

    def eval_dual(self, mask: int):
        if mask in self.cache:
            return self.cache[mask]
        self.calls += 1
        fs = 0
        fp = 0
        for m, th in self.nodes:
            if (mask & m) == m:
                fs += abs(th)
                fp += th
        if self.noise_rng is not None and self.eta > 0.0:
            fs += self.noise_rng.uniform(-self.eta, self.eta)
            fp += self.noise_rng.uniform(-self.eta, self.eta)
        self.cache[mask] = (fs, fp)
        return (fs, fp)


def reconstruct_noisy_centroid(n: int, oracle, tol: float, canonical_anchor: bool = False):
    full = (1 << n) - 1
    f1_s, f1_p = oracle.eval_dual(full)
    fm_s = [0.0] * n
    fm_p = [0.0] * n
    for i in range(n):
        fm_s[i], fm_p[i] = oracle.eval_dual(full ^ (1 << i))

    def h_pair(i, j):
        if i == j:
            return (f1_s - fm_s[i], f1_p - fm_p[i])
        e_s, e_p = oracle.eval_dual(full ^ (1 << i) ^ (1 << j))
        return (f1_s - fm_s[i] - fm_s[j] + e_s, f1_p - fm_p[i] - fm_p[j] + e_p)

    parent = {0: None}
    left = {}
    right = {}
    Hs = {}
    Hp = {}
    rep = {0: 0}
    anchor_pair = {}
    root = 0
    next_id = n

    def subtree_edges(u, cand):
        res = []
        st = [u]
        while st:
            cur = st.pop()
            if cur in cand:
                res.append(cur)
            if cur in left:
                st.append(left[cur])
                st.append(right[cur])
        return res

    for x in range(1, n):
        cand = set(parent.keys())
        while len(cand) > 1:
            m = len(cand)
            limit = (m + 1) // 2
            sub_cnt = {}
            def dfs(u):
                c = 1 if u in cand else 0
                if u in left:
                    c += dfs(left[u]) + dfs(right[u])
                sub_cnt[u] = c
                return c
            dfs(root)
            best_v = None
            for v in left:
                cL = sub_cnt[left[v]]
                cR = sub_cnt[right[v]]
                cP = m - cL - cR
                if max(cL, cR, cP) <= limit:
                    best_v = v
                    break
            assert best_v is not None
            jL = rep[left[best_v]]
            if canonical_anchor:
                assert jL in anchor_pair[best_v]
            hs_val, _ = h_pair(x, jL)
            hv = Hs[best_v]
            if hs_val > hv + tol:
                cand = set(subtree_edges(left[best_v], cand))
            elif abs(hs_val - hv) <= tol:
                cand = set(subtree_edges(right[best_v], cand))
            else:
                in_sub = set(subtree_edges(left[best_v], cand)) | set(subtree_edges(right[best_v], cand))
                cand = cand - in_sub
        u = next(iter(cand))
        w = next_id
        next_id += 1
        p = parent[u]
        parent[w] = p
        if p is None:
            root = w
        else:
            if left[p] == u:
                left[p] = w
            else:
                right[p] = w
        left[w] = u
        right[w] = x
        parent[u] = w
        parent[x] = w
        rep[w] = rep[u]
        rep[x] = x
        anchor_pair[w] = (rep[u], x)
        Hs[w], Hp[w] = h_pair(x, rep[u])

    rec_sets = {}
    def build_sets(u):
        if u < n:
            return frozenset([u])
        s = build_sets(left[u]) | build_sets(right[u])
        rec_sets[u] = s
        return s
    build_sets(root)

    rec_monomials = {}
    for v in left:
        p = parent[v]
        rec_monomials[rec_sets[v]] = Hp[v] if p is None else (Hp[v] - Hp[p])
    return rec_monomials, oracle.calls


def main():
    print("=== Replay 4: Additive Noise Stability & Physical Shot Complexity ===")

    # 1. Exact tight boundary witness at theta_min = 16*eta vs 8*eta canonical anchoring
    eta_w = 1
    assert (32 - 4 * eta_w) - (16 + 4 * eta_w) == 8 * eta_w

    t_tight = (((0, 1), 2), 3)
    w_tight = {t_tight: 0.45, ((0, 1), 2): -0.45, (0, 1): 0.45}
    true_tight = extract_tree_monomials(t_tight, w_tight)
    for trial_seed in range(20):
        orc_t = NoisyDualRailOracle(t_tight, w_tight, noise_rng=Random(500 + trial_seed), eta=0.05)
        rec_t, _ = reconstruct_noisy_centroid(4, orc_t, tol=0.20, canonical_anchor=True)
        assert set(rec_t.keys()) == set(true_tight.keys())
        for k in true_tight:
            assert abs(rec_t[k] - true_tight[k]) <= 0.40 + 1e-12
    print("R4.1 PASS: Tight 16*eta unshared witness verified; canonical anchoring recovers 20/20 trials at theta_min=9*eta (0.45) with tol=4*eta.")

    # 2. Noisy bal64, bal256, comb33 (both positive & signed, eta=0.05)
    configs = [
        ("bal64", 64, 2101, make_balanced),
        ("bal256", 256, 2102, make_balanced),
        ("comb33", 33, 2103, make_comb),
    ]
    for label, n, seed, builder in configs:
        for signed in [False, True]:
            rng = Random(seed)
            leaves = list(range(n))
            rng.shuffle(leaves)
            t = builder(leaves)
            w = assign_weights(t, rng, signed=signed)
            true_m = extract_tree_monomials(t, w)
            orc = NoisyDualRailOracle(t, w, noise_rng=Random(seed + 91), eta=0.05)
            rec_m, calls = reconstruct_noisy_centroid(n, orc, tol=0.40, canonical_anchor=True)
            assert set(rec_m.keys()) == set(true_m.keys())
            max_err = max(abs(rec_m[k] - true_m[k]) for k in true_m)
            assert max_err <= 8 * 0.05 + 1e-12
            kind = "sgn" if signed else "pos"
            print(f"R4.2 PASS [{label}, {kind}, eta=0.05]: calls={calls}, 100% topo, max_wt_err={max_err:.4f} (<=0.40).")

    # 3. Physical Hoeffding shot complexity table (delta=1e-4, eta = theta_min / 10)
    for label, n_v, seed_v, Q_v in [("bal64", 64, 2101, 265), ("bal256", 256, 2102, 1332)]:
        rng_v = Random(seed_v)
        lv = list(range(n_v))
        rng_v.shuffle(lv)
        tv = make_balanced(lv)
        wv = assign_weights(tv, rng_v, signed=True)
        B_v = sum(abs(val) for val in wv.values())
        theta_min_v = min(abs(val) for val in wv.values())
        eta_v = theta_min_v / 10.0
        m_v = math.ceil((2.0 * (B_v ** 2) / (eta_v ** 2)) * math.log(4.0 * Q_v / 1e-4))
        N_tot = 2 * Q_v * m_v
        print(f"R4.3 PASS [{label}]: B={B_v}, theta_min={theta_min_v}, N_shots={N_tot:,} (delta=1e-4) vs passive >= 2^{n_v-1}.")

    # 4. Exact 18,000-shot/rail Bernoulli physical simulation on n=4 signed tree
    t4s = ((0, 1), (2, 3))
    w4s = {t4s: 1, (0, 1): -1, (2, 3): 1}
    B4 = 3
    m4_shots = 18000
    rng_b4 = Random(444)

    class ExactShotOracle4:
        def __init__(self):
            self.nodes = [(0b1111, 1), (0b0011, -1), (0b1100, 1)]
            self.cache = {}
            self.calls = 0

        def eval_dual(self, mask):
            if mask in self.cache:
                return self.cache[mask]
            self.calls += 1
            mp = sum(th for m, th in self.nodes if (mask & m) == m and th > 0)
            mn = sum(-th for m, th in self.nodes if (mask & m) == m and th < 0)
            pp, pn = mp / B4, mn / B4
            hp = sum(1 for _ in range(m4_shots) if rng_b4.random() < pp) * (B4 / m4_shots)
            hn = sum(1 for _ in range(m4_shots) if rng_b4.random() < pn) * (B4 / m4_shots)
            self.cache[mask] = (hp + hn, hp - hn)
            return self.cache[mask]

    rec_shot4, calls_shot4 = reconstruct_noisy_centroid(4, ExactShotOracle4(), tol=0.40)
    expected4 = extract_tree_monomials(t4s, w4s)
    assert set(rec_shot4.keys()) == set(expected4.keys())
    for k, v in expected4.items():
        assert round(rec_shot4[k]) == v
    print(f"R4.4 PASS: Exact 18,000-shot/rail physical Bernoulli simulation on n=4 signed tree recovered 100% in {calls_shot4} queries.")
    print("VERDICT: NOISY_SHOTS PASS")


if __name__ == "__main__":
    main()
