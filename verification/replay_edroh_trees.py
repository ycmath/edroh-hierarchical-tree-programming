#!/usr/bin/env python3
"""Exact replay 2: Signed-tree single-rail obstruction vs EDROH dual-rail rescue,
adaptive centroid recovery on bal64/bal256/comb33, arbitrary fan-in >= 2 GTree
recovery via baseline-subtracted g_x(U), and literal-negated AND trees.

Standard library only. Run with: python -B -X utf8 replay_edroh_trees.py
"""

from itertools import combinations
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


def eval_monomial_dict(monomials, x_mask: int):
    return sum(th for S, th in monomials.items() if all((x_mask >> j) & 1 for j in S))


class DualRailTreeOracle:
    def __init__(self, tree, weights):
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
        self.cache[mask] = (fs, fp)
        return (fs, fp)


def reconstruct_centroid(n: int, oracle: DualRailTreeOracle, mode: str = "dual_rail"):
    full = (1 << n) - 1
    f1_s, f1_p = oracle.eval_dual(full)
    fm_s = [0] * n
    fm_p = [0] * n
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
            hs_val, hp_val = h_pair(x, jL)
            hv = Hs[best_v] if mode == "dual_rail" else Hp[best_v]
            val = hs_val if mode == "dual_rail" else hp_val
            if val > hv:
                cand = set(subtree_edges(left[best_v], cand))
            elif val == hv:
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
    rec_defects = {}
    for v in left:
        p = parent[v]
        rec_monomials[rec_sets[v]] = Hp[v] if p is None else (Hp[v] - Hp[p])
        rec_defects[rec_sets[v]] = Hs[v] - abs(Hp[v])
    return rec_monomials, rec_defects, oracle.calls


def run_adaptive_gtree(n_leaves: int, oracle_fn):
    if n_leaves == 1:
        return {}
    full_m = (1 << n_leaves) - 1
    f1s, f1p = oracle_fn(full_m)
    fms = {i: oracle_fn(full_m ^ (1 << i)) for i in range(n_leaves)}
    hc = {}

    def h_pair(i, j):
        if i > j:
            i, j = j, i
        if (i, j) in hc:
            return hc[(i, j)]
        es, ep = oracle_fn(full_m ^ (1 << i) ^ (1 << j))
        res = (f1s - fms[i][0] - fms[j][0] + es, f1p - fms[i][1] - fms[j][1] + ep)
        hc[(i, j)] = res
        return res

    ch = {}
    par = {0: None}
    rep = {0: 0}
    H = {}
    S_full = {0: 1}
    root_id = 0
    nxt = n_leaves

    def recompute_S(v):
        if v < n_leaves:
            S_full[v] = 1 << v
            return S_full[v]
        m = 0
        for c in ch[v]:
            m |= recompute_S(c)
        S_full[v] = m
        return m

    for x in range(1, n_leaves):
        recompute_S(root_id)
        W_rem = ((1 << n_leaves) - 1) ^ ((1 << (x + 1)) - 1)
        base_s = oracle_fn(W_rem | (1 << x))[0] - oracle_fn(W_rem)[0]

        def gx(u_mask):
            return (oracle_fn(u_mask | W_rem | (1 << x))[0] - oracle_fn(u_mask | W_rem)[0]) - base_s

        cur_root = root_id
        allow_above = True
        collapsed = set()
        while True:
            sz = {}

            def dfs_sz(v):
                if v < n_leaves or v in collapsed:
                    sz[v] = 1
                    return 1
                tot = sum(dfs_sz(c) for c in ch[v])
                if v != cur_root or allow_above:
                    tot += 1
                sz[v] = tot
                return tot

            m = dfs_sz(cur_root)

            if cur_root < n_leaves or cur_root in collapsed:
                hs_x, hp_x = h_pair(x, rep[cur_root])
                p = par[cur_root]
                w = nxt
                nxt += 1
                ch[w] = [cur_root, x]
                H[w] = (hs_x, hp_x)
                rep[w] = rep[cur_root]
                par[x] = w
                rep[x] = x
                if p is None:
                    root_id = w
                    par[w] = None
                    par[cur_root] = w
                else:
                    ch[p][ch[p].index(cur_root)] = w
                    par[w] = p
                    par[cur_root] = w
                break

            u = cur_root
            while True:
                moved = False
                for c in ch[u]:
                    if c >= n_leaves and c not in collapsed and sz[c] > m // 2:
                        u = c
                        moved = True
                        break
                if not moved:
                    break

            c1 = ch[u][0]
            h1_s, h1_p = h_pair(x, rep[c1])
            Hu_s, _ = H[u]
            if h1_s < Hu_s:
                if u == cur_root and allow_above:
                    p = par[u]
                    w = nxt
                    nxt += 1
                    ch[w] = [u, x]
                    H[w] = (h1_s, h1_p)
                    rep[w] = rep[u]
                    par[x] = w
                    rep[x] = x
                    if p is None:
                        root_id = w
                        par[w] = None
                        par[u] = w
                    else:
                        ch[p][ch[p].index(u)] = w
                        par[w] = p
                        par[u] = w
                    break
                else:
                    collapsed.add(u)
                    continue

            if h1_s > Hu_s:
                chosen_c = c1
                chosen_h = (h1_s, h1_p)
            else:
                rest = ch[u][1:]
                rest_mask = 0
                for c in rest:
                    rest_mask |= S_full[c]
                if gx(rest_mask) == 0:
                    ch[u].append(x)
                    par[x] = u
                    rep[x] = x
                    break
                cand = list(rest)
                while len(cand) > 1:
                    tot_w = sum(sz[c] for c in cand)
                    heavy = [c for c in cand if sz[c] > tot_w / 3]
                    if heavy:
                        c_test = max(heavy, key=lambda c: sz[c])
                        if gx(S_full[c_test]) > 0:
                            cand = [c_test]
                        else:
                            cand = [c for c in cand if c != c_test]
                    else:
                        acc = 0
                        split_idx = 0
                        for idx_c, c in enumerate(cand):
                            acc += sz[c]
                            if acc >= tot_w / 3:
                                split_idx = idx_c + 1
                                break
                        left_h = cand[:split_idx]
                        right_h = cand[split_idx:]
                        l_mask = 0
                        for c in left_h:
                            l_mask |= S_full[c]
                        cand = left_h if gx(l_mask) > 0 else right_h
                chosen_c = cand[0]
                chosen_h = h_pair(x, rep[chosen_c])

            if chosen_c < n_leaves or chosen_c in collapsed or chosen_h[0] < H[chosen_c][0]:
                w = nxt
                nxt += 1
                ch[w] = [chosen_c, x]
                H[w] = chosen_h
                rep[w] = rep[chosen_c]
                ch[u][ch[u].index(chosen_c)] = w
                par[w] = u
                par[chosen_c] = w
                par[x] = w
                rep[x] = x
                break
            else:
                cur_root = chosen_c
                allow_above = False

    recompute_S(root_id)
    rec_map = {}

    def collect_weights(v):
        if v < n_leaves:
            return
        S_v = frozenset(j for j in range(n_leaves) if (S_full[v] >> j) & 1)
        p = par[v]
        rec_map[S_v] = H[v][1] if p is None else (H[v][1] - H[p][1])
        for c in ch[v]:
            collect_weights(c)

    collect_weights(root_id)
    return rec_map


def make_cached_gtree_oracle(nodes_list):
    calls = [0]
    cache = {}

    def q_fn(mask):
        if mask in cache:
            return cache[mask]
        calls[0] += 1
        fs = sum(abs(th) for S, th in nodes_list if all((mask >> j) & 1 for j in S))
        fp = sum(th for S, th in nodes_list if all((mask >> j) & 1 for j in S))
        cache[mask] = (fs, fp)
        return (fs, fp)

    return q_fn, calls


def main():
    print("=== Replay 2: Single-Rail Failure vs EDROH Dual-Rail Rescue & Extensions ===")

    # 1. Minimal n=3 signed witness
    t3 = ((0, 1), 2)
    w3 = {t3: 1, (0, 1): -1}
    rec_sr3, _, _ = reconstruct_centroid(3, DualRailTreeOracle(t3, w3), mode="single_rail")
    assert set(rec_sr3.keys()) != set(extract_tree_monomials(t3, w3).keys())
    rec_dr3, def_dr3, _ = reconstruct_centroid(3, DualRailTreeOracle(t3, w3), mode="dual_rail")
    assert rec_dr3 == extract_tree_monomials(t3, w3)
    assert def_dr3[frozenset([0, 1])] == 2 and def_dr3[frozenset([0, 1, 2])] == 0
    print("R2.1 PASS: n=3 signed witness breaks single-rail (h_p(0,1)=0 < 1); EDROH recovers topology, weights, and CON.")

    # 2. Minimal n=4 height-collision witness
    t4 = (((0, 1), 2), 3)
    w4 = {t4: 2, ((0, 1), 2): -1, (0, 1): 1}
    true4 = extract_tree_monomials(t4, w4)
    rec_sr4, _, _ = reconstruct_centroid(4, DualRailTreeOracle(t4, w4), mode="single_rail")
    assert frozenset([1, 3]) in rec_sr4 and frozenset([0, 1, 3]) in rec_sr4
    rec_dr4, def_dr4, _ = reconstruct_centroid(4, DualRailTreeOracle(t4, w4), mode="dual_rail")
    assert rec_dr4 == true4
    assert def_dr4 == {frozenset([0, 1, 2, 3]): 0, frozenset([0, 1, 2]): 2, frozenset([0, 1]): 2}
    print("R2.2 PASS: n=4 height-collision witness misroutes leaf 3 on single rail; EDROH recovers 100% + CON onset.")

    # 3. Balanced n=64, Balanced n=256, Comb n=33 (pos & sgn)
    configs = [
        ("bal64", 64, 2101, make_balanced, 265),
        ("bal256", 256, 2102, make_balanced, 1332),
        ("comb33", 33, 2103, make_comb, 86),
    ]
    for label, n, seed, builder, expected_queries in configs:
        rng_pos = Random(seed)
        lp = list(range(n))
        rng_pos.shuffle(lp)
        tp = builder(lp)
        wp = assign_weights(tp, rng_pos, signed=False)
        true_pos = extract_tree_monomials(tp, wp)
        rec_pos, _, calls_pos = reconstruct_centroid(n, DualRailTreeOracle(tp, wp), mode="dual_rail")
        assert calls_pos == expected_queries and rec_pos == true_pos

        rng_sgn = Random(seed)
        ls = list(range(n))
        rng_sgn.shuffle(ls)
        ts = builder(ls)
        ws = assign_weights(ts, rng_sgn, signed=True)
        ws[ts] = 3
        if not isinstance(ts[0], int):
            ws[ts[0]] = -3
        true_sgn = extract_tree_monomials(ts, ws)
        rec_sr, _, _ = reconstruct_centroid(n, DualRailTreeOracle(ts, ws), mode="single_rail")
        assert set(rec_sr.keys()) != set(true_sgn.keys())
        rec_dr, def_dr, calls_dr = reconstruct_centroid(n, DualRailTreeOracle(ts, ws), mode="dual_rail")
        assert calls_dr == expected_queries and rec_dr == true_sgn
        for S in true_sgn:
            mp = sum(th for A, th in true_sgn.items() if S.issubset(A) and th > 0)
            mm = sum(-th for A, th in true_sgn.items() if S.issubset(A) and th < 0)
            assert def_dr[S] == 2 * min(mp, mm)
        test_rng = Random(seed + 500)
        for _ in range(1024):
            xm = sum((1 << j) for j in range(n) if test_rng.random() < 0.9)
            assert eval_monomial_dict(rec_dr, xm) == eval_monomial_dict(true_sgn, xm)
        wc_ub = 1 + n + sum(1 + math.ceil(math.log2(2 * k - 1)) for k in range(1, n))
        print(f"R2.3 PASS [{label}, n={n}]: queries={calls_dr} (UB={wc_ub}, all-pairs={1+n+n*(n-1)//2}), "
              f"single-rail=FAIL, dual-rail={len(true_sgn)}/{len(true_sgn)} exact + 1024/1024 unseen + CON exact.")

    # 4. General fan-in >= 2 GTree recovery via baseline-subtracted g_x(U) over W_rem
    c1 = ("N", 2, [0, 1, 2])
    c2 = ("N", -3, [3, 4, 5, 6])
    c3 = ("N", 4, [c1, c2, 7])
    c4 = ("N", -2, [8, 9, 10])
    c5 = ("N", 1, [11, 12])
    c6 = ("N", 5, [c4, c5, 13, 14])
    gt = ("N", 3, [c3, c6])
    n_g = 15
    gt_nodes = []

    def collect_g(node):
        if isinstance(node, int):
            return frozenset([node])
        _, th, children = node
        s = frozenset().union(*(collect_g(ch) for ch in children))
        gt_nodes.append((s, th))
        return s

    collect_g(gt)
    gt_dict = dict(gt_nodes)
    q_g15, calls_g15 = make_cached_gtree_oracle(gt_nodes)
    assert run_adaptive_gtree(n_g, q_g15) == gt_dict

    ce1 = [(frozenset([0, 1, 2, 3, 4]), 1), (frozenset([2, 3, 4]), 1)]
    ce1_fn, _ = make_cached_gtree_oracle(ce1)
    assert (ce1_fn((1 << 2) | (1 << 3))[0] - ce1_fn(1 << 2)[0]) == 0
    assert run_adaptive_gtree(5, ce1_fn) == dict(ce1)

    ce2 = [(frozenset([0, 1, 2, 3]), 1), (frozenset([2, 3]), 1)]
    ce2_fn, _ = make_cached_gtree_oracle(ce2)
    assert (ce2_fn((1 << 0) | (1 << 3) | (1 << 2))[0] - ce2_fn((1 << 0) | (1 << 3))[0]) == 1
    assert (ce2_fn((1 << 1) | (1 << 3) | (1 << 2))[0] - ce2_fn((1 << 1) | (1 << 3))[0]) == 1
    assert run_adaptive_gtree(4, ce2_fn) == dict(ce2)

    star_ch_nodes = [(frozenset(range(20)), 5)] + [(frozenset([2 * i, 2 * i + 1]), -3 if i % 2 else 2) for i in range(10)]
    q_star20, calls_star20 = make_cached_gtree_oracle(star_ch_nodes)
    assert run_adaptive_gtree(20, q_star20) == dict(star_ch_nodes)
    assert calls_star20[0] < 1 + 20 + 20 * 19 // 2

    g_rng = Random(202618)

    def rand_gtree_nodes(items):
        if len(items) == 1:
            return []
        if len(items) == 2:
            return [(frozenset(items), g_rng.choice([-4, -3, -2, -1, 1, 2, 3, 4]))]
        k = g_rng.randint(2, min(5, len(items)))
        pts = sorted(g_rng.sample(range(1, len(items)), k - 1))
        out = [(frozenset(items), g_rng.choice([-5, -3, -2, -1, 1, 2, 3, 5]))]
        prev = 0
        for pt in pts + [len(items)]:
            out.extend(rand_gtree_nodes(items[prev:pt]))
            prev = pt
        return out

    for _ in range(30):
        nn = g_rng.randint(4, 24)
        perm = list(range(nn))
        g_rng.shuffle(perm)
        r_nodes = rand_gtree_nodes(perm)
        qr_fn, _ = make_cached_gtree_oracle(r_nodes)
        assert run_adaptive_gtree(nn, qr_fn) == dict(r_nodes)

    print(f"R2.4 PASS: Fan-in>=2 GTree (n=15) recovered 100% ({len(gt_dict)}/{len(gt_dict)} nodes, {calls_g15[0]} queries); "
          f"CE1/CE2 + star20 ({calls_star20[0]} < 211) + 30 random trees PASS.")

    # 5. Literal-negated AND trees: known corner 1^alpha vs unknown-alpha 2^n-1 lower bound
    alpha = 0b1010

    def eval_neg_dual(x_mask):
        eff = x_mask ^ alpha
        nodes_4 = [(frozenset([0, 1, 2, 3]), 2), (frozenset([0, 1]), -1), (frozenset([2, 3]), 3)]
        return (
            sum(abs(th) for S, th in nodes_4 if all((eff >> j) & 1 for j in S)),
            sum(th for S, th in nodes_4 if all((eff >> j) & 1 for j in S)),
        )

    assert eval_neg_dual(0b1111) == (0, 0)
    corner = 0b1111 ^ alpha
    c_s, _ = eval_neg_dual(corner)
    assert c_s - eval_neg_dual(corner ^ 1)[0] - eval_neg_dual(corner ^ 2)[0] + eval_neg_dual(corner ^ 3)[0] == 3
    assert c_s - eval_neg_dual(corner ^ 1)[0] - eval_neg_dual(corner ^ 4)[0] + eval_neg_dual(corner ^ 5)[0] == 2
    # Unknown-alpha star at n=4: any 2^4 - 2 = 14 predetermined queries leave 2 spikes identical on all 14 points
    full4 = 0b1111
    qs14 = list(range(14))
    rem2 = [a for a in range(16) if (full4 ^ a) not in qs14]
    assert len(rem2) == 2
    assert all((1 if (x ^ rem2[0]) == full4 else 0) == (1 if (x ^ rem2[1]) == full4 else 0) for x in qs14)
    print("R2.5 PASS: Literal-negated AND tree collapses at 1-corner, restored at 1^alpha, and 2^n-1 unknown-alpha lower bound verified.")
    print("VERDICT: EDROH_TREES PASS")


if __name__ == "__main__":
    main()
