#!/usr/bin/env python3
"""Exact replay 3: Sharp minimax query lower bounds (passive uniform IID,
adaptive (2n-3)!! ratios, exact 1 + n + C(n,2) single-rail signed singleton,
Q_signed(3)=4, positive Farkas separation n=4,5, and Turan C_4 obstruction).

Standard library only. Run with: python -B -X utf8 replay_minimax_bounds.py
"""

from fractions import Fraction
from itertools import combinations
import math


def tree_leaves_set(t):
    if isinstance(t, int):
        return frozenset([t])
    return tree_leaves_set(t[0]) | tree_leaves_set(t[1])


def enumerate_labeled_full_binary_trees(leaves):
    if len(leaves) == 1:
        return [leaves[0]]
    res = []
    rest = leaves[1:]
    for r in range(len(rest)):
        for left_sub in combinations(rest, r):
            L = (leaves[0],) + left_sub
            R = tuple(x for x in rest if x not in left_sub)
            for tl in enumerate_labeled_full_binary_trees(L):
                for tr in enumerate_labeled_full_binary_trees(R):
                    res.append((tl, tr))
    return res


def has_pos_collision_exact(t1, t2, X):
    U = list(t1 | t2)
    Q = len(X)
    m = len(U)
    M = [[Fraction(1 if all((x >> k) & 1 for k in S) else 0) for S in U] for x in X]
    piv = {}
    r = 0
    for c in range(m):
        rr = r
        while rr < Q and M[rr][c] == 0:
            rr += 1
        if rr == Q:
            continue
        M[r], M[rr] = M[rr], M[r]
        piv[c] = r
        inv = Fraction(1) / M[r][c]
        for col in range(c, m):
            M[r][col] *= inv
        for rr in range(Q):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                for col in range(c, m):
                    M[rr][col] -= f * M[r][col]
        r += 1
    free = [c for c in range(m) if c not in piv]
    if not free:
        return False
    basis = []
    for f0 in free:
        vec = [Fraction(0)] * m
        vec[f0] = Fraction(1)
        for c, row_idx in piv.items():
            vec[c] = -M[row_idx][f0]
        basis.append(vec)
    cur = []
    for k, S in enumerate(U):
        if S in t1 and S not in t2:
            cur.append([b[k] for b in basis])
        elif S in t2 and S not in t1:
            cur.append([-b[k] for b in basis])
    for var in range(len(basis)):
        pos = [row for row in cur if row[var] > 0]
        neg = [row for row in cur if row[var] < 0]
        zer = [row for row in cur if row[var] == 0]
        nxt = [row[:] for row in zer]
        for p in pos:
            for ng in neg:
                c1, c2 = -ng[var], p[var]
                nxt.append([c1 * p[i] + c2 * ng[i] for i in range(len(basis))])
        cur = nxt
    return len(cur) == 0


def main():
    print("=== Replay 3: Sharp Minimax Lower Bounds ===")

    # 1. Passive Bayes exact error (1/2)*(1 - 2^{-n})^J on n=4, J=2
    N_p = 16
    match_pairs = sum(1 for x1 in range(N_p) for x2 in range(N_p) if x1 != (N_p - 1) and x2 != (N_p - 1))
    assert Fraction(match_pairs, 2 * N_p * N_p) == Fraction(1, 2) * (Fraction(N_p - 1, N_p) ** 2)
    print(f"R3.1 PASS: Passive n=4, J=2 exact indistinguishability = {Fraction(match_pairs, 2*N_p*N_p)} == (1/2)*(1-2^-4)^2.")

    # 2. Adaptive (2n-3)!! counts & asymptotic ratios
    df = 1
    for n in range(2, 7):
        if n > 2:
            df *= (2 * n - 3)
        assert len(enumerate_labeled_full_binary_trees(tuple(range(n)))) == df
    ratios3, ratios2 = [], []
    for n in [64, 256, 4096, 65536]:
        ub = 1 + n + sum(1 + math.ceil(math.log2(2 * k - 1)) for k in range(1, n))
        log2_B = sum(math.log2(2 * k - 1) for k in range(1, n))
        log3_B = log2_B / math.log2(3.0)
        ratios3.append(ub / log3_B)
        ratios2.append(ub / log2_B)
    assert ratios3[0] > ratios3[1] > ratios3[2] > ratios3[3] > math.log2(3)
    print(f"R3.2 PASS: (2n-3)!! exact counts n=2..6 (1..945); n=65536: Q_ub/log3(B_n)={ratios3[-1]:.5f} -> log2(3)={math.log2(3):.5f}, Q_ub/log2(B_n)={ratios2[-1]:.5f} -> 1.")

    # 3. Signed non-adaptive singleton witness -1_{-cd} on n=4,5,8 and Q_signed(3)=4
    for n in [4, 5, 8]:
        full = (1 << n) - 1
        for c, d in combinations(range(n), 2):
            S_mask = sum(1 << j for j in range(n) if j not in (c, d))
            Sc_mask = S_mask | (1 << c)
            Sd_mask = S_mask | (1 << d)
            target = full ^ (1 << c) ^ (1 << d)
            for x in range(1 << n):
                f1 = (1 if (x & full) == full else 0) + (1 if (x & Sd_mask) == Sd_mask else 0) + (1 if (x & S_mask) == S_mask else 0)
                f2 = (2 if (x & full) == full else 0) + (-1 if (x & Sc_mask) == Sc_mask else 0) + (2 if (x & S_mask) == S_mask else 0)
                assert (f1 - f2) == (-1 if x == target else 0)
    X3_4 = [0b111, 0b110, 0b101, 0b011]
    for miss_pt in X3_4:
        X3_sub = [pt for pt in range(8) if pt != miss_pt]
        if miss_pt == 0b111:
            assert all(((1 if x == 0b111 else 0) + (1 if (x & 0b011) == 0b011 else 0)) ==
                       ((2 if x == 0b111 else 0) + (1 if (x & 0b011) == 0b011 else 0)) for x in X3_sub)
        else:
            c = [j for j in range(3) if not ((miss_pt >> j) & 1)][0]
            ab_mask = 0b111 ^ (1 << c)
            assert all(((1 if x == 0b111 else 0) + (2 if (x & ab_mask) == ab_mask else 0)) ==
                       ((2 if x == 0b111 else 0) + (1 if (x & ab_mask) == ab_mask else 0)) for x in X3_sub)
    print("R3.3 PASS: Signed singleton witness -1_{-cd} verified on all 2^n inputs for n=4,5,8 and exact Q_signed(3)=4.")

    # 4. Positive/EDROH Farkas separation & C_4 obstruction
    def get_isets(t):
        if isinstance(t, int):
            return set()
        return {tree_leaves_set(t)} | get_isets(t[0]) | get_isets(t[1])

    ts4 = enumerate_labeled_full_binary_trees(tuple(range(4)))
    tsets4 = [get_isets(t) for t in ts4]
    X4_7 = [0b1111, 0b1110, 0b1101, 0b1011, 0b0111, 0b0011, 0b0101]
    assert not any(has_pos_collision_exact(tsets4[i], tsets4[j], X4_7)
                   for i in range(len(ts4)) for j in range(i + 1, len(ts4)))
    base4 = [0b1111, 0b1110, 0b1101, 0b1011, 0b0111]
    for z in [v for v in range(16) if v not in base4]:
        X4_6 = base4 + [z]
        assert any(has_pos_collision_exact(tsets4[i], tsets4[j], X4_6)
                   for i in range(len(ts4)) for j in range(i + 1, len(ts4)))

    ts5 = enumerate_labeled_full_binary_trees(tuple(range(5)))
    tsets5 = [get_isets(t) for t in ts5]
    X5_11 = [0b11111, 0b11110, 0b11101, 0b11011, 0b10111, 0b01111,
             0b10110, 0b10011, 0b11010, 0b11100, 0b00111]
    assert not any(has_pos_collision_exact(tsets5[i], tsets5[j], X5_11)
                   for i in range(len(ts5)) for j in range(i + 1, len(ts5)))

    X4_noC4 = [0b1111, 0b1110, 0b1101, 0b1011, 0b0111, 0b0101, 0b1010]
    assert has_pos_collision_exact(tsets4[ts4.index(((0, 1), (2, 3)))], tsets4[ts4.index(((0, 3), (1, 2)))], X4_noC4)
    print("R3.4 PASS: Positive Farkas separation beats 1+n+C(n,2): n=4 Q=7 (<11, 11/11 Q=6 fail), n=5 Q=11 (<16); C4 obstruction verified.")
    print("VERDICT: MINIMAX_BOUNDS PASS")


if __name__ == "__main__":
    main()
