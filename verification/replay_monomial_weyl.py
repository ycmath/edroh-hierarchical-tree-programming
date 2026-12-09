#!/usr/bin/env python3
"""Exact replay 1: General monomial Weyl charts, EDROH defect transport,
and depth-(2L+1) reversible Toffoli/ancilla tree realization with readout bounds.

Standard library only. Run with: python -B -X utf8 replay_monomial_weyl.py
"""

from random import Random


def bdot(u: int, v: int) -> int:
    return (u & v).bit_count() & 1


def pm1(bit: int) -> int:
    return -1 if (bit & 1) else 1


def iabs(v: int) -> int:
    return -v if v < 0 else v


def weyl_chart(T, q: int):
    N = 1 << q
    K = [[0] * N for _ in range(N)]
    for u in range(N):
        for x in range(N):
            s = 0
            for y in range(N):
                s += pm1(bdot(u, y ^ x)) * T[y][x]
            K[u][x] = s
    return K


def mat_mul(A, B):
    N = len(A)
    C = [[0] * N for _ in range(N)]
    for i in range(N):
        for k in range(N):
            aik = A[i][k]
            if aik:
                rowC = C[i]
                rowB = B[k]
                for j in range(N):
                    rowC[j] += aik * rowB[j]
    return C


def dual_decode2(w):
    return (w[0] + w[1], w[0] - w[1])


def dual_defect2(w):
    s2, p2 = dual_decode2(w)
    return s2 - iabs(p2)


def dual_mono_step(W, q: int, pi, phi):
    N = 1 << q
    W_next = [[(0, 0) for _ in range(N)] for _ in range(N)]
    for u in range(N):
        for x in range(N):
            px = pi[x]
            src = W[u][px]
            sw = (src[1], src[0]) if bdot(u, x ^ px) else src
            ph = phi[x]
            ph_plus = ph if ph > 0 else 0
            ph_minus = -ph if ph < 0 else 0
            W_next[u][x] = (
                ph_plus * sw[0] + ph_minus * sw[1],
                ph_plus * sw[1] + ph_minus * sw[0],
            )
    return W_next


def main():
    print("=== Replay 1: General Monomial Weyl Execution & Readout Separation ===")
    rng = Random(1801)

    # 1. Right-composition law for arbitrary bijections and non-bijective maps (q=1..4)
    for q in [1, 2, 3, 4]:
        N = 1 << q
        T = [[rng.randint(-4, 4) for _ in range(N)] for _ in range(N)]
        KT = weyl_chart(T, q)
        for trial in range(6):
            if trial < 4:
                pi = list(range(N))
                rng.shuffle(pi)
            else:
                # Non-bijective map pi + zero multipliers
                pi = [rng.randrange(N) for _ in range(N)]
            phi = [rng.choice([-3, -2, -1, 0, 1, 2, 3]) for _ in range(N)]
            U = [[0] * N for _ in range(N)]
            for x in range(N):
                U[pi[x]][x] = phi[x]
            KTU_dense = weyl_chart(mat_mul(T, U), q)
            for u in range(N):
                for x in range(N):
                    rhs = phi[x] * pm1(bdot(u, x ^ pi[x])) * KT[u][pi[x]]
                    assert KTU_dense[u][x] == rhs
    print("R1.1 PASS: K_{T U_{pi,phi}} matches dense matrix product identically for q=1..4 (bijective & non-bijective pi).")

    # 2. Arbitrary-depth monomial word composition & exact EDROH defect transport
    for q, L in [(3, 12), (4, 10)]:
        N = 1 << q
        gates = []
        for step in range(L):
            pi = list(range(N))
            rng.shuffle(pi)
            if step == L // 2:
                phi = [rng.choice([-2, -1, 1, 2]) for _ in range(N)]
            else:
                phi = [rng.choice([-1, 1]) for _ in range(N)]
            gates.append((pi, phi))

        W = [[((u + x) % 3 + 1, 1 if (u ^ x) & 1 else 0) for x in range(N)] for u in range(N)]
        W_cur = [row[:] for row in W]
        W_clean = [[(2, 0) for _ in range(N)] for _ in range(N)]
        for pi, phi in reversed(gates):
            W_cur = dual_mono_step(W_cur, q, pi, phi)
            W_clean = dual_mono_step(W_clean, q, pi, phi)

        Pi_tot = list(range(N))
        Phi_tot = [1] * N
        T_mat = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        for pi, phi in gates:
            Pi_tot = [pi[Pi_tot[x]] for x in range(N)]
            Phi_tot = [Phi_tot[x] * phi[Pi_tot[x]] if False else Phi_tot[x] for x in range(N)]
        # Recompute cleanly without inline short-circuit
        Pi_tot = list(range(N))
        Phi_tot = [1] * N
        T_mat = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        for pi, phi in gates:
            new_Pi = [pi[Pi_tot[x]] for x in range(N)]
            new_Phi = [Phi_tot[x] * phi[Pi_tot[x]] for x in range(N)]
            Pi_tot, Phi_tot = new_Pi, new_Phi
            U_step = [[0] * N for _ in range(N)]
            for x in range(N):
                U_step[pi[x]][x] = phi[x]
            T_mat = mat_mul(U_step, T_mat)

        KT_word = weyl_chart(T_mat, q)
        for u in range(N):
            for x in range(N):
                assert KT_word[u][x] == Phi_tot[x] * pm1(bdot(u, x ^ Pi_tot[x]))
                assert dual_decode2(W_clean[u][x])[1] == 2 * KT_word[u][x]
                assert dual_defect2(W_cur[u][x]) == iabs(Phi_tot[x]) * dual_defect2(W[u][Pi_tot[x]])
                assert W_cur[u][x][0] >= 0 and W_cur[u][x][1] >= 0
    print("R1.2 PASS: Arbitrary-depth monomial word & EDROH defect transport Delta_2 = |Phi| * Delta_2(src) exact.")

    # 3. Depth-(2L+1)=5 Toffoli/ancilla tree on q=7 wires + R1/R2/R4 readout checks
    q_tot = 7
    N7 = 1 << q_tot
    theta_v0, theta_v1, theta_root = 2, -1, 3
    B = abs(theta_v0) + abs(theta_v1) + abs(theta_root)  # 6

    def tree_f(x4):
        x0, x1, x2, x3 = [(x4 >> i) & 1 for i in range(4)]
        f_p = theta_v0 * (x0 & x1) + theta_v1 * (x2 & x3) + theta_root * (x0 & x1 & x2 & x3)
        f_plus = theta_v0 * (x0 & x1) + theta_root * (x0 & x1 & x2 & x3)
        f_minus = (-theta_v1) * (x2 & x3)
        return f_p, f_plus, f_minus

    pi_layer1 = [s ^ ((((s >> 0) & 1) & ((s >> 1) & 1)) << 4) ^ ((((s >> 2) & 1) & ((s >> 3) & 1)) << 5)
                 for s in range(N7)]
    pi_layer2 = [s ^ ((((s >> 4) & 1) & ((s >> 5) & 1)) << 6) for s in range(N7)]
    for s in range(N7):
        assert pi_layer1[pi_layer1[s]] == s
        assert pi_layer2[pi_layer2[s]] == s

    phi_mod2 = [pm1((theta_v0 * ((s >> 4) & 1) + theta_v1 * ((s >> 5) & 1) + theta_root * ((s >> 6) & 1)) & 1)
                for s in range(N7)]
    W0 = [[(1, 0) for _ in range(N7)] for _ in range(N7)]
    ones = [1] * N7
    W5 = dual_mono_step(
        dual_mono_step(
            dual_mono_step(
                dual_mono_step(dual_mono_step(W0, q_tot, pi_layer1, ones), q_tot, pi_layer2, ones),
                q_tot, list(range(N7)), phi_mod2
            ),
            q_tot, pi_layer2, ones
        ),
        q_tot, pi_layer1, ones
    )
    for u in range(N7):
        for s in range(N7):
            assert dual_defect2(W5[u][s]) == 0

    # Verify Z/pZ bounds: p > 2*B (= 12) for signed vs p > B (= 6) per EDROH rail, plus p = 2*B collision
    p_signed = 13
    p_rail = 7
    assert (B % (2 * B)) == ((-B) % (2 * B))  # p = 2B fails to distinguish +B and -B
    blind_hits = 0
    for x4 in range(16):
        s2 = pi_layer2[pi_layer1[x4]]
        assert ((s2 >> 4) & 1) == (((x4 >> 0) & 1) & ((x4 >> 1) & 1))
        assert ((s2 >> 5) & 1) == (((x4 >> 2) & 1) & ((x4 >> 3) & 1))
        assert ((s2 >> 6) & 1) == (1 if x4 == 15 else 0)
        assert pi_layer1[pi_layer2[s2]] == x4
        fp, fplus, fminus = tree_f(x4)
        if x4 == 0b0011:
            assert fp == 2 and phi_mod2[s2] == 1
            blind_hits += 1
        res_signed = fp % p_signed
        rec_signed = res_signed if res_signed <= p_signed // 2 else res_signed - p_signed
        assert rec_signed == fp
        assert (fplus % p_rail) == fplus and (fminus % p_rail) == fminus
    assert blind_hits == 1
    print("R1.3 PASS: Depth-5 Toffoli tree uncomputes cleanly (0 EDROH defect), exposes mod-2 blindness, and verifies Z/13Z signed vs Z/7Z per-rail bounds.")
    print("VERDICT: MONOMIAL_WEYL PASS")


if __name__ == "__main__":
    main()
