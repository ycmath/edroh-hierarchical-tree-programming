# Epistemic Dual-Rail Holographic Space Programming for Degree-Growing Hierarchical Circuits: Mixed-Difference LCA Recovery and Noisy Physical Sample Complexity

**Won Chul Yang** — public edition v1.0 (2026) *(AI-collaborative release)*

DOI: [10.5281/zenodo.25030131](https://doi.org/10.5281/zenodo.25030131)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Companion #18, directly extending [#15 (`dual-rail-weyl-clifford-atlas`, DOI: `10.5281/zenodo.24722511`)](https://doi.org/10.5281/zenodo.24722511) and [#16 (`weyl-chart-boundary-identification`, DOI: `10.5281/zenodo.24722581`)](https://doi.org/10.5281/zenodo.24722581), alongside [#3](https://doi.org/10.5281/zenodo.21800031), [#4](https://doi.org/10.5281/zenodo.21800033), and [#11](https://doi.org/10.5281/zenodo.21870654).  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (core Lean 4 only — **no mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`**)

---

## Overview

Companion #16 (`weyl-chart-boundary-identification`) established chart-native execution and optimal boundary identification for phase-polynomial gate words in $G_t$. Because $G_t$ is closed under composition, any fixed-degree word stays at Boolean degree $\le t$. This repository investigates **unknown-topology deep hierarchical circuits** whose algebraic degree grows **exponentially as $n = 2^L$** with depth $L$:

$$f(x) = \sum_{v \in \mathrm{int}(T)} \theta_v \prod_{j \in S_v} x_j, \qquad x \in \{0, 1\}^n, \qquad \theta_v \in \mathbb{R} \setminus \{0\}.$$

We prove a sharp **EDROH Dual-Rail Dichotomy** uniting chart-native monomial execution, mixed-difference LCA recovery, exact minimax lower bounds, and physical shot complexity:

1. **General Monomial Weyl Execution, Reversible Toffoli Trees, and Readout Separation (`TreeWeyl.MonomialWeyl`, `TreeWeyl.ReadoutAndLiteral`):**
   We generalize `#16` Theorems 2.2–2.3 from translations $x \oplus a$ to arbitrary monomial operators $U_{\pi,\phi}|x\rangle = \phi(x)|\pi(x)\rangle$, proving the right-action law $K_{T U_{\pi,\phi}}(u, x) = \phi(x)(-1)^{\langle u, x \oplus \pi(x)\rangle_2} K_T(u, \pi(x))$, arbitrary-depth word composition, reversible orthogonality, and exact EDROH defect transport $\Delta_2(W'(u,x)) = |\phi(x)|\Delta_2(W(u,\pi(x)))$ (exact invariance whenever $|\phi(x)| = 1$, zero false `CON`). We explicitly construct depth-$(2D(T)+1)$ ancilla Toffoli trees on $q = 2n - 1$ wires (and $O(\log n)$-depth reversible adder-accumulators) and separate five readout models: mod-2 sign blindness (`R1`, even weights invisible), complex $\mathbb{Z}/p\mathbb{Z}$ phase readout (`R2`, $p > 2B$ signed vs $p > B$ per EDROH rail), $b$-bit reversible accumulators (`R3`), exact dual-rail real amplitudes (`R4`), and noisy physical shots (`R5`).

2. **Signed-Tree Obstruction vs. EDROH Dual-Rail Rescue (`TreeWeyl.TreeMixedDiff`, `TreeWeyl.BoundsAndGTree`):**
   On single-rail evaluations, nonzero negative weights break 3-point ultrametricity already at $n = 3$ ($h(0,1)=0 < 1$) and induce grandparent-root height collisions at $n = 4$ ($H_{01}=H_{\mathrm{root}}=2$), defeating single-rail adaptive centroid insertion. Lifting internal weights onto $\mathrm{Fix}(J) \oplus \mathrm{Flip}(J)$ yields nonnegative rails $f^\pm = \frac{1}{2}(f^{(s)} \pm f^{(p)})$, restoring strict 3-point ultrametricity on $h^{(s)}(i,j) = H^{(s)}_{\mathrm{LCA}(i,j)}$, recovering **100% of topology and signed weights** $\theta_v = H^{(p)}_v - H^{(p)}_{\mathrm{parent}(v)}$ in at most $1 + n + \sum_{k=1}^{n-1}(1 + \lceil\log_2(2k-1)\rceil)$ queries (`265` for `bal64`, `1,332` for `bal256`, `86` for `comb33` — zero extra sign queries), and localizing mixed-sign ancestor chains via $\Delta_2(v) = H^{(s)}_v - |H^{(p)}_v| = 2\min(M_+(v), M_-(v)) = 2\Delta_0^{(2)}(v)$. We extend the theory to arbitrary fan-in $\ge 2$ rooted trees via baseline-subtracted subset probing $g_x(U)$ over $W_{\mathrm{rem}} = \{k+1, \dots, n-1\}$ in $O(n \log n)$ queries and to literal-negated AND trees (known corner shift $\bar\alpha = \mathbf{1}\oplus\alpha$ vs $2^n - 1$ unknown-mask star lower bound).

3. **Sharp Minimax Lower Bounds — Passive, Adaptive, and Non-Adaptive (`TreeWeyl.TreeMixedDiff`, `TreeWeyl.BoundsAndGTree`):**
   We prove exact passive uniform IID Bayes error $\frac{1}{2}(1-2^{-n})^J$ ($\Omega(2^n)$ samples), exact $(2n-3)!!$ adaptive lower bounds with asymptotic leading-constant ratios $\log_2 3 \approx 1.58496$ (3-way LCA oracle) and $1$ (binary oracle) plus $b$-bit bounded-precision bounds, and a 3-regime predetermined complexity dichotomy: exact $Q_{\mathrm{nonadapt}}^{\mathrm{signed}}(n) = 1 + n + \binom{n}{2}$ ($n \ge 4$, $Q_{\mathrm{nonadapt}}^{\mathrm{signed}}(3) = 4$) via singleton witness $-\mathbf{1}_{\{-cd\}}$, $\frac{1}{2}n^2 - O(n^{3/2})$ for positive weight-$\ge (n-2)$ queries via Turán $C_4$-free bounds, and exact Farkas separation showing positive/EDROH predetermined recovery beats quadratic at $n = 4$ ($7 < 11$, all $11$ size-$6$ extensions fail) and $n = 5$ ($11 < 16$).

4. **Sharp Noise Stability & Physical Shot Complexity (`TreeWeyl.TreeMixedDiff`, `#16` §7 Open Problem 3b):**
   Under bounded additive noise $|\hat f^{(s,p)} - f^{(s,p)}| \le \eta$, we prove exact recovery for $\theta_{\min} > 16\eta$ (sharp under unshared 4-point estimators), strictly sharpen the threshold to $12\eta$ (shared $\hat f(\mathbf{1})$) and **$8\eta$** via canonical left-representative anchoring ($\hat f(-j_L)$ cancels), and derive end-to-end Hoeffding physical shot complexity $N_{\mathrm{shot}} = O\bigl(\frac{B^2}{\min(\theta_{\min}^2,\varepsilon^2)} n \log n \log\frac{n\log n}{\delta}\bigr)$ (`1.023 \times 10^{13}` vs $\ge 2^{255}$ passive at $n = 256$). Bounded-quadratization-width degree-3 circuits with intermediate Hadamards (`#16` §7 Open Problem 3a) remain out of scope in the `#P`-hard multi-path regime.

---

## Repository Layout

```text
edroh-hierarchical-tree-programming/
├── CITATION.cff
├── LICENSE
├── LICENSE-text
├── README.md
├── lean/
│   └── treeweyl/
│       ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│       ├── lakefile.toml                   # Core Lean 4 only (zero external deps)
│       ├── lake-manifest.json
│       ├── TreeWeyl.lean
│       ├── axcheck.lean                    # #print axioms audit over all 113 declarations
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── TreeWeyl/
│           ├── MonomialWeyl.lean           # General U_{pi,phi}, word law, Toffoli CCX, EDROH transport
│           ├── TreeMixedDiff.lean          # Inductive LCA identity, strict ultrametricity, CON, GTree, noise
│           ├── ReadoutAndLiteral.lean      # Mod-2 blindness, Z/pZ bounds, alpha corner shift & star, Toffoli uncompute
│           └── BoundsAndGTree.lean         # g_x(U) over W_rem, -1_{-cd} witness, C_4 swap, centroid halving
├── verification/
│   ├── replay_monomial_weyl.py
│   ├── MONOMIAL_WEYL_RESULTS.out
│   ├── replay_edroh_trees.py
│   ├── EDROH_TREES_RESULTS.out
│   ├── replay_minimax_bounds.py
│   ├── MINIMAX_BOUNDS_RESULTS.out
│   ├── replay_noisy_shots.py
│   └── NOISY_SHOTS_RESULTS.out
└── paper/
    ├── paper.md
    ├── paper.tex
    └── paper.pdf
```

---

## Lean 4 Kernel Summary (`v4.35.0`, Core-Only)

All **113 audited declarations** across the four Lean modules compile with **zero warnings, zero `sorry`, zero `native_decide`, and zero `Classical.choice`**:

| Axiom Profile | Count | Representative Declarations |
|---|---:|---|
| **Strictly axiom-free** (`does not depend on any axioms`) | **42** | `pm1_xor`, `bxor_comm`, `single_rail_n3_witness`, `single_rail_n4_height_collision`, `subMonomAlpha_shifted`, `starMonom_bar_alpha`, `tree4_ancilla_compute_and_uncompute`, `c4_swap_polynomial_id` |
| **`[propext]` only** | **20** | `weylChart_mono_right_all_q`, `weylChart_mono_word_all_q`, `mono_reversible_orthog_all_q`, `toffoli_invol_and_weyl_all_q`, `passive_root_indistinguishable_outside_allOnes`, `gProbe_subMonomG`, `gProbe_scale`, `compShiftPi_reverse_invol_all_q` |
| **`[propext, Quot.sound]`** | **51** | `edroh_mono_defect_transport_all_q`, `mixedDiff_evalWith_eq_lcaSum`, `support_ultrametric_all_trees`, `edroh_tree_conflict_localization`, `mixedDiff_evalWithG_eq_lcaSumG`, `ternary_tree_hit_count_le_pow3`, `noise_comparison_margins_int`, `noise_canonical_anchor_margins_int`, `mod_p_signed_injective`, `toffoli_word_uncompute_id_all_q`, `gProbe_evalWithG_eq_activeSum`, `singleton_neg_cd_identity_all_n`, `centroid_halving_bound` |
| **`Classical.choice` / `sorryAx` / `Lean.ofReduceBool`** | **0** | None |

---

## Reproduction Commands

```bash
# 1. Verify the core-only Lean 4.35.0 kernel and axiom profile
cd lean/treeweyl
lake build
lake env lean axcheck.lean

# 2. Run the stdlib-only exact Python verification suite (zero .pyc emission)
cd ../../verification
python -B -X utf8 replay_monomial_weyl.py
python -B -X utf8 replay_edroh_trees.py
python -B -X utf8 replay_minimax_bounds.py
python -B -X utf8 replay_noisy_shots.py

# 3. Compile the manuscript PDF (3 passes for stable cross-references)
cd ../paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

---

## Companion Releases

- *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*:
  https://github.com/ycmath/weyl-chart-boundary-identification (DOI: 10.5281/zenodo.24722581) — direct parent release (#16).
- *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, $\mathbb{F}_4$ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*:
  https://github.com/ycmath/dual-rail-weyl-clifford-atlas (DOI: 10.5281/zenodo.24722511) — parent release (#15).
- *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*:
  https://github.com/ycmath/onehot-assembly-dichotomy (DOI: 10.5281/zenodo.22069704) (#14).
- *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*:
  https://github.com/ycmath/carry-qec-distinct-siblings (DOI: 10.5281/zenodo.21869871) (#10).
- *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*:
  https://github.com/ycmath/carrier-r-flip (DOI: 10.5281/zenodo.21870654) (#11).
- *The Price of NOT on D4* (Paper II):
  https://github.com/ycmath/price-of-not-on-d4 (DOI: 10.5281/zenodo.21800033) (#4).
- *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry* (Paper I):
  https://github.com/ycmath/finite-energy-epistemic-logic (DOI: 10.5281/zenodo.21800031) (#3).
- *The Cohomological Price of NOT*:
  https://github.com/ycmath/cohomological-price-of-not (DOI: 10.5281/zenodo.21774597) (#2).

---

## Authorship & Provenance

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The dual-rail carrier foundations, $T_0$ pointed-zero framework, negation-complexity laws, socle-differential carry, receptor trichotomy, and EDROH defect formulation are the author's published programme; the general monomial Weyl execution theorems, EDROH signed-tree dichotomy, baseline-subtracted arbitrary-fan-in subset probe theorem, minimax lower bounds, canonical noise stability and shot-complexity bounds, core-only Lean 4 library `TreeWeyl`, exact Python replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate. Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
