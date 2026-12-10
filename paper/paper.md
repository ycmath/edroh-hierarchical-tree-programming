# Epistemic Dual-Rail Holographic Space Programming for Degree-Growing Hierarchical Circuits: Mixed-Difference LCA Recovery and Noisy Physical Sample Complexity

**Won Chul Yang** — Independent Researcher, Republic of Korea (`wcy0969@gmail.com`)  
Public edition v1.0 (2026) · Companion Release 18 of the Dual-Rail Carrier Program *(AI-collaborative release)*  
Concept DOI [10.5281/zenodo.25030131](https://doi.org/10.5281/zenodo.25030131)

---

## Abstract

A flat Weyl operator chart maps linear operators on $q$ binary wires to coordinate Walsh transforms. While phase-polynomial circuit libraries of bounded degree $t$ close under composition at static Boolean degree at most $t$, hierarchical reversible circuits built from multi-layer Toffoli trees produce multilinear expansions whose degree grows exponentially as $n = 2^L$ with circuit depth $L$. We establish a general monomial Weyl right-composition law for arbitrary operators $U_{\pi,\phi}|x\rangle = \phi(x)|\pi(x)\rangle$, prove exact Epistemic Dual-Rail Operator Holography (EDROH) collision-defect transport $\Delta_2(W'(u,x)) = |\phi(x)|\Delta_2(W(u,\pi(x)))$ preserving conflict-free execution across depth-$O(\log n)$ ancilla trees, and separate five physical readout models ranging from mod-2 sign blindness to modular phase registers ($p > 2B$ signed versus $p > B$ per EDROH rail) and bounded-range shot estimation. For unknown-topology signed AND trees $f(x) = \sum_{v \in \mathrm{int}(T)} \theta_v \prod_{j \in S_v} x_j$ ($\theta_v \in \mathbb{R}\setminus\{0\}$), single-rail 4-point mixed differences violate ultrametricity already at $n = 3$ and exhibit grandparent-root height collisions at $n = 4$. Lifting weights onto $\mathrm{Fix}(J)\oplus\mathrm{Flip}(J)$ restores strict support ultrametricity, recovering topology and signed weights in $Q_{\mathrm{adapt}}(n) \le n\log_2 n + O(n)$ queries with zero extra polarity queries while $\Delta_2(v) = 2\min(M_+(v), M_-(v))$ localizes every conflicting-sign branch. We extend adaptive $O(n\log n)$ recovery to arbitrary fan-in $\ge 2$ trees via baseline-subtracted subset probing $g_x(U)$, prove sharp passive ($\Omega(2^n)$), adaptive ($(2n-3)!!$, ternary ratio $\log_2 3$), and 3-regime predetermined ($1+n+\binom{n}{2}$ signed exact for $n \ge 4$ versus sub-quadratic positive Farkas separation) lower bounds, and tighten additive noise recovery from $16\eta$ to $8\eta$ via canonical left-representative anchoring to achieve polynomial Hoeffding physical shot complexity.

**Keywords:** Weyl charts, Epistemic Dual-Rail Operator Holography, hierarchical Toffoli circuits, ultrametric tree reconstruction, query complexity, Hoeffding shot bounds, Lean 4 formalization.  
**MSC 2020:** 81P68 (Primary); 68Q12, 05C05, 94A17, 03B53, 68V20 (Secondary).

---

## 1. Introduction

Companion Release 15 (`10.5281/zenodo.24722511`) introduced Epistemic Dual-Rail Operator Holography (EDROH) on $4^q$ signed arrays via the idempotent-floor monoid and scaled collision defect $\Delta_2(w) = (w^+ + w^-) - |w^+ - w^-| = 2(s - |p|) = 2\Delta_0^{(2)}(w)$ over $\mathrm{Fix}(J)\oplus\mathrm{Flip}(J)$ (`#3`, `#4`, `#11`, `#15`). Companion Release 16 (`10.5281/zenodo.24722581`) lifted EDROH transport to the unscaled flat Weyl chart $K_T(u,x) = \sum_{y \in \mathbb{F}_2^q}(-1)^{\langle u, y \oplus x\rangle_2}T_{y,x}$ for signed translations $x \mapsto x \oplus a$ with phase-polynomial weights of fixed Boolean degree $\le t$. Because the degree-$t$ phase-polynomial group $G_t$ is closed under multiplication, any word of arbitrary depth in $G_t$ stays within fixed degree $t$.

This work addresses exponentially degree-growing circuits outside $G_t$. Using a depth-$D(T) = O(\log n)$ ancilla Toffoli tree on $q = 2n - 1$ wires, hierarchical AND conjunctions synthesize multilinear polynomials

$$f(x) = \sum_{v \in \mathrm{int}(T)} \theta_v \prod_{j \in S_v} x_j, \qquad x \in \{0, 1\}^n, \qquad \theta_v \in \mathbb{R}\setminus\{0\},$$

whose root term reaches Boolean degree $n = 2^L$ at tree depth $L$. Neither passive uniform sampling nor fixed-degree Reed–Muller peeling can learn an unknown $2^L$-degree monomial family efficiently. We resolve the full algebraic, query-complexity, noise-stability, and finite-shot sample theory for learning $(T, \theta)$ from dual-rail Weyl readouts, closing the noisy physical Weyl sample-complexity problem posed in Companion Release 16 (`#16`, Section 7, Open Problem 3(b)) while isolating degree-three intermediate-Hadamard circuits (`#16`, Section 7, Open Problem 3(a)) inside the `#P`-hard multi-path regime.

---

## 2. General Monomial Weyl Execution and Readout Separation

Fix $q \ge 0$, $V = \mathbb{F}_2^q$, $N = 2^q$, and $\chi_u(x) = (-1)^{\langle u, x\rangle_2}$. For any map $\pi : V \to V$ and scalar multiplier $\phi : V \to \mathbb{R}$ (or $\mathbb{C}$), define the **monomial operator** $(U_{\pi,\phi})_{z,x} = \phi(x)\mathbf{1}_{z = \pi(x)}$.

### Theorem 2.1 (General Monomial Right Action and Arbitrary-Depth Word Law)
Let $T \in \mathbb{C}^{N \times N}$ and $(\pi, \phi)$ be arbitrary.
1. For all $(u, x) \in V^2$,
   $$K_{T U_{\pi,\phi}}(u, x) = \phi(x)\,(-1)^{\langle u, x \oplus \pi(x)\rangle_2}\,K_T(u, \pi(x)).$$
2. For any finite word $w = ((\pi_1,\phi_1),\dots,(\pi_L,\phi_L))$ acting as $U_w = U_{\pi_L,\phi_L}\cdots U_{\pi_1,\phi_1}$, define recursively $\Pi_{<1} = \mathrm{id}_V$, $\Pi_{\le r} = \pi_r \circ \Pi_{<r}$, $\Pi_w = \Pi_{\le L}$, and $\Phi_w(x) = \prod_{r=1}^L \phi_r(\Pi_{<r}(x))$. Then $K_{T U_w}(u,x) = \Phi_w(x)(-1)^{\langle u, x\oplus\Pi_w(x)\rangle_2}K_T(u,\Pi_w(x))$, and for $T = I_N$, $K_{U_w}(u,x) = \Phi_w(x)(-1)^{\langle u, x\oplus\Pi_w(x)\rangle_2}$.
3. If $\pi$ is bijective and $|\phi(x)| = 1$ for all $x \in V$, then $U_{\pi,\phi}^* U_{\pi,\phi} = U_{\pi,\phi} U_{\pi,\phi}^* = I_N$ and $\|K_{T U_{\pi,\phi}}\|_F = \|K_T\|_F = \sqrt{N}\|T\|_F$.

*Proof.* Column $x$ of $U_{\pi,\phi}$ has a single entry $\phi(x)$ in row $\pi(x)$, giving $(TU_{\pi,\phi})_{y,x} = \phi(x)T_{y,\pi(x)}$. Splitting $y\oplus x = (x\oplus\pi(x))\oplus(y\oplus\pi(x))$ yields (1). Chronological induction over $L$ cancels adjacent $\pi_1(x)$ terms inside $\langle u, \cdot\rangle_2$ and uses $K_{I_N} \equiv 1$ (`#16`, Theorem 2.1) for (2). Unitarity and Parseval preservation in (3) follow from $\sum_z |\phi(x)|^2 \mathbf{1}_{z=\pi(x)}\mathbf{1}_{z=\pi(y)} = \mathbf{1}_{x=y}$ and Frobenius invariance of the normalized Walsh transform. $\square$

### Theorem 2.2 (Exact EDROH Defect Transport Under Arbitrary Real Monomial Gates)
Let $W : V^2 \to \mathbb{R}_{\ge 0}^2$ be an EDROH chart with coordinates $W(u,x) = (w^+, w^-)$, support $s = \frac{1}{2}(w^++w^-)$, polarity $p = \frac{1}{2}(w^+-w^-)$, and defect $\Delta_2(W) = (w^++w^-)-|w^+-w^-| = 2(s-|p|) = 2\Delta_0^{(2)}(W)$ (`#15`, Theorem 6.2). For any real multiplier $\phi : V \to \mathbb{R}$, set $(\phi^+(x),\phi^-(x)) = (\max(\phi(x),0), \max(-\phi(x),0))$, apply the negation-free rail swap $J(a,b)=(b,a)$ iff $\langle u, x\oplus\pi(x)\rangle_2 = 1$ to obtain $(w_{\mathrm{sw}}^+, w_{\mathrm{sw}}^-) = J^{\langle u, x\oplus\pi(x)\rangle_2}(W(u,\pi(x)))$, and update
$$w'^+(u,x) = \phi^+(x)w_{\mathrm{sw}}^+ + \phi^-(x)w_{\mathrm{sw}}^-, \qquad w'^-(u,x) = \phi^+(x)w_{\mathrm{sw}}^- + \phi^-(x)w_{\mathrm{sw}}^+.$$
Then $s'(u,x) = |\phi(x)|s(u,\pi(x))$, $p'(u,x) = \phi(x)(-1)^{\langle u, x\oplus\pi(x)\rangle_2}p(u,\pi(x))$, and **exact defect transport** holds:
$$\Delta_2(W'(u,x)) = |\phi(x)|\,\Delta_2(W(u,\pi(x))).$$
In particular, nonnegative rails remain nonnegative, zero defects remain identically zero at any depth, and any unitary signed monomial gate ($|\phi(x)| = 1$) leaves $\Delta_2$ invariant.

*Proof.* Adding and subtracting the two coordinate equations with $\phi^+ + \phi^- = |\phi(x)|$, $\phi^+ - \phi^- = \phi(x)$, and $w_{\mathrm{sw}}^+ - w_{\mathrm{sw}}^- = (-1)^{\langle u, x\oplus\pi(x)\rangle_2}(w^+-w^-)$ gives the $s'$ and $p'$ identities; taking $|w'^+-w'^-| = |\phi(x)|\,|w^+(u,\pi(x))-w^-(u,\pi(x))|$ gives $\Delta_2(W') = |\phi(x)|\Delta_2(W)$. $\square$

### Theorem 2.3 (Depth-$O(\log n)$ Reversible Ancilla Realization and Readout Separation)
Let $T$ be any rooted full binary tree on $n \ge 2$ leaves of depth $D(T)$ ($D(T) = L$ for $n = 2^L$). Allocate $q = 2n - 1$ wires $(x, y) \in \mathbb{F}_2^n \times \mathbb{F}_2^{n-1}$ with zero-initialized ancillas $y = 0_{n-1}$.
1. Partitioning $\mathrm{int}(T)$ by bottom-up height $\ell \in \{1,\dots,D(T)\}$, parallel 3-wire Toffoli gates $\pi_v(x,y) = (x, y\oplus(z_{c_1}z_{c_2})e_v)$ within each layer act on disjoint targets and execute in parallel depth $1$, yielding a depth-$D(T)$ permutation $C_T^{\mathrm{fwd}}$ mapping $|x, 0_{n-1}\rangle \mapsto |x, m_T(x)\rangle$ with $(m_T(x))_v = \prod_{j \in S_v} x_j$.
2. Reversing the Toffoli layers uncomputes $y$ cleanly to $0_{n-1}$ (`compShiftPi(fwd ++ fwd.reverse)(x) = x`). Single-wire diagonal phase layers (**R1**, **R2**) take middle depth $1$ (total circuit depth $2D(T)+1$), whereas reversible $b$-bit adder-accumulator trees (**R3**, exact **R4**) take middle depth $O(\log n)$ (total depth $O(\log n)$).
3. Five readout models govern parameter identifiability (with $B = \sum_{v \in \mathrm{int}(T)} |\theta_v|$):
   - **R1 (Mod-2 phase $(-1)^{f(x)\bmod 2}$):** Real-valued ($\phi \in \{\pm 1\}$, Theorem 2.2 yields $\Delta_2 \equiv 0$), yet blind to every even weight $\theta_v \in 2\mathbb{Z}$ (`n=4` tree with $\theta_{01}=2$ yields $f(1100)=2$ and $(-1)^{f\bmod 2} = +1$).
   - **R2 (Complex modular phase $\mathbb{Z}/p\mathbb{Z}$, $e^{2\pi i f(x)/p}$):** Single-path unitary execution ($|\phi|=1$, Theorem 2.1(3), free of interference cancellation) requiring **complex** phase readout (since $\operatorname{Re}(K_{U_T}) = \cos(2\pi f/p)$ collapses $f \leftrightarrow -f$). Injectivity on $[-B, B] \cap \mathbb{Z}$ holds iff **$p > 2B$** single-rail, versus **$p > B$** per nonnegative EDROH rail $f^\pm \in [0, B]$.
   - **R3 ($b$-bit reversible accumulator):** $b = \lceil\log_2(B+1)\rceil$ bits per EDROH rail (versus $\lceil\log_2(2B+1)\rceil$ single-rail) recovers exact integer values in $O(\log n)$ depth.
   - **R4 (Exact real/rational dual-rail readout):** Direct access to $(f^{(s)}, f^{(p)})$ with Theorem 2.2 preserving $\Delta_2 \equiv 0$.
   - **R5 (Noisy physical shot estimation):** Bounded-range empirical estimation analyzed in Section 5.

*Proof.* Each Toffoli target $y_v$ is disjoint from its controls $\{c_1,c_2\}$, so $\pi_v^2 = \mathrm{id}$. Reversing the involution sequence restores $y = 0_{n-1}$, Theorem 2.2 preserves $\Delta_2 = 0$ on Toffoli ($\phi \equiv 1$) and real steps (**R1**, **R4**), and interval cardinality $2B + 1$ versus $B + 1$ determines exact modular injectivity. $\square$

---

## 3. Single-Rail Obstruction and EDROH Dual-Rail Recovery

Write $H_v := \sum_{w \succeq v} \theta_w$ for the root-to-$v$ cumulative weight, $\mathbf{1} = 1^n$, $-i = \mathbf{1} \oplus e_i$, $-ij = \mathbf{1} \oplus e_i \oplus e_j$ ($i \ne j$), and $h(i, j) := f(\mathbf{1}) - f(-i) - f(-j) + f(-ij)$.

### Lemma 3.1 (Mixed-Difference LCA Identity)
For every $S \subseteq [n]$ and $i \ne j$, $m_S(\mathbf{1}) - m_S(-i) - m_S(-j) + m_S(-ij) = \mathbf{1}_{i, j \in S}$. Hence $h(i, j) = H_{\mathrm{LCA}_T(i, j)}$.

*Proof.* Evaluating $m_S$ on $(\mathbf{1}, -i, -j, -ij)$ yields $(1,1,1,1)$ if $S \cap \{i,j\} = \emptyset$, $(1,0,1,0)$ if $i \in S, j \notin S$, $(1,1,0,0)$ if $i \notin S, j \in S$, and $(1,0,0,0)$ if $i, j \in S$. Summing over $v \in \mathrm{int}(T)$ with $i, j \in S_v \iff v \succeq \mathrm{LCA}_T(i, j)$ establishes the identity. $\square$

### Theorem 3.2 (Single-Rail Obstruction — Minimal $n=3$ and $n=4$ Witnesses)
When $\theta_v \in \mathbb{R}\setminus\{0\}$ can be negative:
1. On $T_3 = ((0,1), 2)$ with $\theta_{\mathrm{root}} = +1$ and $\theta_{01} = -1$, $h(0,1) = 0 < 1 = h(0,2) = h(1,2)$, violating 3-point ultrametricity, zeroing the cherry mixed difference, and forcing single-rail centroid insertion to return `((0,2), 1)`.
2. On $T_4 = (((0,1), 2), 3)$ with weights $(\theta_{\mathrm{root}}, \theta_{012}, \theta_{01}) = (+2, -1, +1)$, the grandparent-root collision $H_{01} = H_{\mathrm{root}} = 2$ misroutes leaf $3$ into `((0, (1, 3)), 2)` with spurious zero weight $\hat\theta_{13} = 0$. $\square$

### Theorem 3.3 (EDROH Dual-Rail Rescue and Conflict Localization)
Lift each nonzero weight onto $\mathrm{Fix}(J)\oplus\mathrm{Flip}(J)$ via $(w_v^+, w_v^-) = (\max(\theta_v,0), \max(-\theta_v,0))$, yielding $f^{(s)}(x) = \sum_v |\theta_v|\prod_{j \in S_v} x_j$ and $f^{(p)}(x) = \sum_v \theta_v \prod_{j \in S_v} x_j$ (physically $f^\pm = \frac{1}{2}(f^{(s)} \pm f^{(p)}) \ge 0$). For every unknown $n$-leaf full binary tree $T$ ($n \ge 2$):
1. Support heights satisfy $H_c^{(s)} = H_{\mathrm{parent}(c)}^{(s)} + |\theta_c| > H_{\mathrm{parent}(c)}^{(s)}$, so $h^{(s)}(i,j) = H_{\mathrm{LCA}_T(i,j)}^{(s)}$ is strictly 3-point ultrametric across all triples $(i,j,k)$.
2. Adaptive centroid-edge insertion on $h^{(s)}$ recovers exact topology $T$ in at most
   $$Q_{\mathrm{adapt}}(n) \le 1 + n + \sum_{k=1}^{n-1}\bigl(1 + \lceil\log_2(2k-1)\rceil\bigr) = n\log_2 n + O(n)$$
   dual-rail queries, simultaneously computing every $\theta_{\mathrm{root}} = H_{\mathrm{root}}^{(p)}$ and $\theta_v = H_v^{(p)} - H_{\mathrm{parent}(v)}^{(p)}$ from the **same** queried points with zero extra polarity queries.
3. Writing $M_\pm(v) = \sum_{w \succeq v} w_w^\pm$, the node defect satisfies
   $$\Delta_2(v) := H_v^{(s)} - |H_v^{(p)}| = 2\min\bigl(M_+(v), M_-(v)\bigr) = 2\Delta_0^{(2)}(v) \ge 0,$$
   is nondecreasing down root-to-leaf paths, and is strictly positive iff the root-to-$v$ chain carries conflicting-sign evidence ($\mathrm{CON}$).

*Proof.* After $1 + n$ corner queries $\mathbf{1}, -i$, suppose candidate region $C \subseteq E(T_k)$ has size $|C| \ge 2$. Choosing the deepest internal vertex $v^*$ of $T_k$ whose subtree edge count exceeds $|C|/2$ yields left, right, and parent branch sizes $(|C_L|, |C_R|, |C_P|)$ each at most $\lceil |C|/2 \rceil$ (since $|C| - \mathrm{sz}(v^*) + 1 \le \lceil |C|/2 \rceil$). Querying $f(-x j_L)$ for a leaf $j_L$ in $v^*$'s left subtree compares $h^{(s)}(x, j_L)$ against $H_{v^*}^{(s)}$ (`>` $\implies C_L$, `=` $\implies C_R$, `<` $\implies C_P$) in $\le \lceil\log_2(2k-1)\rceil$ halving steps, plus $1$ query against a leaf below the isolated edge endpoint $u$ to obtain $(H_w^{(s)}, H_w^{(p)})$. Conflict localization follows from $H_v^{(s)} = M_+ + M_-$ and $H_v^{(p)} = M_+ - M_-$. $\square$

### Theorem 3.4 (Scope Extensions: Arbitrary Fan-In $\ge 2$ and Literal-Negated Trees)
1. **Arbitrary Fan-In $\ge 2$ Trees:** Internal fan-in $\ge 2$ is necessary and sufficient for monomial identifiability. Lemma 3.1 and Theorem 3.3(1),(3) extend verbatim, yielding $1 + n + \binom{n}{2}$ all-pairs recovery, while pairwise LCA probes alone force $\Theta(d)$ needle search at degree-$d$ vertices ($\Omega(n^2)$ on stars). Under general Boolean subset probes when inserting leaf $x = k$ into $L_k = \{0,\dots,k-1\}$ with uninserted leaves $W_{\mathrm{rem}} = \{k+1,\dots,n-1\}$, the baseline-subtracted double difference
   $$g_x(U) := \bigl[f^{(s)}(\mathbf{1}_{U \cup W_{\mathrm{rem}} \cup \{x\}}) - f^{(s)}(\mathbf{1}_{U \cup W_{\mathrm{rem}}})\bigr] - \bigl[f^{(s)}(\mathbf{1}_{W_{\mathrm{rem}} \cup \{x\}}) - f^{(s)}(\mathbf{1}_{W_{\mathrm{rem}}})\bigr] = \sum_{\substack{w \in \mathrm{int}(T):\, x \in S_w,\\ \emptyset \ne S_w \cap L_k \subseteq U}} |\theta_w|$$
   satisfies $g_x(U) > 0$ iff $x$ grafts inside or onto edge $(u, c_r)$ for some $r \in B$, whenever $U = \bigcup_{r \in B} S_{c_r}$ is formed from a proper subset $B \subsetneq \{1,\dots,d\}$ of $u$'s children (after $h^{(s)}(x, j_1)$ separates $> H_u^{(s)}$ and $< H_u^{(s)}$ at centroid $u$, $B \subseteq \{2,\dots,d\}$ always omits $c_1$). Testing `chs[1:]` in $1/3$–$2/3$ weight-balanced halves plus $h^{(s)}(x, j_{c_r}) < H_{c_r}^{(s)}$ recovers arbitrary signed fan-in $\ge 2$ trees in $O(n\log n)$ queries.
2. **Literal-Negated AND Trees:** If literal-negation mask $\alpha \in \{0,1\}^n$ is known, shifting the mixed-difference corner to $\bar\alpha := \mathbf{1}\oplus\alpha$ satisfies $f_\alpha(\bar\alpha\oplus z) = f_0(\mathbf{1}\oplus z)$ identically. When $\alpha$ is unknown, distinct single-node degree-$n$ stars $\theta_r\prod_{j=1}^n(x_j\oplus\alpha_j)$ vanish outside $x = \bar\alpha$, forcing $2^n - 1$ deterministic queries. $\square$

---

## 4. Minimax Sample and Query Complexity

### Theorem 4.1 (Passive Uniform IID Sample Complexity)
For $J \ge 1$ i.i.d. samples $X_1,\dots,X_J \sim \mathrm{Unif}(\{0,1\}^n)$, changing only $\theta_{\mathrm{root}}$ from $1$ to $2$ gives identical evaluations outside $\mathbf{1}$, forcing Bayes error at least $\frac{1}{2}(1-2^{-n})^J$, hence $J \ge (2^n - 1)\ln\frac{1}{2\delta} = \Omega(2^n)$ for failure probability $\le \delta < 1/2$. $\square$

### Theorem 4.2 (Adaptive Information-Theoretic Lower Bounds and Constant Ratios)
Let $B_n = (2n-3)!! = \prod_{k=1}^{n-1}(2k-1)$ count labeled rooted full binary trees on $n \ge 2$ leaves.
1. Any adaptive algorithm using a ternary 3-way LCA oracle has decision-tree depth $Q \ge \lceil\log_3 B_n\rceil = (\log_3 2)n\log_2 n - O(n)$, giving exact leading-constant ratio $\lim_{n\to\infty} Q_{\mathrm{adapt}}(n)/\log_3 B_n = \log_2 3 \approx 1.58496$ against Theorem 3.3(2), and ratio $1$ against binary oracles.
2. Over nonzero integer weights in $[-W, W]\setminus\{0\}$, any $b$-bit adaptive point oracle requires $Q_{\mathrm{bit}}(n, W, b) \ge \lceil (\log_2 B_n + (n-1)\log_2(2W)) / b \rceil = \Omega((n\log n)/b)$ for constant $b$. $\square$

### Theorem 4.3 (Three-Regime Predetermined Query Dichotomy)
Let $X \subseteq \{0,1\}^n$ be any predetermined query set recovering $(T, \theta)$ uniquely.
1. **Single-Rail Signed Trees ($n \ge 4$):** $Q_{\mathrm{nonadapt}}^{\mathrm{signed}}(n) = 1 + n + \binom{n}{2} = \Theta(n^2)$ exactly (while $Q_{\mathrm{nonadapt}}^{\mathrm{signed}}(3) = 4$ via $X_3 = \{111,110,101,011\}$). *Proof:* Cherry test $\{a,b\}$ iff $\forall z \notin \{a,b\},\, h(a,z) = h(b,z)$ achieves the upper bound. Conversely, $\mathbf{1}$ is forced by $\theta_{\mathrm{root}}$ perturbations; each $-c$ is forced by shifting $(\theta_{\mathrm{root}}, \theta_{[n]\setminus\{c\}})$ from $(1,2)$ to $(2,1)$ on $(T_{[n]\setminus\{c\}}, c)$; and for every pair $\{c,d\}$ ($S = [n]\setminus\{c,d\}$, $|S| \ge 2$), $T_1 = ((T_S,c),d)$ with $(1,+1,1)$ and $T_2 = ((T_S,d),c)$ with $(2,-1,2)$ satisfy $f_{T_1}(x) - f_{T_2}(x) = -\mathbf{1}_{\{x = -cd\}}$ identically on $\{0,1\}^n$, forcing $-cd \in X$.
2. **Positive / EDROH Restricted to Weight $\ge n-2$:** Any predetermined $X \subseteq \{x : |x| \ge n-2\}$ separating unit-weight positive trees requires $|X| \ge 1 + n + \binom{n}{2} - \mathrm{ex}(n, C_4) = \frac{1}{2}n^2 - O(n^{3/2})$ because $(x_a-x_d)(x_b-x_c)$ vanishes outside any missing $4$-cycle $\{ab, bd, dc, ca\}$ between $((a,b),(c,d))$ and $((a,c),(b,d))$, applying the Kővári–Sós–Turán bound $\mathrm{ex}(n, C_4) \le \frac{n}{4}(1 + \sqrt{4n-3})$.
3. **Unrestricted Positive / EDROH:** Strict positivity eliminates the crossing-pair singleton $-\mathbf{1}_{\{-cd\}}$. At $n = 4$, although $\mathrm{base}_4 = \{1111, 1110, 1101, 1011, 0111\}$ remains forced and all $11$ size-6 completions $\mathrm{base}_4 \cup \{z\}$ fail Farkas separation, $Q = 7 < 11$ separates all $15$ topologies, and $Q = 11 < 16$ separates all $105$ topologies at $n = 5$. $\square$

---

## 5. Noise Stability and Physical Shot Complexity

### Theorem 5.1 (Additive Noise Stability — Sharp $16\eta$ vs Canonical $8\eta$ Anchoring)
Assume every queried evaluation satisfies $|\hat f^{(s,p)}(x) - f^{(s,p)}(x)| \le \eta$, and set $\theta_{\min} = \min_{v \in \mathrm{int}(T)} |\theta_v|$.
1. Under independent unshared 4-point mixed differences, $|\hat h^{(s)} - h^{(s)}| \le 4\eta$, so centroid insertion with tolerance $\tau = 8\eta$ guarantees exact topology recovery whenever $\theta_{\min} > 16\eta$ with weight error $|\hat\theta_v - \theta_v| \le 8\eta$ ($|\hat\theta_{\mathrm{root}} - \theta_{\mathrm{root}}| \le 4\eta$). The constant $16\eta$ is sharp at $n=3$ between $((0,1),2)$ and $((0,2),1)$ when $\theta_r = \theta_{01} = 16\eta$.
2. Caching $\hat f^{(s)}(\mathbf{1})$ cancels $\hat f^{(s)}(\mathbf{1})$ in $\hat h^{(s)}(x, j) - \hat H_v^{(s)}$, tightening the threshold to $\theta_{\min} > 12\eta$ ($\tau = 6\eta$). Furthermore, maintaining the canonical left-representative invariant $\mathrm{rep}[w] = \mathrm{rep}[\mathrm{left}[w]]$ guarantees every node height $\hat H_v^{(s)}$ was measured using its own left representative $j_L(v)$, canceling $\hat f^{(s)}(-j_L(v))$ identically:
   $$\hat h^{(s)}(x, j_L(v)) - \hat H_v^{(s)} = \bigl(-\hat f^{(s)}(-x) + \hat f^{(s)}(-x j_L)\bigr) - \bigl(-\hat f^{(s)}(-j_R) + \hat f^{(s)}(-j_L j_R)\bigr).$$
   Only four noisy terms remain ($\le 4\eta$), tightening exact topology recovery to **$\theta_{\min} > 8\eta$** with $\tau = 4\eta$. $\square$

### Theorem 5.2 (Hoeffding Physical Weyl Shot Complexity vs $\Omega(2^n)$ Passive)
Let $B = \sum_{v \in \mathrm{int}(T)} |\theta_v|$ and fix target accuracy $\varepsilon > 0$ and failure probability $\delta \in (0, 1)$. Estimating each physical rail $f^\pm(x) \in [0, B]$ across at most $Q(n) \le n\log_2 n + O(n)$ adaptive query points using $m_{\mathrm{shot}}$ independent bounded measurements per rail with tolerance $\eta < \min(\theta_{\min}/C, \varepsilon/8)$ ($C = 8$ canonical, $C = 16$ unshared) and union bound $4 Q(n)\exp(-m_{\mathrm{shot}}\eta^2/(2B^2)) \le \delta$ achieves exact topology recovery and $|\hat\theta_v - \theta_v| \le \varepsilon$ with probability $\ge 1 - \delta$ using
$$m_{\mathrm{shot}} = \left\lceil \frac{2B^2}{\eta^2}\ln\frac{4Q(n)}{\delta} \right\rceil, \qquad N_{\mathrm{shot}} = 2 Q(n) m_{\mathrm{shot}} = O\left(\frac{B^2}{\min(\theta_{\min}^2, \varepsilon^2)}\, n \log n \log\frac{n\log n}{\delta}\right)$$
total shots (`1.023 x 10^13` at `bal256`, `B=1039`, `delta=10^-4`, versus passive $\ge 2^{255}$). $\square$

*(Scope Note on Open Problem 3(a) of `#16` §7: Introducing intermediate Hadamard gates inside cubic degree-3 circuits crosses into `#P`-hard multi-path sums (`#16` Proposition 5.6(ii)), pairing naturally with multi-Hadamard quadratization classification rather than single-path monomial Toffoli trees.)*

---

## 6. Formal Verification and Replays

- **Lean 4 (`leanprover/lean4:v4.35.0`, pure core only — zero mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`):** All **113 declarations** across `TreeWeyl.MonomialWeyl` (28), `TreeWeyl.TreeMixedDiff` (44), `TreeWeyl.ReadoutAndLiteral` (18), and `TreeWeyl.BoundsAndGTree` (23) build cleanly (`lake build`, 7 jobs, 0 warnings/errors) and audit strictly inside `[propext, Quot.sound]` (`42` axiom-free, `20` `[propext]`, `51` `[propext, Quot.sound]`). Text-proved asymptotic/probabilistic clauses (Stirling, Kővári–Sós–Turán, Hoeffding tail, and Farkas finite checks) are documented explicitly alongside the kernel crosswalk in the manuscript.
- **Exact Stdlib Python Replays (`verification/`, `python -B -X utf8`, `PYC=0`):**
  - `replay_monomial_weyl.py` -> `MONOMIAL_WEYL_RESULTS.out` (`q=1..4` composition, word laws, depth-5 Toffoli uncompute, mod-2 blindness, $\mathbb{Z}/13\mathbb{Z}$ signed vs $\mathbb{Z}/7\mathbb{Z}$ per-rail bounds).
  - `replay_edroh_trees.py` -> `EDROH_TREES_RESULTS.out` (`n=3,4` witnesses, `bal64` `265`, `bal256` `1332`, `comb33` `86` on both positive & signed circuits + `CON` + `1024/1024` unseen, fan-in $\ge 2$ `run_adaptive_gtree` on `n=15` (`65`), `CE1`, `CE2`, `star20` (`127 < 211`), `30` random trees, literal-negated `n=4` & $2^n-1$ check).
  - `replay_minimax_bounds.py` -> `MINIMAX_BOUNDS_RESULTS.out` (`225/512`, `(2n-3)!!`, `log2(3)`, `-1_{-cd}` on `n=4,5,8`, `Q_signed(3)=4`, positive Farkas `n=4 Q=7 < 11` with `11/11 Q=6 fail`, `n=5 Q=11 < 16`, `C_4` obstruction).
  - `replay_noisy_shots.py` -> `NOISY_SHOTS_RESULTS.out` (`16*eta` witness, `20/20` canonical at `theta_min=9*eta`, noisy `bal64`/`bal256`/`comb33`, Hoeffding shot table, `18,000`-shot/rail `n=4` Bernoulli simulation).

---

## Availability

Manuscript and artifacts, Concept DOI [10.5281/zenodo.25030131](https://doi.org/10.5281/zenodo.25030131).  
Repository, [github.com/ycmath/edroh-hierarchical-tree-programming](https://github.com/ycmath/edroh-hierarchical-tree-programming).  
Series hub, [github.com/ycmath/dual-rail-carrier-program](https://github.com/ycmath/dual-rail-carrier-program).
