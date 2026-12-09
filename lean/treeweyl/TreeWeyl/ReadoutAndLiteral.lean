/-
  TreeWeyl.ReadoutAndLiteral — Core Lean 4 formalization of:
    1. Mod-2 binary phase blindness (even-weight shifts vanish mod 2 + explicit witness).
    2. Modular Z/pZ injectivity thresholds (p > B per EDROH rail vs p > 2B signed)
       and tight boundary collision at p = 2B.
    3. Literal-negated AND trees: shifted corner 1 xor alpha recovery identity for ALL
       trees and literal masks alpha, plus star annihilation outside 1 xor alpha.
    4. Forward-plus-uncompute Toffoli word involution restoring clean ancillas and
       preserving zero EDROH collision defect, with concrete depth-5 n=4 circuit check.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import TreeWeyl.MonomialWeyl
import TreeWeyl.TreeMixedDiff

namespace TreeWeyl

/-! ### 1. Model R1 (Mod-2 Readout Blindness) -/

theorem add_two_mul_emod_two (a k : Int) : (a + 2 * k) % 2 = a % 2 := by
  omega

/-- Adding any even integer shift 2*k to an internal weight leaves mod-2 evaluation
    completely invariant across all inputs x : Nat -> Bool. -/
theorem even_weight_node_mod2_invisible (w1 w2 k : Int) (hw : w2 = w1 + 2 * k)
    (l r : BTree) (x : Nat → Bool) :
    (evalSigned (.node w2 l r) x) % 2 = (evalSigned (.node w1 l r) x) % 2 := by
  subst hw
  dsimp [evalSigned, evalWith, id]
  have hm : (w1 + 2 * k) * subMonom (.node (w1 + 2 * k) l r) x =
      w1 * subMonom (.node w1 l r) x + 2 * (k * subMonom (.node w1 l r) x) := by
    dsimp [subMonom]
    have h1 : (w1 + 2 * k) * (subMonom l x * subMonom r x) =
        w1 * (subMonom l x * subMonom r x) + (2 * k) * (subMonom l x * subMonom r x) :=
      Int.add_mul w1 (2 * k) (subMonom l x * subMonom r x)
    rw [h1, Int.mul_assoc 2 k (subMonom l x * subMonom r x)]
  rw [hm]
  omega

def witMod2A : BTree :=
  .node 1 (.node 2 (.leaf 0) (.leaf 1)) (.node 2 (.leaf 2) (.leaf 3))

def witMod2B : BTree :=
  .node 1 (.node 4 (.leaf 0) (.leaf 1)) (.node (-2) (.leaf 2) (.leaf 3))

theorem mod2_readout_blindness_witness :
    (∀ x : Nat → Bool, (evalSigned witMod2A x) % 2 = (evalSigned witMod2B x) % 2) ∧
    evalSigned witMod2A allOnes ≠ evalSigned witMod2B allOnes := by
  constructor
  · intro x
    dsimp [witMod2A, witMod2B, evalSigned, evalWith, id, subMonom]
    omega
  · decide

/-! ### 2. Model R2 (Z/pZ Phase-Register Injectivity: p > B vs p > 2B) -/

theorem mod_p_nonneg_injective (p a b : Int) (ha0 : 0 ≤ a) (hap : a < p)
    (hb0 : 0 ≤ b) (hbp : b < p) (heq : a % p = b % p) : a = b := by
  have ha : a % p = a := Int.emod_eq_of_lt ha0 hap
  have hb : b % p = b := Int.emod_eq_of_lt hb0 hbp
  omega

/-- Signed integers in [-B, B] inject into Z/pZ whenever p > 2B. -/
theorem mod_p_signed_injective (B p a b : Int) (hp : 2 * B < p)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) (heq : a % p = b % p) : a = b := by
  have h1 : (a + B) % p = (b + B) % p := by
    rw [Int.add_emod a B p, heq, ← Int.add_emod b B p]
  have ha0 : 0 ≤ a + B := by omega
  have hap : a + B < p := by omega
  have hb0 : 0 ≤ b + B := by omega
  have hbp : b + B < p := by omega
  have heq' : a + B = b + B := mod_p_nonneg_injective p (a + B) (b + B) ha0 hap hb0 hbp h1
  omega

/-- Sharpness witness: p = 2B fails to separate +B and -B whenever B > 0. -/
theorem mod_p_signed_boundary_collision (B : Int) (hB : 0 < B) :
    B % (2 * B) = (-B) % (2 * B) ∧ B ≠ -B := by
  constructor
  · have hsplit : B = -B + 2 * B := by omega
    have hzero : (2 * B) % (2 * B) = 0 := by simp
    have hcongr : B % (2 * B) = (-B + 2 * B) % (2 * B) := congrArg (· % (2 * B)) hsplit
    rw [hcongr, Int.add_emod, hzero, Int.add_zero, Int.emod_emod]
  · omega

/-! ### 3. Literal-Negated AND Trees (Shifted Corner vs Unknown-Mask Star) -/

def subMonomAlpha (alpha : Nat → Bool) : BTree → (Nat → Bool) → Int
  | .leaf j,     x => ifb (xor (x j) (alpha j)) 1 0
  | .node _ l r, x => subMonomAlpha alpha l x * subMonomAlpha alpha r x

def evalWithAlpha (fWeight : Int → Int) (alpha : Nat → Bool) : BTree → (Nat → Bool) → Int
  | .leaf _,     _ => 0
  | .node w l r, x =>
      fWeight w * subMonomAlpha alpha (.node w l r) x +
      evalWithAlpha fWeight alpha l x +
      evalWithAlpha fWeight alpha r x

def shiftCorner (alpha z : Nat → Bool) : Nat → Bool :=
  fun k => xor (alpha k) (z k)

private theorem bool_xor_cancel_left (a z : Bool) : xor (xor a z) a = z := by
  cases a <;> cases z <;> rfl

theorem subMonomAlpha_shifted (alpha : Nat → Bool) :
    (t : BTree) → (z : Nat → Bool) →
      subMonomAlpha alpha t (shiftCorner alpha z) = subMonom t z
  | .leaf j,     z => by
      dsimp [subMonomAlpha, subMonom, shiftCorner]
      rw [bool_xor_cancel_left]
  | .node _ l r, z => by
      dsimp [subMonomAlpha, subMonom]
      rw [subMonomAlpha_shifted alpha l z, subMonomAlpha_shifted alpha r z]

theorem evalWithAlpha_shifted (fWeight : Int → Int) (alpha : Nat → Bool) :
    (t : BTree) → (z : Nat → Bool) →
      evalWithAlpha fWeight alpha t (shiftCorner alpha z) = evalWith fWeight t z
  | .leaf _,     _ => rfl
  | .node w l r, z => by
      dsimp [evalWithAlpha, evalWith]
      rw [subMonomAlpha_shifted alpha (.node w l r) z,
          evalWithAlpha_shifted fWeight alpha l z,
          evalWithAlpha_shifted fWeight alpha r z]

def mixedDiffAt (corner : Nat → Bool) (f : (Nat → Bool) → Int) (i j : Nat) : Int :=
  f corner -
  f (fun k => xor (corner k) (Nat.beq i k)) -
  f (fun k => xor (corner k) (Nat.beq j k)) +
  f (fun k => xor (corner k) (Nat.beq i k || Nat.beq j k))

/-- Known-alpha corner shift theorem: evaluating the 4-point mixed difference
    around shifted corner 1 xor alpha recovers lcaSum fWeight t i j identically. -/
theorem mixedDiffAt_evalWithAlpha_eq_lcaSum (fWeight : Int → Int) (alpha : Nat → Bool)
    (t : BTree) (i j : Nat) :
    mixedDiffAt (shiftCorner alpha allOnes) (evalWithAlpha fWeight alpha t) i j =
      lcaSum fWeight t i j := by
  dsimp [mixedDiffAt]
  have h1 : (fun k => shiftCorner alpha allOnes k) = shiftCorner alpha allOnes := rfl
  have h2 : (fun k => xor (shiftCorner alpha allOnes k) (Nat.beq i k)) =
      shiftCorner alpha (dropOne i) := by
    funext k; dsimp [shiftCorner, allOnes, dropOne]
    cases alpha k <;> cases Nat.beq i k <;> rfl
  have h3 : (fun k => xor (shiftCorner alpha allOnes k) (Nat.beq j k)) =
      shiftCorner alpha (dropOne j) := by
    funext k; dsimp [shiftCorner, allOnes, dropOne]
    cases alpha k <;> cases Nat.beq j k <;> rfl
  have h4 : (fun k => xor (shiftCorner alpha allOnes k) (Nat.beq i k || Nat.beq j k)) =
      shiftCorner alpha (dropTwo i j) := by
    funext k; dsimp [shiftCorner, allOnes, dropTwo]
    cases alpha k <;> cases Nat.beq i k <;> cases Nat.beq j k <;> rfl
  rw [h2, h3, h4,
      evalWithAlpha_shifted fWeight alpha t allOnes,
      evalWithAlpha_shifted fWeight alpha t (dropOne i),
      evalWithAlpha_shifted fWeight alpha t (dropOne j),
      evalWithAlpha_shifted fWeight alpha t (dropTwo i j)]
  exact mixedDiff_evalWith_eq_lcaSum fWeight t i j

/-- Single-node degree-n star with literal mask alpha: vanishes outside bar_alpha = 1 xor alpha. -/
def starMonom : (n : Nat) → (alpha x : Nat → Bool) → Int
  | 0,     _,     _ => 1
  | k + 1, alpha, x => ifb (xor (x k) (alpha k)) 1 0 * starMonom k alpha x

theorem starMonom_bar_alpha : (n : Nat) → (alpha : Nat → Bool) →
    starMonom n alpha (fun k => !(alpha k)) = 1
  | 0,     _     => rfl
  | k + 1, alpha => by
      dsimp [starMonom]
      have hk : xor (!(alpha k)) (alpha k) = true := by cases alpha k <;> rfl
      rw [hk, ifb_true, starMonom_bar_alpha k alpha, Int.one_mul]

theorem starMonom_zero_of_mismatch : (n : Nat) → (alpha x : Nat → Bool) → (r : Nat) →
    r < n → x r = alpha r → starMonom n alpha x = 0
  | 0,     _,     _, _, hr, _   => absurd hr (Nat.not_lt_zero _)
  | k + 1, alpha, x, r, hr, hrx => by
      dsimp [starMonom]
      by_cases hkr : r = k
      · subst hkr
        have hf : xor (x r) (alpha r) = false := by rw [hrx]; cases alpha r <;> rfl
        rw [hf, ifb_false, Int.zero_mul]
      · have hrk : r < k := by omega
        rw [starMonom_zero_of_mismatch k alpha x r hrk hrx, Int.mul_zero]

/-- Two distinct unknown-alpha stars vanish on every input outside their two spike points. -/
theorem star_alpha_indistinguishable_outside_spikes (n : Nat) (w1 w2 : Int)
    (alpha1 alpha2 x : Nat → Bool)
    (h1 : ∃ r1 < n, x r1 = alpha1 r1) (h2 : ∃ r2 < n, x r2 = alpha2 r2) :
    w1 * starMonom n alpha1 x = w2 * starMonom n alpha2 x := by
  obtain ⟨r1, hr1, hxr1⟩ := h1
  obtain ⟨r2, hr2, hxr2⟩ := h2
  rw [starMonom_zero_of_mismatch n alpha1 x r1 hr1 hxr1,
      starMonom_zero_of_mismatch n alpha2 x r2 hr2 hxr2,
      Int.mul_zero, Int.mul_zero]

/-! ### 4. Forward + Uncompute Toffoli Word Identity & Concrete Depth-5 Tree -/

def toffoliGate {q : Nat} (c1 c2 tgt : Fin q) : MonoGate q :=
  (toffoliPi c1 c2 tgt, fun _ => 1)

theorem compShiftPi_append {q : Nat} : (w1 w2 : List (MonoGate q)) → (x : BV q) →
    compShiftPi (w1 ++ w2) x = compShiftPi w2 (compShiftPi w1 x)
  | [],      _, _ => rfl
  | g :: gs, w2, x => compShiftPi_append gs w2 (g.1 x)

theorem compMultPhi_append {q : Nat} : (w1 w2 : List (MonoGate q)) → (x : BV q) →
    compMultPhi (w1 ++ w2) x = compMultPhi w1 x * compMultPhi w2 (compShiftPi w1 x)
  | [],      _, x => by dsimp [compMultPhi, compShiftPi]; rw [Int.one_mul]
  | g :: gs, w2, x => by
      dsimp [compMultPhi, compShiftPi]
      rw [compMultPhi_append gs w2 (g.1 x), Int.mul_assoc]

theorem compShiftPi_reverse_invol_all_q {q : Nat} :
    (w : List (MonoGate q)) → (hinv : ∀ g ∈ w, ∀ x : BV q, g.1 (g.1 x) = x) → (x : BV q) →
      compShiftPi (w ++ w.reverse) x = x
  | [],      _,    _ => rfl
  | g :: gs, hinv, x => by
      have hg : ∀ y : BV q, g.1 (g.1 y) = y := hinv g (List.Mem.head gs)
      have hgs : ∀ h ∈ gs, ∀ y : BV q, h.1 (h.1 y) = y :=
        fun h hm => hinv h (List.Mem.tail g hm)
      have h1 : (g :: gs) ++ (g :: gs).reverse = g :: ((gs ++ gs.reverse) ++ [g]) := by
        simp only [List.reverse_cons, List.cons_append, List.append_assoc]
      rw [h1]
      dsimp [compShiftPi]
      rw [compShiftPi_append (gs ++ gs.reverse) [g] (g.1 x),
          compShiftPi_reverse_invol_all_q gs hgs (g.1 x)]
      dsimp [compShiftPi]
      exact hg x

theorem compMultPhi_unit {q : Nat} :
    (w : List (MonoGate q)) → (hunit : ∀ g ∈ w, ∀ x : BV q, g.2 x = 1) → (x : BV q) →
      compMultPhi w x = 1
  | [],      _,     _ => rfl
  | g :: gs, hunit, x => by
      have hg : g.2 x = 1 := hunit g (List.Mem.head gs) x
      have hgs : ∀ h ∈ gs, ∀ y : BV q, h.2 y = 1 :=
        fun h hm => hunit h (List.Mem.tail g hm)
      dsimp [compMultPhi]
      rw [hg, compMultPhi_unit gs hgs (g.1 x), Int.one_mul]

/-- Any forward Toffoli list followed by its reversal uncomputes identically to identity,
    preserving Weyl chart = 1 across all (u, x) and all q >= 0. -/
theorem toffoli_word_uncompute_id_all_q {q : Nat}
    (specs : List (Fin q × Fin q × Fin q))
    (hdisj : ∀ s ∈ specs, s.2.2 ≠ s.1 ∧ s.2.2 ≠ s.2.1) (u x : BV q) :
    let fwd := specs.map (fun s => toffoliGate s.1 s.2.1 s.2.2)
    compShiftPi (fwd ++ fwd.reverse) x = x ∧
    weylChart (execMonoWordMat (fwd ++ fwd.reverse)) u x = 1 := by
  intro fwd
  have hinv : ∀ g ∈ fwd, ∀ y : BV q, g.1 (g.1 y) = y := by
    intro g hg y
    rw [List.mem_map] at hg
    obtain ⟨s, hs, rfl⟩ := hg
    obtain ⟨hc1, hc2⟩ := hdisj s hs
    exact (toffoli_invol_and_weyl_all_q s.1 s.2.1 s.2.2 hc1 hc2 idMatBV u y).1
  have hunit : ∀ g ∈ (fwd ++ fwd.reverse), ∀ y : BV q, g.2 y = 1 := by
    intro g hg y
    rw [List.mem_append, List.mem_reverse, List.mem_map] at hg
    rcases hg with hmem | hmem
    · obtain ⟨s, _, rfl⟩ := hmem
      rfl
    · obtain ⟨s, _, rfl⟩ := hmem
      rfl
  have hshift := compShiftPi_reverse_invol_all_q fwd hinv x
  have hmult := compMultPhi_unit (fwd ++ fwd.reverse) hunit x
  refine ⟨hshift, ?_⟩
  rw [weylChart_mono_word_all_q, hshift, hmult, bxor_self, bdot_zero_right]
  rfl

/-- Concrete depth-(2L+1)=5 Toffoli ancilla realization on q=7 wires (n=4 balanced tree). -/
def tree4ForwardPi (x : BV 7) : BV 7 :=
  let x1 := toffoliPi ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ x
  let x2 := toffoliPi ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ x1
  toffoliPi ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ x2

def tree4CleanPi (x : BV 7) : BV 7 :=
  let fwd := tree4ForwardPi x
  let u1 := toffoliPi ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ fwd
  let u2 := toffoliPi ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ u1
  toffoliPi ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ u2

theorem tree4_ancilla_compute_and_uncompute :
    ∀ x0 x1 x2 x3 : Bool,
      let inp : BV 7 := (x0, (x1, (x2, (x3, (false, (false, (false, ())))))))
      let mid := tree4ForwardPi inp
      bget mid ⟨4, by decide⟩ = (x0 && x1) ∧
      bget mid ⟨5, by decide⟩ = (x2 && x3) ∧
      bget mid ⟨6, by decide⟩ = ((x0 && x1) && (x2 && x3)) ∧
      tree4CleanPi inp = inp := by
  intro x0 x1 x2 x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

end TreeWeyl
