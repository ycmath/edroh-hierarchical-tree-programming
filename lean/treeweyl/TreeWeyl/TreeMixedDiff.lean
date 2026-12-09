/-
  TreeWeyl.TreeMixedDiff — Core Lean 4 formalization of:
    1. Inductive binary-tree 4-point mixed-difference LCA identity for ALL trees
       and arbitrary nonzero signed weights.
    2. Strict 3-point ultrametricity of the EDROH support rail h^(s)(i, j) across
       ALL signed trees (rescuing centroid-edge reconstruction with 0 extra queries).
    3. Exact EDROH conflict localization:
         h^(s)(i, j) - |h^(p)(i, j)| = 2 * min(M_+(LCA(i, j)), M_-(LCA(i, j))),
       detecting mixed-sign ancestor chains in a single dual-rail readout.
    4. Exact n=3 and n=4 single-rail failure witnesses (zero mixed diff, ultrametric
       violation, and grandparent-root height collision).
    5. Exact extension to arbitrary fan-in rooted trees GTree.
    6. Passive root-indistinguishability lemma, ternary decision-tree 3^Q counting
       lower bound, and additive noise comparison stability (16*eta and canonical 8*eta).

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import TreeWeyl.MonomialWeyl

namespace TreeWeyl

def imin (a b : Int) : Int := if a ≤ b then a else b
def posPart (w : Int) : Int := if 0 < w then w else 0
def negPart (w : Int) : Int := if w < 0 then -w else 0

/-- Decidable-free Boolean branch on Int, avoiding Decidable motive dependencies. -/
def ifb (b : Bool) (t e : Int) : Int :=
  match b with
  | true  => t
  | false => e

theorem ifb_true (t e : Int) : ifb true t e = t := rfl
theorem ifb_false (t e : Int) : ifb false t e = e := rfl

theorem posPart_nonneg (w : Int) : 0 ≤ posPart w := by
  unfold posPart; by_cases h : 0 < w <;> simp only [h, ite_true, ite_false] <;> omega

theorem negPart_nonneg (w : Int) : 0 ≤ negPart w := by
  unfold negPart; by_cases h : w < 0 <;> simp only [h, ite_true, ite_false] <;> omega

theorem iabs_eq_pos_add_neg (w : Int) : iabs w = posPart w + negPart w := by
  unfold iabs posPart negPart
  by_cases h1 : 0 < w <;> by_cases h2 : w < 0 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

theorem id_eq_pos_sub_neg (w : Int) : w = posPart w - negPart w := by
  unfold posPart negPart
  by_cases h1 : 0 < w <;> by_cases h2 : w < 0 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

/-! ### 1. Inductive Binary Trees, Corner Probes, and 4-Point Mixed Differences -/

inductive BTree where
  | leaf : Nat → BTree
  | node : Int → BTree → BTree → BTree

def containsLeaf (k : Nat) : BTree → Bool
  | .leaf j     => Nat.beq k j
  | .node _ l r => containsLeaf k l || containsLeaf k r

def validDisjoint : BTree → Prop
  | .leaf _     => True
  | .node _ l r =>
      validDisjoint l ∧ validDisjoint r ∧
      (∀ k : Nat, ¬ (containsLeaf k l = true ∧ containsLeaf k r = true))

def nonzeroWeights : BTree → Prop
  | .leaf _     => True
  | .node w l r => w ≠ 0 ∧ nonzeroWeights l ∧ nonzeroWeights r

def subMonom : BTree → (Nat → Bool) → Int
  | .leaf j,     x => ifb (x j) 1 0
  | .node _ l r, x => subMonom l x * subMonom r x

def evalWith (fWeight : Int → Int) : BTree → (Nat → Bool) → Int
  | .leaf _,     _ => 0
  | .node w l r, x => fWeight w * subMonom (.node w l r) x + evalWith fWeight l x + evalWith fWeight r x

def evalSigned (t : BTree) (x : Nat → Bool) : Int := evalWith id t x
def evalSupport (t : BTree) (x : Nat → Bool) : Int := evalWith iabs t x
def evalPlusRail (t : BTree) (x : Nat → Bool) : Int := evalWith posPart t x
def evalMinusRail (t : BTree) (x : Nat → Bool) : Int := evalWith negPart t x

def allOnes : Nat → Bool := fun _ => true
def dropOne (i : Nat) : Nat → Bool := fun k => !(Nat.beq i k)
def dropTwo (i j : Nat) : Nat → Bool := fun k => !(Nat.beq i k) && !(Nat.beq j k)

def mixedDiff (f : (Nat → Bool) → Int) (i j : Nat) : Int :=
  f allOnes - f (dropOne i) - f (dropOne j) + f (dropTwo i j)

def lcaSum (fWeight : Int → Int) : BTree → Nat → Nat → Int
  | .leaf _,     _, _ => 0
  | .node w l r, i, j =>
      ifb (containsLeaf i (.node w l r) && containsLeaf j (.node w l r)) (fWeight w) 0 +
      lcaSum fWeight l i j + lcaSum fWeight r i j

theorem subMonom_allOnes : (t : BTree) → subMonom t allOnes = 1
  | .leaf _     => rfl
  | .node _ l r => by
      simp only [subMonom, subMonom_allOnes l, subMonom_allOnes r, Int.mul_one]

theorem subMonom_dropOne : (t : BTree) → (i : Nat) →
    subMonom t (dropOne i) = ifb (containsLeaf i t) 0 1
  | .leaf j, i => by
      dsimp [subMonom, dropOne, containsLeaf]
      cases Nat.beq i j <;> rfl
  | .node _ l r, i => by
      dsimp [subMonom, containsLeaf]
      rw [subMonom_dropOne l i, subMonom_dropOne r i]
      cases containsLeaf i l <;> cases containsLeaf i r <;> rfl

theorem subMonom_dropTwo : (t : BTree) → (i j : Nat) →
    subMonom t (dropTwo i j) = ifb (containsLeaf i t || containsLeaf j t) 0 1
  | .leaf m, i, j => by
      dsimp [subMonom, dropTwo, containsLeaf]
      cases Nat.beq i m <;> cases Nat.beq j m <;> rfl
  | .node _ l r, i, j => by
      dsimp [subMonom, containsLeaf]
      rw [subMonom_dropTwo l i j, subMonom_dropTwo r i j]
      cases containsLeaf i l <;> cases containsLeaf j l <;>
        cases containsLeaf i r <;> cases containsLeaf j r <;> rfl

theorem mixedDiff_subMonom (t : BTree) (i j : Nat) :
    mixedDiff (subMonom t) i j =
      ifb (containsLeaf i t && containsLeaf j t) 1 0 := by
  dsimp [mixedDiff]
  rw [subMonom_allOnes, subMonom_dropOne t i, subMonom_dropOne t j, subMonom_dropTwo]
  cases containsLeaf i t <;> cases containsLeaf j t <;> rfl

theorem mixedDiff_add (f g : (Nat → Bool) → Int) (i j : Nat) :
    mixedDiff (fun x => f x + g x) i j = mixedDiff f i j + mixedDiff g i j := by
  dsimp [mixedDiff]
  omega

theorem mixedDiff_sub (f g : (Nat → Bool) → Int) (i j : Nat) :
    mixedDiff (fun x => f x - g x) i j = mixedDiff f i j - mixedDiff g i j := by
  dsimp [mixedDiff]
  omega

theorem mixedDiff_scale (c : Int) (f : (Nat → Bool) → Int) (i j : Nat) :
    mixedDiff (fun x => c * f x) i j = c * mixedDiff f i j := by
  dsimp [mixedDiff]
  calc (c * f allOnes - c * f (dropOne i) - c * f (dropOne j) + c * f (dropTwo i j))
      = c * (f allOnes - f (dropOne i)) - c * f (dropOne j) + c * f (dropTwo i j) := by
          rw [← Int.mul_sub]
    _ = c * (f allOnes - f (dropOne i) - f (dropOne j)) + c * f (dropTwo i j) := by
          rw [← Int.mul_sub]
    _ = c * (f allOnes - f (dropOne i) - f (dropOne j) + f (dropTwo i j)) := by
          rw [← Int.mul_add]

/-- Target B2 Core Theorem: Inductive Binary Tree LCA Mixed-Difference Identity. -/
theorem mixedDiff_evalWith_eq_lcaSum (fWeight : Int → Int) :
    (t : BTree) → (i j : Nat) →
      mixedDiff (evalWith fWeight t) i j = lcaSum fWeight t i j
  | .leaf _,     _, _ => rfl
  | .node w l r, i, j => by
      have heq : evalWith fWeight (.node w l r) =
          (fun x => (fWeight w * subMonom (.node w l r) x + evalWith fWeight l x) + evalWith fWeight r x) := by
        funext x; dsimp [evalWith]
      dsimp [lcaSum]
      rw [heq, mixedDiff_add, mixedDiff_add, mixedDiff_scale, mixedDiff_subMonom,
          mixedDiff_evalWith_eq_lcaSum fWeight l i j,
          mixedDiff_evalWith_eq_lcaSum fWeight r i j]
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        simp only [ifb, Int.mul_zero, Int.mul_one]

theorem lcaSum_zero_of_not_left (fWeight : Int → Int) :
    (t : BTree) → (i j : Nat) → containsLeaf i t = false → lcaSum fWeight t i j = 0
  | .leaf _,     _, _, _  => rfl
  | .node _ l r, i, j, ha => by
      dsimp [containsLeaf] at ha
      have hal : containsLeaf i l = false := by
        revert ha; cases containsLeaf i l <;> cases containsLeaf i r <;> intro h <;> first | rfl | cases h
      have har : containsLeaf i r = false := by
        revert ha; cases containsLeaf i l <;> cases containsLeaf i r <;> intro h <;> first | rfl | cases h
      dsimp [lcaSum, containsLeaf]
      rw [hal, har, Bool.or_false, Bool.false_and, ifb_false,
          lcaSum_zero_of_not_left fWeight l i j hal,
          lcaSum_zero_of_not_left fWeight r i j har]
      rfl

theorem lcaSum_zero_of_not_right (fWeight : Int → Int) :
    (t : BTree) → (i j : Nat) → containsLeaf j t = false → lcaSum fWeight t i j = 0
  | .leaf _,     _, _, _  => rfl
  | .node _ l r, i, j, hb => by
      dsimp [containsLeaf] at hb
      have hbl : containsLeaf j l = false := by
        revert hb; cases containsLeaf j l <;> cases containsLeaf j r <;> intro h <;> first | rfl | cases h
      have hbr : containsLeaf j r = false := by
        revert hb; cases containsLeaf j l <;> cases containsLeaf j r <;> intro h <;> first | rfl | cases h
      dsimp [lcaSum, containsLeaf]
      rw [hbl, hbr, Bool.or_false, Bool.and_false, ifb_false,
          lcaSum_zero_of_not_right fWeight l i j hbl,
          lcaSum_zero_of_not_right fWeight r i j hbr]
      rfl

theorem lcaSum_split_at_root (fWeight : Int → Int) (w : Int) (l r : BTree) (i j : Nat)
    (hdisj : ∀ k : Nat, ¬ (containsLeaf k l = true ∧ containsLeaf k r = true))
    (hi : containsLeaf i l = true) (hj : containsLeaf j r = true) :
    lcaSum fWeight (.node w l r) i j = fWeight w := by
  have hj_not_l : containsLeaf j l = false := by
    cases hjl : containsLeaf j l
    · rfl
    · exact absurd ⟨hjl, hj⟩ (hdisj j)
  have hi_not_r : containsLeaf i r = false := by
    cases hir : containsLeaf i r
    · rfl
    · exact absurd ⟨hi, hir⟩ (hdisj i)
  dsimp [lcaSum, containsLeaf]
  rw [hi, hj, Bool.true_or, Bool.or_true, Bool.true_and, ifb_true,
      lcaSum_zero_of_not_right fWeight l i j hj_not_l,
      lcaSum_zero_of_not_left fWeight r i j hi_not_r]
  omega

theorem lcaSum_split_at_root_symm (fWeight : Int → Int) (w : Int) (l r : BTree) (i j : Nat)
    (hdisj : ∀ k : Nat, ¬ (containsLeaf k l = true ∧ containsLeaf k r = true))
    (hi : containsLeaf i r = true) (hj : containsLeaf j l = true) :
    lcaSum fWeight (.node w l r) i j = fWeight w := by
  have hj_not_r : containsLeaf j r = false := by
    cases hjr : containsLeaf j r
    · rfl
    · exact absurd ⟨hj, hjr⟩ (hdisj j)
  have hi_not_l : containsLeaf i l = false := by
    cases hil : containsLeaf i l
    · rfl
    · exact absurd ⟨hil, hi⟩ (hdisj i)
  dsimp [lcaSum, containsLeaf]
  rw [hi, hj, Bool.true_or, Bool.or_true, Bool.true_and, ifb_true,
      lcaSum_zero_of_not_left fWeight l i j hi_not_l,
      lcaSum_zero_of_not_right fWeight r i j hj_not_r]
  omega

/-! ### 2. Strict 3-Point Ultrametricity of the EDROH Support Rail -/

theorem lcaSum_iabs_nonneg : (t : BTree) → (i j : Nat) → 0 ≤ lcaSum iabs t i j
  | .leaf _,     _, _ => by dsimp [lcaSum]; omega
  | .node w l r, i, j => by
      dsimp [lcaSum]
      have hw := iabs_nonneg w
      have ihl := lcaSum_iabs_nonneg l i j
      have ihr := lcaSum_iabs_nonneg r i j
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        dsimp [ifb] <;> omega

theorem iabs_pos_of_ne {w : Int} (hw : w ≠ 0) : 0 < iabs w := by
  unfold iabs
  by_cases h : w < 0 <;> simp only [h, ite_true, ite_false] <;> omega

theorem lcaSum_iabs_pos : (t : BTree) → nonzeroWeights t → (i j : Nat) →
    i ≠ j → containsLeaf i t = true → containsLeaf j t = true →
    0 < lcaSum iabs t i j
  | .leaf k, _, i, j, hne, hi, hj => by
      dsimp [containsLeaf] at hi hj
      have hik : i = k := Nat.eq_of_beq_eq_true hi
      have hjk : j = k := Nat.eq_of_beq_eq_true hj
      exact False.elim (hne (hik.trans hjk.symm))
  | .node w l r, hnz, i, j, _, hi, hj => by
      have hw : 0 < iabs w := iabs_pos_of_ne hnz.1
      have h1 := lcaSum_iabs_nonneg l i j
      have h2 := lcaSum_iabs_nonneg r i j
      dsimp [lcaSum]
      rw [hi, hj]
      simp only [Bool.and_self, ifb]
      omega

/-- Helper reducing a node's lcaSum when both leaves lie in one child. -/
private theorem lcaSum_node_in_r (fWeight : Int → Int) (w : Int) (l r : BTree) (i j : Nat)
    (hil : containsLeaf i l = false) (hir : containsLeaf i r = true) (hjr : containsLeaf j r = true) :
    lcaSum fWeight (.node w l r) i j = fWeight w + lcaSum fWeight r i j := by
  simp only [lcaSum, containsLeaf, hir, hjr, Bool.or_true, Bool.and_self, ifb_true,
             lcaSum_zero_of_not_left fWeight l i j hil]
  omega

private theorem lcaSum_node_in_l (fWeight : Int → Int) (w : Int) (l r : BTree) (i j : Nat)
    (hil : containsLeaf i l = true) (hjl : containsLeaf j l = true) (hir : containsLeaf i r = false) :
    lcaSum fWeight (.node w l r) i j = fWeight w + lcaSum fWeight l i j := by
  simp only [lcaSum, containsLeaf, hil, hjl, Bool.true_or, Bool.and_self, ifb_true,
             lcaSum_zero_of_not_left fWeight r i j hir]
  omega

/-- Strict 3-Point Ultrametricity Theorem on Support Rail h^(s):
    For EVERY valid nonzero-weighted binary tree t and ANY three distinct leaves
    i, j, k in t, the two smallest of (h^(s)(i,j), h^(s)(i,k), h^(s)(j,k)) are EQUAL
    and STRICTLY LESS than the third! -/
theorem support_ultrametric_all_trees :
    (t : BTree) → validDisjoint t → nonzeroWeights t → (i j k : Nat) →
    i ≠ j → i ≠ k → j ≠ k →
    containsLeaf i t = true → containsLeaf j t = true → containsLeaf k t = true →
    (lcaSum iabs t i k = lcaSum iabs t j k ∧ lcaSum iabs t i k < lcaSum iabs t i j) ∨
    (lcaSum iabs t i j = lcaSum iabs t j k ∧ lcaSum iabs t i j < lcaSum iabs t i k) ∨
    (lcaSum iabs t i j = lcaSum iabs t i k ∧ lcaSum iabs t i j < lcaSum iabs t j k)
  | .leaf m, _, _, i, j, _, hij, _, _, hi, hj, _ => by
      dsimp [containsLeaf] at hi hj
      exact False.elim (hij ((Nat.eq_of_beq_eq_true hi).trans (Nat.eq_of_beq_eq_true hj).symm))
  | .node w l r, hvd, hnz, i, j, k, hij, hik, hjk, hi, hj, hk => by
      obtain ⟨hvdl, hvdr, hdisj⟩ := hvd
      obtain ⟨_, hnzl, hnzr⟩ := hnz
      dsimp [containsLeaf] at hi hj hk
      cases hil : containsLeaf i l <;> cases hjl : containsLeaf j l <;> cases hkl : containsLeaf k l
      · -- none in l -> all three in r
        have hir : containsLeaf i r = true := by revert hi; rw [hil]; cases containsLeaf i r <;> intro h <;> first | rfl | cases h
        have hjr : containsLeaf j r = true := by revert hj; rw [hjl]; cases containsLeaf j r <;> intro h <;> first | rfl | cases h
        have hkr : containsLeaf k r = true := by revert hk; rw [hkl]; cases containsLeaf k r <;> intro h <;> first | rfl | cases h
        have ih := support_ultrametric_all_trees r hvdr hnzr i j k hij hik hjk hir hjr hkr
        rw [lcaSum_node_in_r iabs w l r i j hil hir hjr,
            lcaSum_node_in_r iabs w l r i k hil hir hkr,
            lcaSum_node_in_r iabs w l r j k hjl hjr hkr]
        rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> omega
        · right; left; constructor <;> omega
        · right; right; constructor <;> omega
      · -- k in l; i, j in r
        have hir : containsLeaf i r = true := by revert hi; rw [hil]; cases containsLeaf i r <;> intro h <;> first | rfl | cases h
        have hjr : containsLeaf j r = true := by revert hj; rw [hjl]; cases containsLeaf j r <;> intro h <;> first | rfl | cases h
        have h_ik := lcaSum_split_at_root_symm iabs w l r i k hdisj hir hkl
        have h_jk := lcaSum_split_at_root_symm iabs w l r j k hdisj hjr hkl
        have h_ij := lcaSum_node_in_r iabs w l r i j hil hir hjr
        have hpos := lcaSum_iabs_pos r hnzr i j hij hir hjr
        left; rw [h_ik, h_jk, h_ij]; constructor <;> omega
      · -- j in l; i, k in r
        have hir : containsLeaf i r = true := by revert hi; rw [hil]; cases containsLeaf i r <;> intro h <;> first | rfl | cases h
        have hkr : containsLeaf k r = true := by revert hk; rw [hkl]; cases containsLeaf k r <;> intro h <;> first | rfl | cases h
        have h_ij := lcaSum_split_at_root_symm iabs w l r i j hdisj hir hjl
        have h_jk := lcaSum_split_at_root iabs w l r j k hdisj hjl hkr
        have h_ik := lcaSum_node_in_r iabs w l r i k hil hir hkr
        have hpos := lcaSum_iabs_pos r hnzr i k hik hir hkr
        right; left; rw [h_ij, h_jk, h_ik]; constructor <;> omega
      · -- j, k in l; i in r
        have hir : containsLeaf i r = true := by revert hi; rw [hil]; cases containsLeaf i r <;> intro h <;> first | rfl | cases h
        have hjr_f : containsLeaf j r = false := by
          cases hjr : containsLeaf j r; rfl; exact absurd ⟨hjl, hjr⟩ (hdisj j)
        have h_ij := lcaSum_split_at_root_symm iabs w l r i j hdisj hir hjl
        have h_ik := lcaSum_split_at_root_symm iabs w l r i k hdisj hir hkl
        have h_jk := lcaSum_node_in_l iabs w l r j k hjl hkl hjr_f
        have hpos := lcaSum_iabs_pos l hnzl j k hjk hjl hkl
        right; right; rw [h_ij, h_ik, h_jk]; constructor <;> omega
      · -- i in l; j, k in r
        have hjr : containsLeaf j r = true := by revert hj; rw [hjl]; cases containsLeaf j r <;> intro h <;> first | rfl | cases h
        have hkr : containsLeaf k r = true := by revert hk; rw [hkl]; cases containsLeaf k r <;> intro h <;> first | rfl | cases h
        have h_ij := lcaSum_split_at_root iabs w l r i j hdisj hil hjr
        have h_ik := lcaSum_split_at_root iabs w l r i k hdisj hil hkr
        have h_jk := lcaSum_node_in_r iabs w l r j k hjl hjr hkr
        have hpos := lcaSum_iabs_pos r hnzr j k hjk hjr hkr
        right; right; rw [h_ij, h_ik, h_jk]; constructor <;> omega
      · -- i, k in l; j in r
        have hjr : containsLeaf j r = true := by revert hj; rw [hjl]; cases containsLeaf j r <;> intro h <;> first | rfl | cases h
        have hir_f : containsLeaf i r = false := by
          cases hir : containsLeaf i r; rfl; exact absurd ⟨hil, hir⟩ (hdisj i)
        have h_ij := lcaSum_split_at_root iabs w l r i j hdisj hil hjr
        have h_jk := lcaSum_split_at_root_symm iabs w l r j k hdisj hjr hkl
        have h_ik := lcaSum_node_in_l iabs w l r i k hil hkl hir_f
        have hpos := lcaSum_iabs_pos l hnzl i k hik hil hkl
        right; left; rw [h_ij, h_jk, h_ik]; constructor <;> omega
      · -- i, j in l; k in r
        have hkr : containsLeaf k r = true := by revert hk; rw [hkl]; cases containsLeaf k r <;> intro h <;> first | rfl | cases h
        have hir_f : containsLeaf i r = false := by
          cases hir : containsLeaf i r; rfl; exact absurd ⟨hil, hir⟩ (hdisj i)
        have h_ik := lcaSum_split_at_root iabs w l r i k hdisj hil hkr
        have h_jk := lcaSum_split_at_root iabs w l r j k hdisj hjl hkr
        have h_ij := lcaSum_node_in_l iabs w l r i j hil hjl hir_f
        have hpos := lcaSum_iabs_pos l hnzl i j hij hil hjl
        left; rw [h_ik, h_jk, h_ij]; constructor <;> omega
      · -- all three in l
        have ih := support_ultrametric_all_trees l hvdl hnzl i j k hij hik hjk hil hjl hkl
        have hir_f : containsLeaf i r = false := by
          cases hir : containsLeaf i r; rfl; exact absurd ⟨hil, hir⟩ (hdisj i)
        have hjr_f : containsLeaf j r = false := by
          cases hjr : containsLeaf j r; rfl; exact absurd ⟨hjl, hjr⟩ (hdisj j)
        rw [lcaSum_node_in_l iabs w l r i j hil hjl hir_f,
            lcaSum_node_in_l iabs w l r i k hil hkl hir_f,
            lcaSum_node_in_l iabs w l r j k hjl hkl hjr_f]
        rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> omega
        · right; left; constructor <;> omega
        · right; right; constructor <;> omega

/-! ### 3. EDROH Dual-Rail Signed-Tree Rescue & Conflict Localization -/

theorem lcaSum_add_eq (f g : Int → Int) : (t : BTree) → (i j : Nat) →
    lcaSum (fun w => f w + g w) t i j = lcaSum f t i j + lcaSum g t i j
  | .leaf _,     _, _ => rfl
  | .node w l r, i, j => by
      dsimp [lcaSum]
      rw [lcaSum_add_eq f g l i j, lcaSum_add_eq f g r i j]
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        dsimp [ifb] <;> omega

theorem lcaSum_sub_eq (f g : Int → Int) : (t : BTree) → (i j : Nat) →
    lcaSum (fun w => f w - g w) t i j = lcaSum f t i j - lcaSum g t i j
  | .leaf _,     _, _ => rfl
  | .node w l r, i, j => by
      dsimp [lcaSum]
      rw [lcaSum_sub_eq f g l i j, lcaSum_sub_eq f g r i j]
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        dsimp [ifb] <;> omega

theorem lcaSum_congr_fn (f g : Int → Int) (hfg : ∀ w, f w = g w) :
    (t : BTree) → (i j : Nat) → lcaSum f t i j = lcaSum g t i j
  | .leaf _,     _, _ => rfl
  | .node w l r, i, j => by
      dsimp [lcaSum]
      rw [hfg w, lcaSum_congr_fn f g hfg l i j, lcaSum_congr_fn f g hfg r i j]

theorem lcaSum_posPart_nonneg : (t : BTree) → (i j : Nat) → 0 ≤ lcaSum posPart t i j
  | .leaf _,     _, _ => by dsimp [lcaSum]; omega
  | .node w l r, i, j => by
      dsimp [lcaSum]
      have hw := posPart_nonneg w
      have ihl := lcaSum_posPart_nonneg l i j
      have ihr := lcaSum_posPart_nonneg r i j
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        dsimp [ifb] <;> omega

theorem lcaSum_negPart_nonneg : (t : BTree) → (i j : Nat) → 0 ≤ lcaSum negPart t i j
  | .leaf _,     _, _ => by dsimp [lcaSum]; omega
  | .node w l r, i, j => by
      dsimp [lcaSum]
      have hw := negPart_nonneg w
      have ihl := lcaSum_negPart_nonneg l i j
      have ihr := lcaSum_negPart_nonneg r i j
      cases containsLeaf i (.node w l r) && containsLeaf j (.node w l r) <;>
        dsimp [ifb] <;> omega

/-- Target B2 Theorem (EDROH Conflict Localization on Signed Trees):
    On ANY signed binary tree t and ANY leaf pair (i, j):
      1) h^(s)(i, j) = M_+(LCA(i,j)) + M_-(LCA(i,j)),
      2) h^(p)(i, j) = M_+(LCA(i,j)) - M_-(LCA(i,j)),
      3) Delta_2(i, j) = h^(s)(i, j) - |h^(p)(i, j)| = 2 * min(M_+, M_-),
      4) Delta_2(i, j) > 0 iff BOTH positive and negative weights occur on the
         root-to-LCA(i, j) chain (CON detection & localization!). -/
theorem edroh_tree_conflict_localization (t : BTree) (i j : Nat) :
    let hs := mixedDiff (evalSupport t) i j
    let hp := mixedDiff (evalSigned t) i j
    let mp := lcaSum posPart t i j
    let mn := lcaSum negPart t i j
    hs = mp + mn ∧
    hp = mp - mn ∧
    hs - iabs hp = 2 * imin mp mn ∧
    (0 < hs - iabs hp ↔ (0 < mp ∧ 0 < mn)) := by
  have hs_eq : mixedDiff (evalSupport t) i j = lcaSum posPart t i j + lcaSum negPart t i j := by
    change mixedDiff (evalWith iabs t) i j = lcaSum posPart t i j + lcaSum negPart t i j
    rw [mixedDiff_evalWith_eq_lcaSum iabs t i j,
        lcaSum_congr_fn iabs (fun w => posPart w + negPart w) iabs_eq_pos_add_neg,
        lcaSum_add_eq]
  have hp_eq : mixedDiff (evalSigned t) i j = lcaSum posPart t i j - lcaSum negPart t i j := by
    change mixedDiff (evalWith id t) i j = lcaSum posPart t i j - lcaSum negPart t i j
    rw [mixedDiff_evalWith_eq_lcaSum id t i j,
        lcaSum_congr_fn id (fun w => posPart w - negPart w) id_eq_pos_sub_neg,
        lcaSum_sub_eq]
  have hmp := lcaSum_posPart_nonneg t i j
  have hmn := lcaSum_negPart_nonneg t i j
  refine ⟨hs_eq, hp_eq, ?_, ?_⟩
  · rw [hs_eq, hp_eq]
    unfold iabs imin
    by_cases hlt : lcaSum posPart t i j - lcaSum negPart t i j < 0 <;>
      by_cases hle : lcaSum posPart t i j ≤ lcaSum negPart t i j <;>
      simp only [hlt, hle, ite_true, ite_false] <;> omega
  · rw [hs_eq, hp_eq]
    unfold iabs
    by_cases hlt : lcaSum posPart t i j - lcaSum negPart t i j < 0 <;>
      simp only [hlt, ite_true, ite_false] <;>
      constructor <;> intro h <;> (first | (constructor <;> omega) | omega)

/-! ### 4. Explicit n=3 and n=4 Single-Rail Failure Witnesses -/

def witTree3 : BTree := .node 1 (.node (-1) (.leaf 0) (.leaf 1)) (.leaf 2)
def witTree4 : BTree := .node 2 (.node (-1) (.node 1 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

theorem single_rail_n3_witness :
    mixedDiff (evalSigned witTree3) 0 1 = 0 ∧
    mixedDiff (evalSigned witTree3) 0 2 = 1 ∧
    mixedDiff (evalSigned witTree3) 1 2 = 1 ∧
    mixedDiff (evalSupport witTree3) 0 1 = 2 ∧
    mixedDiff (evalSupport witTree3) 0 2 = 1 ∧
    mixedDiff (evalSupport witTree3) 0 1 - iabs (mixedDiff (evalSigned witTree3) 0 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem single_rail_n4_height_collision :
    mixedDiff (evalSigned witTree4) 0 3 = 2 ∧
    mixedDiff (evalSigned witTree4) 0 2 = 1 ∧
    mixedDiff (evalSigned witTree4) 0 1 = 2 ∧
    mixedDiff (evalSupport witTree4) 0 3 = 2 ∧
    mixedDiff (evalSupport witTree4) 0 2 = 3 ∧
    mixedDiff (evalSupport witTree4) 0 1 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### 5. Exact Extension to Arbitrary Fan-In Rooted Trees GTree -/

inductive GTree where
  | leaf : Nat → GTree
  | node : Int → List GTree → GTree

mutual
  def containsLeafG (k : Nat) : GTree → Bool
    | .leaf j     => Nat.beq k j
    | .node _ cs  => containsLeafGList k cs

  def containsLeafGList (k : Nat) : List GTree → Bool
    | []      => false
    | c :: cs => containsLeafG k c || containsLeafGList k cs
end

mutual
  def subMonomG (x : Nat → Bool) : GTree → Int
    | .leaf j    => ifb (x j) 1 0
    | .node _ cs => subMonomGList x cs

  def subMonomGList (x : Nat → Bool) : List GTree → Int
    | []      => 1
    | c :: cs => subMonomG x c * subMonomGList x cs
end

mutual
  def evalWithG (fWeight : Int → Int) (x : Nat → Bool) : GTree → Int
    | .leaf _     => 0
    | .node w cs  => fWeight w * subMonomG x (.node w cs) + evalWithGList fWeight x cs

  def evalWithGList (fWeight : Int → Int) (x : Nat → Bool) : List GTree → Int
    | []      => 0
    | c :: cs => evalWithG fWeight x c + evalWithGList fWeight x cs
end

mutual
  def lcaSumG (fWeight : Int → Int) (i j : Nat) : GTree → Int
    | .leaf _    => 0
    | .node w cs =>
        ifb (containsLeafG i (.node w cs) && containsLeafG j (.node w cs)) (fWeight w) 0 +
        lcaSumGList fWeight i j cs

  def lcaSumGList (fWeight : Int → Int) (i j : Nat) : List GTree → Int
    | []      => 0
    | c :: cs => lcaSumG fWeight i j c + lcaSumGList fWeight i j cs
end

mutual
  theorem subMonomG_allOnes : (t : GTree) → subMonomG allOnes t = 1
    | .leaf _    => rfl
    | .node _ cs => subMonomGList_allOnes cs

  theorem subMonomGList_allOnes : (cs : List GTree) → subMonomGList allOnes cs = 1
    | []      => rfl
    | c :: cs => by
        dsimp [subMonomGList]
        rw [subMonomG_allOnes c, subMonomGList_allOnes cs]
        rfl
end

mutual
  theorem subMonomG_dropOne : (t : GTree) → (i : Nat) →
      subMonomG (dropOne i) t = ifb (containsLeafG i t) 0 1
    | .leaf j, i => by
        dsimp [subMonomG, dropOne, containsLeafG]
        cases Nat.beq i j <;> rfl
    | .node _ cs, i => by
        dsimp [subMonomG, containsLeafG]
        exact subMonomGList_dropOne cs i

  theorem subMonomGList_dropOne : (cs : List GTree) → (i : Nat) →
      subMonomGList (dropOne i) cs = ifb (containsLeafGList i cs) 0 1
    | [],      _ => rfl
    | c :: cs, i => by
        dsimp [subMonomGList, containsLeafGList]
        rw [subMonomG_dropOne c i, subMonomGList_dropOne cs i]
        cases containsLeafG i c <;> cases containsLeafGList i cs <;> rfl
end

mutual
  theorem subMonomG_dropTwo : (t : GTree) → (i j : Nat) →
      subMonomG (dropTwo i j) t = ifb (containsLeafG i t || containsLeafG j t) 0 1
    | .leaf m, i, j => by
        dsimp [subMonomG, dropTwo, containsLeafG]
        cases Nat.beq i m <;> cases Nat.beq j m <;> rfl
    | .node _ cs, i, j => by
        dsimp [subMonomG, containsLeafG]
        exact subMonomGList_dropTwo cs i j

  theorem subMonomGList_dropTwo : (cs : List GTree) → (i j : Nat) →
      subMonomGList (dropTwo i j) cs =
        ifb (containsLeafGList i cs || containsLeafGList j cs) 0 1
    | [],      _, _ => rfl
    | c :: cs, i, j => by
        dsimp [subMonomGList, containsLeafGList]
        rw [subMonomG_dropTwo c i j, subMonomGList_dropTwo cs i j]
        cases containsLeafG i c <;> cases containsLeafG j c <;>
          cases containsLeafGList i cs <;> cases containsLeafGList j cs <;> rfl
end

theorem mixedDiff_subMonomG (t : GTree) (i j : Nat) :
    mixedDiff (fun x => subMonomG x t) i j =
      ifb (containsLeafG i t && containsLeafG j t) 1 0 := by
  dsimp [mixedDiff]
  rw [subMonomG_allOnes, subMonomG_dropOne t i, subMonomG_dropOne t j, subMonomG_dropTwo]
  cases containsLeafG i t <;> cases containsLeafG j t <;> rfl

mutual
  theorem mixedDiff_evalWithG_eq_lcaSumG (fWeight : Int → Int) (i j : Nat) :
      (t : GTree) → mixedDiff (fun x => evalWithG fWeight x t) i j = lcaSumG fWeight i j t
    | .leaf _    => rfl
    | .node w cs => by
        have heq : (fun x => evalWithG fWeight x (.node w cs)) =
            (fun x => fWeight w * subMonomG x (.node w cs) + evalWithGList fWeight x cs) := rfl
        dsimp [lcaSumG]
        rw [heq, mixedDiff_add, mixedDiff_scale, mixedDiff_subMonomG,
            mixedDiff_evalWithGList_eq_lcaSumGList fWeight i j cs]
        cases containsLeafG i (.node w cs) && containsLeafG j (.node w cs) <;>
          simp only [ifb, Int.mul_zero, Int.mul_one]

  theorem mixedDiff_evalWithGList_eq_lcaSumGList (fWeight : Int → Int) (i j : Nat) :
      (cs : List GTree) →
        mixedDiff (fun x => evalWithGList fWeight x cs) i j = lcaSumGList fWeight i j cs
    | []      => rfl
    | c :: cs => by
        have heq : (fun x => evalWithGList fWeight x (c :: cs)) =
            (fun x => evalWithG fWeight x c + evalWithGList fWeight x cs) := rfl
        dsimp [lcaSumGList]
        rw [heq, mixedDiff_add,
            mixedDiff_evalWithG_eq_lcaSumG fWeight i j c,
            mixedDiff_evalWithGList_eq_lcaSumGList fWeight i j cs]
end

/-! ### 6. Passive Indistinguishability, Ternary Decision-Tree Bound & Noise Margin -/

theorem passive_root_indistinguishable_outside_allOnes
    (fWeight : Int → Int) (w1 w2 : Int) (l r : BTree)
    (x : Nat → Bool) (k : Nat) (hk_in : containsLeaf k (.node w1 l r) = true) (hk0 : x k = false) :
    evalWith fWeight (.node w1 l r) x = evalWith fWeight (.node w2 l r) x := by
  have hsub_zero : ∀ (t : BTree), containsLeaf k t = true → subMonom t x = 0 := by
    intro t ht
    induction t with
    | leaf j =>
        dsimp [containsLeaf] at ht
        have heq : k = j := Nat.eq_of_beq_eq_true ht
        subst heq
        dsimp [subMonom]
        rw [hk0]
        rfl
    | node _ tl tr ihl ihr =>
        dsimp [containsLeaf] at ht
        dsimp [subMonom]
        cases hkl : containsLeaf k tl
        · have hkr : containsLeaf k tr = true := by
            revert ht; rw [hkl]; cases containsLeaf k tr <;> intro h <;> first | rfl | cases h
          rw [ihr hkr, Int.mul_zero]
        · rw [ihl hkl, Int.zero_mul]
  have h1 : subMonom (.node w1 l r) x = 0 := hsub_zero (.node w1 l r) hk_in
  have h2 : subMonom (.node w2 l r) x = 0 := hsub_zero (.node w2 l r) hk_in
  dsimp [evalWith]
  rw [h1, h2, Int.mul_zero, Int.mul_zero]

inductive TernaryTree (QType Param : Type) where
  | leaf  : Param → TernaryTree QType Param
  | query : QType → TernaryTree QType Param → TernaryTree QType Param → TernaryTree QType Param → TernaryTree QType Param

inductive TerAns where | lt | eq | gt

def terDepth {QType Param : Type} : TernaryTree QType Param → Nat
  | .leaf _           => 0
  | .query _ t0 t1 t2 => 1 + Nat.max (terDepth t0) (Nat.max (terDepth t1) (terDepth t2))

def evalTerTree {QType Param : Type} (oracle : Param → QType → TerAns) :
    TernaryTree QType Param → Param → Param
  | .leaf g,           _ => g
  | .query q t0 t1 t2, p =>
      match oracle p q with
      | .lt => evalTerTree oracle t0 p
      | .eq => evalTerTree oracle t1 p
      | .gt => evalTerTree oracle t2 p

def terHitCount {QType Param : Type} [DecidableEq Param]
    (oracle : Param → QType → TerAns) (tree : TernaryTree QType Param) : List Param → Int
  | []      => 0
  | p :: ps => (if evalTerTree oracle tree p = p then 1 else 0) + terHitCount oracle tree ps

private theorem pow3_pos_int : (n : Nat) → 0 < (3 : Int) ^ n
  | 0     => by decide
  | n + 1 => by have ih := pow3_pos_int n; simp only [Int.pow_succ]; omega

private theorem pow3_mono_int : {a b : Nat} → a ≤ b → (3 : Int) ^ a ≤ (3 : Int) ^ b := by
  intro a b hab
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; decide
  | succ n ih =>
      by_cases hle : a ≤ n
      · have h1 := ih hle; have hp := pow3_pos_int n; simp only [Int.pow_succ]; omega
      · have heq : a = n + 1 := by omega
        subst heq; exact Int.le_refl _

theorem terHitCount_add_le {QType Param : Type} [DecidableEq Param]
    (oracle : Param → QType → TerAns) (q : QType) (t0 t1 t2 : TernaryTree QType Param) :
    (ps : List Param) →
      terHitCount oracle (.query q t0 t1 t2) ps ≤
      terHitCount oracle t0 ps + terHitCount oracle t1 ps + terHitCount oracle t2 ps
  | []      => by dsimp [terHitCount]; omega
  | p :: ps => by
      have ih := terHitCount_add_le oracle q t0 t1 t2 ps
      dsimp [terHitCount]
      have hstep : evalTerTree oracle (.query q t0 t1 t2) p =
          match oracle p q with
          | .lt => evalTerTree oracle t0 p
          | .eq => evalTerTree oracle t1 p
          | .gt => evalTerTree oracle t2 p := rfl
      rw [hstep]
      cases hq : oracle p q <;>
        by_cases h0 : evalTerTree oracle t0 p = p <;>
        by_cases h1 : evalTerTree oracle t1 p = p <;>
        by_cases h2 : evalTerTree oracle t2 p = p <;>
        simp only [h0, h1, h2, ite_true, ite_false] <;> omega

theorem terHitCount_leaf_le_one {QType Param : Type} [DecidableEq Param]
    (oracle : Param → QType → TerAns) (g : Param) :
    (ps : List Param) → g ∉ ps → terHitCount oracle (.leaf g) ps = 0
  | [],      _   => rfl
  | p :: ps, hni => by
      have hne : g ≠ p := fun h => hni (by rw [h]; exact List.Mem.head ps)
      have htail : g ∉ ps := fun hm => hni (List.Mem.tail p hm)
      have hneq : evalTerTree oracle (.leaf g) p ≠ p := hne
      dsimp [terHitCount]
      simp only [hneq, ite_false, Int.zero_add]
      exact terHitCount_leaf_le_one oracle g ps htail

theorem terHitCount_leaf_nodup {QType Param : Type} [DecidableEq Param]
    (oracle : Param → QType → TerAns) (g : Param) :
    (ps : List Param) → List.Nodup ps → terHitCount oracle (.leaf g) ps ≤ 1
  | [],      _     => by dsimp [terHitCount]; omega
  | p :: ps, hnd   => by
      cases hnd with
      | cons hni hnd' =>
          dsimp [terHitCount]
          by_cases hpg : p = g
          · subst hpg
            have hni' : p ∉ ps := fun hm => hni p hm rfl
            have hsame : evalTerTree oracle (.leaf p) p = p := rfl
            rw [terHitCount_leaf_le_one oracle p ps hni']
            simp only [hsame, ite_true]
            omega
          · have ih := terHitCount_leaf_nodup oracle g ps hnd'
            have hneq : evalTerTree oracle (.leaf g) p ≠ p := fun h => hpg h.symm
            simp only [hneq, ite_false, Int.zero_add]
            exact ih

theorem ternary_tree_hit_count_le_pow3 {QType Param : Type} [DecidableEq Param]
    (oracle : Param → QType → TerAns) (ps : List Param) (hnd : List.Nodup ps) :
    (tree : TernaryTree QType Param) →
      terHitCount oracle tree ps ≤ (3 : Int) ^ (terDepth tree)
  | .leaf g => by
      dsimp [terDepth]
      exact terHitCount_leaf_nodup oracle g ps hnd
  | .query q t0 t1 t2 => by
      have ih0 := ternary_tree_hit_count_le_pow3 oracle ps hnd t0
      have ih1 := ternary_tree_hit_count_le_pow3 oracle ps hnd t1
      have ih2 := ternary_tree_hit_count_le_pow3 oracle ps hnd t2
      have hadd := terHitCount_add_le oracle q t0 t1 t2 ps
      have hm0 : (3 : Int) ^ (terDepth t0) ≤ (3 : Int) ^ (Nat.max (terDepth t0) (Nat.max (terDepth t1) (terDepth t2))) :=
        pow3_mono_int (Nat.le_max_left _ _)
      have hm1 : (3 : Int) ^ (terDepth t1) ≤ (3 : Int) ^ (Nat.max (terDepth t0) (Nat.max (terDepth t1) (terDepth t2))) :=
        pow3_mono_int (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      have hm2 : (3 : Int) ^ (terDepth t2) ≤ (3 : Int) ^ (Nat.max (terDepth t0) (Nat.max (terDepth t1) (terDepth t2))) :=
        pow3_mono_int (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      simp only [terDepth, Nat.add_comm 1, Int.pow_succ]
      omega

theorem noise_comparison_margins_int (eta h1 h2 hh1 hh2 : Int)
    (_hheta : 0 ≤ eta)
    (herr1 : iabs (hh1 - h1) ≤ 4 * eta)
    (herr2 : iabs (hh2 - h2) ≤ 4 * eta) :
    iabs ((hh1 - hh2) - (h1 - h2)) ≤ 8 * eta ∧
    (h1 = h2 → iabs (hh1 - hh2) ≤ 8 * eta) ∧
    (16 * eta < h1 - h2 → 8 * eta < hh1 - hh2) ∧
    (16 * eta < h2 - h1 → hh1 - hh2 < -(8 * eta)) := by
  have hb1 : - (4 * eta) ≤ hh1 - h1 ∧ hh1 - h1 ≤ 4 * eta := by
    unfold iabs at herr1
    by_cases h : hh1 - h1 < 0 <;> simp only [h, ite_true, ite_false] at herr1 <;> constructor <;> omega
  have hb2 : - (4 * eta) ≤ hh2 - h2 ∧ hh2 - h2 ≤ 4 * eta := by
    unfold iabs at herr2
    by_cases h : hh2 - h2 < 0 <;> simp only [h, ite_true, ite_false] at herr2 <;> constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold iabs
    by_cases h : (hh1 - hh2) - (h1 - h2) < 0 <;> simp only [h, ite_true, ite_false] <;> omega
  · intro heq
    subst heq
    unfold iabs
    by_cases h : hh1 - hh2 < 0 <;> simp only [h, ite_true, ite_false] <;> omega
  · intro hgt; omega
  · intro hlt; omega

theorem noise_canonical_anchor_margins_int
    (eta fx _fjL fxjL fjR fjLjR hx hxjL hjR hjLjR : Int)
    (_hheta : 0 ≤ eta)
    (e1 : iabs (hx - fx) ≤ eta) (e2 : iabs (hxjL - fxjL) ≤ eta)
    (e3 : iabs (hjR - fjR) ≤ eta) (e4 : iabs (hjLjR - fjLjR) ≤ eta) :
    let h_exact := (-fx + fxjL) - (-fjR + fjLjR)
    let h_noisy := (-hx + hxjL) - (-hjR + hjLjR)
    iabs (h_noisy - h_exact) ≤ 4 * eta ∧
    (h_exact = 0 → iabs h_noisy ≤ 4 * eta) ∧
    (8 * eta < h_exact → 4 * eta < h_noisy) ∧
    (h_exact < -(8 * eta) → h_noisy < -(4 * eta)) := by
  have b1 : -eta ≤ hx - fx ∧ hx - fx ≤ eta := by
    unfold iabs at e1; by_cases h : hx - fx < 0 <;> simp only [h, ite_true, ite_false] at e1 <;> constructor <;> omega
  have b2 : -eta ≤ hxjL - fxjL ∧ hxjL - fxjL ≤ eta := by
    unfold iabs at e2; by_cases h : hxjL - fxjL < 0 <;> simp only [h, ite_true, ite_false] at e2 <;> constructor <;> omega
  have b3 : -eta ≤ hjR - fjR ∧ hjR - fjR ≤ eta := by
    unfold iabs at e3; by_cases h : hjR - fjR < 0 <;> simp only [h, ite_true, ite_false] at e3 <;> constructor <;> omega
  have b4 : -eta ≤ hjLjR - fjLjR ∧ hjLjR - fjLjR ≤ eta := by
    unfold iabs at e4; by_cases h : hjLjR - fjLjR < 0 <;> simp only [h, ite_true, ite_false] at e4 <;> constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold iabs
    by_cases h : (-hx + hxjL) - (-hjR + hjLjR) - ((-fx + fxjL) - (-fjR + fjLjR)) < 0 <;>
      simp only [h, ite_true, ite_false] <;> omega
  · intro heq
    unfold iabs
    by_cases h : (-hx + hxjL) - (-hjR + hjLjR) < 0 <;>
      simp only [h, ite_true, ite_false] <;> omega
  · intro hgt; omega
  · intro hlt; omega

end TreeWeyl
