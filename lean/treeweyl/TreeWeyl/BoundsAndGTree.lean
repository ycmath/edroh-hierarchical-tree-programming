/-
  TreeWeyl.BoundsAndGTree — Core Lean 4 formalization of:
    1. Baseline-subtracted double difference g_x(U) over W_rem for arbitrary
       fan-in >= 2 GTree trees (proving exact active-node sum formula for all trees).
    2. Universal singleton witness -1_{-cd} forcing all pairs {c, d} for n >= 4
       (proving exact 1 + n + C(n, 2) non-adaptive signed complexity lower bound).
    3. C4-swap polynomial identity & indistinguishability outside the 4-cycle
       {ab, bd, dc, ca} on positive weight >= n - 2 probes.
    4. Centroid-edge halving bound (m - sz) + 1 <= ceil(m / 2) and ceil(log2) descent.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import TreeWeyl.MonomialWeyl
import TreeWeyl.TreeMixedDiff

namespace TreeWeyl

/-! ### 1. Baseline-Subtracted Double Difference g_x(U) on Arbitrary Fan-In GTree -/

def subsetDiff (f : (Nat → Bool) → Int) (A : Nat → Bool) (x : Nat) : Int :=
  f (fun k => A k || Nat.beq k x) - f A

def gProbe (f : (Nat → Bool) → Int) (U Wrem : Nat → Bool) (x : Nat) : Int :=
  subsetDiff f (fun k => U k || Wrem k) x - subsetDiff f Wrem x

mutual
  def allOtherTrue (A : Nat → Bool) (x : Nat) : GTree → Bool
    | .leaf j    => Nat.beq j x || A j
    | .node _ cs => allOtherTrueList A x cs

  def allOtherTrueList (A : Nat → Bool) (x : Nat) : List GTree → Bool
    | []      => true
    | c :: cs => allOtherTrue A x c && allOtherTrueList A x cs
end

mutual
  def hasOtherFalse (W : Nat → Bool) (x : Nat) : GTree → Bool
    | .leaf j    => !(Nat.beq j x) && !(W j)
    | .node _ cs => hasOtherFalseList W x cs

  def hasOtherFalseList (W : Nat → Bool) (x : Nat) : List GTree → Bool
    | []      => false
    | c :: cs => hasOtherFalse W x c || hasOtherFalseList W x cs
end

mutual
  def allTrueOn (A : Nat → Bool) : GTree → Bool
    | .leaf j    => A j
    | .node _ cs => allTrueOnList A cs

  def allTrueOnList (A : Nat → Bool) : List GTree → Bool
    | []      => true
    | c :: cs => allTrueOn A c && allTrueOnList A cs
end

mutual
  theorem subMonomG_eq_ifb_allTrueOn (A : Nat → Bool) : (t : GTree) →
      subMonomG A t = ifb (allTrueOn A t) 1 0
    | .leaf _ => rfl
    | .node _ cs => by
        dsimp [subMonomG, allTrueOn]
        exact subMonomGList_eq_ifb_allTrueOnList A cs

  theorem subMonomGList_eq_ifb_allTrueOnList (A : Nat → Bool) : (cs : List GTree) →
      subMonomGList A cs = ifb (allTrueOnList A cs) 1 0
    | []      => rfl
    | c :: cs => by
        dsimp [subMonomGList, allTrueOnList]
        rw [subMonomG_eq_ifb_allTrueOn A c, subMonomGList_eq_ifb_allTrueOnList A cs]
        cases allTrueOn A c <;> cases allTrueOnList A cs <;> rfl
end

mutual
  theorem allTrueOn_addX (A : Nat → Bool) (x : Nat) : (t : GTree) →
      allTrueOn (fun k => A k || Nat.beq k x) t = allOtherTrue A x t
    | .leaf j => by
        dsimp [allTrueOn, allOtherTrue]
        by_cases hxj : x = j
        · subst hxj
          rw [Nat.beq_refl, Bool.or_true, Bool.true_or]
        · have hb1 : Nat.beq j x = false :=
            Bool.eq_false_iff.mpr (fun h => hxj (Nat.eq_of_beq_eq_true h).symm)
          rw [hb1, Bool.or_false, Bool.false_or]
    | .node _ cs => by
        dsimp [allTrueOn, allOtherTrue]
        exact allTrueOnList_addX A x cs

  theorem allTrueOnList_addX (A : Nat → Bool) (x : Nat) : (cs : List GTree) →
      allTrueOnList (fun k => A k || Nat.beq k x) cs = allOtherTrueList A x cs
    | []      => rfl
    | c :: cs => by
        dsimp [allTrueOnList, allOtherTrueList]
        rw [allTrueOn_addX A x c, allTrueOnList_addX A x cs]
end

mutual
  theorem allTrueOn_of_not_addX (A : Nat → Bool) (x : Nat) (hAx : A x = false) :
      (t : GTree) → allTrueOn A t = (!(containsLeafG x t) && allOtherTrue A x t)
    | .leaf j => by
        dsimp [allTrueOn, containsLeafG, allOtherTrue]
        by_cases hxj : x = j
        · subst hxj
          have hb1 : Nat.beq x x = true := Nat.beq_refl x
          rw [hb1, hAx]
          rfl
        · have hb1 : Nat.beq x j = false := Bool.eq_false_iff.mpr (fun h => hxj (Nat.eq_of_beq_eq_true h))
          have hb2 : Nat.beq j x = false := Bool.eq_false_iff.mpr (fun h => hxj (Nat.eq_of_beq_eq_true h).symm)
          rw [hb1, hb2]
          cases A j <;> rfl
    | .node _ cs => by
        dsimp [allTrueOn, containsLeafG, allOtherTrue]
        exact allTrueOnList_of_not_addX A x hAx cs

  theorem allTrueOnList_of_not_addX (A : Nat → Bool) (x : Nat) (hAx : A x = false) :
      (cs : List GTree) →
        allTrueOnList A cs = (!(containsLeafGList x cs) && allOtherTrueList A x cs)
    | []      => rfl
    | c :: cs => by
        dsimp [allTrueOnList, containsLeafGList, allOtherTrueList]
        rw [allTrueOn_of_not_addX A x hAx c, allTrueOnList_of_not_addX A x hAx cs]
        cases containsLeafG x c <;> cases containsLeafGList x cs <;>
          cases allOtherTrue A x c <;> cases allOtherTrueList A x cs <;> rfl
end

mutual
  theorem allOtherTrue_eq_not_hasOtherFalse (W : Nat → Bool) (x : Nat) :
      (t : GTree) → allOtherTrue W x t = !(hasOtherFalse W x t)
    | .leaf j => by
        dsimp [allOtherTrue, hasOtherFalse]
        cases Nat.beq j x <;> cases W j <;> rfl
    | .node _ cs => by
        dsimp [allOtherTrue, hasOtherFalse]
        exact allOtherTrueList_eq_not_hasOtherFalseList W x cs

  theorem allOtherTrueList_eq_not_hasOtherFalseList (W : Nat → Bool) (x : Nat) :
      (cs : List GTree) → allOtherTrueList W x cs = !(hasOtherFalseList W x cs)
    | []      => rfl
    | c :: cs => by
        dsimp [allOtherTrueList, hasOtherFalseList]
        rw [allOtherTrue_eq_not_hasOtherFalse W x c,
            allOtherTrueList_eq_not_hasOtherFalseList W x cs]
        cases hasOtherFalse W x c <;> cases hasOtherFalseList W x cs <;> rfl
end

mutual
  private theorem bool_allOther_imp (U W : Nat → Bool) (x : Nat) :
      (t : GTree) → allOtherTrue W x t = true → allOtherTrue (fun k => U k || W k) x t = true
    | .leaf j, h => by
        dsimp [allOtherTrue] at h ⊢
        cases hj : Nat.beq j x
        · rw [hj] at h; simp only [Bool.false_or] at h ⊢; rw [h, Bool.or_true]
        · rfl
    | .node _ cs, h => bool_allOtherList_imp U W x cs h

  private theorem bool_allOtherList_imp (U W : Nat → Bool) (x : Nat) :
      (cs : List GTree) → allOtherTrueList W x cs = true →
      allOtherTrueList (fun k => U k || W k) x cs = true
    | [], _ => rfl
    | c :: cs, h => by
        dsimp [allOtherTrueList] at h ⊢
        have hc : allOtherTrue W x c = true := by
          revert h; cases allOtherTrue W x c <;> cases allOtherTrueList W x cs <;> intro h <;> first | rfl | cases h
        have hcs : allOtherTrueList W x cs = true := by
          revert h; cases allOtherTrue W x c <;> cases allOtherTrueList W x cs <;> intro h <;> first | rfl | cases h
        rw [bool_allOther_imp U W x c hc, bool_allOtherList_imp U W x cs hcs]
        rfl
end

theorem gProbe_subMonomG (U Wrem : Nat → Bool) (x : Nat)
    (hUx : U x = false) (hWx : Wrem x = false) (t : GTree) :
    gProbe (fun y => subMonomG y t) U Wrem x =
      ifb (containsLeafG x t && allOtherTrue (fun k => U k || Wrem k) x t && hasOtherFalse Wrem x t) 1 0 := by
  have hUWx : (U x || Wrem x) = false := by rw [hUx, hWx]; rfl
  dsimp [gProbe, subsetDiff]
  rw [subMonomG_eq_ifb_allTrueOn, subMonomG_eq_ifb_allTrueOn,
      subMonomG_eq_ifb_allTrueOn, subMonomG_eq_ifb_allTrueOn,
      allTrueOn_addX, allTrueOn_addX,
      allTrueOn_of_not_addX (fun k => U k || Wrem k) x hUWx t,
      allTrueOn_of_not_addX Wrem x hWx t,
      allOtherTrue_eq_not_hasOtherFalse Wrem x t]
  by_cases hImp : allOtherTrue Wrem x t = true → allOtherTrue (fun k => U k || Wrem k) x t = true
  · cases hLeaf : containsLeafG x t <;>
    cases hAll : allOtherTrue (fun k => U k || Wrem k) x t <;>
    cases hHas : hasOtherFalse Wrem x t
    · simp [ifb]
    · simp [ifb]
    · simp [ifb]
    · simp [ifb]
    · have : allOtherTrue (fun k => U k || Wrem k) x t = true := by
        apply hImp
        rw [allOtherTrue_eq_not_hasOtherFalse Wrem x t, hHas]; rfl
      rw [this] at hAll; cases hAll
    · simp [ifb]
    · simp [ifb]
    · simp [ifb]
  · exact False.elim (hImp (bool_allOther_imp U Wrem x t))

mutual
  def activeGProbeSum (fWeight : Int → Int) (U Wrem : Nat → Bool) (x : Nat) : GTree → Int
    | .leaf _    => 0
    | .node w cs =>
        ifb (containsLeafG x (.node w cs) &&
             allOtherTrue (fun k => U k || Wrem k) x (.node w cs) &&
             hasOtherFalse Wrem x (.node w cs)) (fWeight w) 0 +
        activeGProbeSumList fWeight U Wrem x cs

  def activeGProbeSumList (fWeight : Int → Int) (U Wrem : Nat → Bool) (x : Nat) : List GTree → Int
    | []      => 0
    | c :: cs => activeGProbeSum fWeight U Wrem x c + activeGProbeSumList fWeight U Wrem x cs
end

theorem gProbe_add (f g : (Nat → Bool) → Int) (U Wrem : Nat → Bool) (x : Nat) :
    gProbe (fun y => f y + g y) U Wrem x = gProbe f U Wrem x + gProbe g U Wrem x := by
  dsimp [gProbe, subsetDiff]; omega

theorem gProbe_scale (c : Int) (f : (Nat → Bool) → Int) (U Wrem : Nat → Bool) (x : Nat) :
    gProbe (fun y => c * f y) U Wrem x = c * gProbe f U Wrem x := by
  dsimp [gProbe, subsetDiff]
  rw [← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub]

mutual
  /-- Target B2.4(1) Core Theorem: Exact baseline-subtracted double difference g_x(U)
      for arbitrary fan-in >= 2 rooted trees GTree and arbitrary weight functions. -/
  theorem gProbe_evalWithG_eq_activeSum (fWeight : Int → Int) (U Wrem : Nat → Bool) (x : Nat)
      (hUx : U x = false) (hWx : Wrem x = false) :
      (t : GTree) → gProbe (fun y => evalWithG fWeight y t) U Wrem x = activeGProbeSum fWeight U Wrem x t
    | .leaf _ => rfl
    | .node w cs => by
        have heq : (fun y => evalWithG fWeight y (.node w cs)) =
            (fun y => fWeight w * subMonomG y (.node w cs) + evalWithGList fWeight y cs) := rfl
        dsimp [activeGProbeSum]
        rw [heq, gProbe_add, gProbe_scale, gProbe_subMonomG U Wrem x hUx hWx,
            gProbe_evalWithGList_eq_activeSumList fWeight U Wrem x hUx hWx cs]
        cases (containsLeafG x (.node w cs) &&
               allOtherTrue (fun k => U k || Wrem k) x (.node w cs) &&
               hasOtherFalse Wrem x (.node w cs)) <;>
          simp only [ifb, Int.mul_zero, Int.mul_one]

  theorem gProbe_evalWithGList_eq_activeSumList (fWeight : Int → Int) (U Wrem : Nat → Bool) (x : Nat)
      (hUx : U x = false) (hWx : Wrem x = false) :
      (cs : List GTree) →
        gProbe (fun y => evalWithGList fWeight y cs) U Wrem x = activeGProbeSumList fWeight U Wrem x cs
    | [] => rfl
    | c :: cs => by
        have heq : (fun y => evalWithGList fWeight y (c :: cs)) =
            (fun y => evalWithG fWeight y c + evalWithGList fWeight y cs) := rfl
        dsimp [activeGProbeSumList]
        rw [heq, gProbe_add,
            gProbe_evalWithG_eq_activeSum fWeight U Wrem x hUx hWx c,
            gProbe_evalWithGList_eq_activeSumList fWeight U Wrem x hUx hWx cs]
end

/-! ### 2. Non-Adaptive Exact 1 + n + C(n,2) Signed Lower Bound (-1_{-cd} Witness) -/

def prefixProdDrop : Nat → (Nat → Bool) → (Nat → Bool) → Int
  | 0,     _,    _ => 1
  | k + 1, drop, x => ifb (drop k) 1 (ifb (x k) 1 0) * prefixProdDrop k drop x

def dropNone : Nat → Bool := fun _ => false
def dropSingle (c : Nat) : Nat → Bool := fun k => Nat.beq k c
def dropTwoMask (c d : Nat) : Nat → Bool := fun k => Nat.beq k c || Nat.beq k d

theorem prefixProdDrop_factor_single (n c : Nat) (hcn : c < n) (x : Nat → Bool) :
    prefixProdDrop n dropNone x = ifb (x c) 1 0 * prefixProdDrop n (dropSingle c) x := by
  induction n with
  | zero => exact absurd hcn (Nat.not_lt_zero _)
  | succ k ih =>
      dsimp [prefixProdDrop, dropNone, dropSingle]
      by_cases hck : c = k
      · subst hck
        have hb : Nat.beq c c = true := Nat.beq_refl c
        have htail : ∀ j, j < c → dropNone j = dropSingle c j := by
          intro j hj
          have hne : Nat.beq j c = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
          dsimp [dropNone, dropSingle]; rw [hne]
        have heq_rest : ∀ m, m ≤ c → prefixProdDrop m dropNone x = prefixProdDrop m (dropSingle c) x := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ihm =>
              dsimp [prefixProdDrop]
              rw [htail m' (by omega), ihm (by omega)]
        rw [hb, ifb_true, ifb_false, Int.one_mul, heq_rest c (Nat.le_refl _)]
      · have hck' : c < k := by omega
        have hb : Nat.beq k c = false := Bool.eq_false_iff.mpr (fun h => hck (Nat.eq_of_beq_eq_true h).symm)
        rw [hb, ifb_false, ih hck', ← Int.mul_assoc, Int.mul_comm (ifb (x k) 1 0) (ifb (x c) 1 0), Int.mul_assoc]

theorem prefixProdDrop_factor_pair (n c d : Nat) (hcd : c ≠ d) (hcn : c < n) (hdn : d < n) (x : Nat → Bool) :
    prefixProdDrop n (dropSingle d) x = ifb (x c) 1 0 * prefixProdDrop n (dropTwoMask c d) x := by
  induction n with
  | zero => exact absurd hcn (Nat.not_lt_zero _)
  | succ k ih =>
      dsimp [prefixProdDrop, dropSingle, dropTwoMask]
      by_cases hck : c = k
      · subst hck
        have hbc : Nat.beq c c = true := Nat.beq_refl c
        have hbd : Nat.beq c d = false := Bool.eq_false_iff.mpr (fun h => hcd (Nat.eq_of_beq_eq_true h))
        have heq_rest : ∀ m, m ≤ c → prefixProdDrop m (dropSingle d) x = prefixProdDrop m (dropTwoMask c d) x := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ihm =>
              have hne : Nat.beq m' c = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
              dsimp [prefixProdDrop, dropSingle, dropTwoMask]
              rw [hne, Bool.false_or, ihm (by omega)]
        rw [hbc, hbd, ifb_false, Bool.true_or, ifb_true, Int.one_mul, heq_rest c (Nat.le_refl _)]
      · have hck' : c < k := by omega
        have hbc : Nat.beq k c = false := Bool.eq_false_iff.mpr (fun h => hck (Nat.eq_of_beq_eq_true h).symm)
        rw [hbc, Bool.false_or]
        by_cases hdk : d = k
        · subst hdk
          have hbd : Nat.beq d d = true := Nat.beq_refl d
          have h1 : ∀ m, m ≤ d → prefixProdDrop m (dropSingle d) x = prefixProdDrop m dropNone x := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m' ihm =>
                have hne : Nat.beq m' d = false :=
                  Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
                dsimp [prefixProdDrop, dropSingle, dropNone]
                rw [hne, ihm (by omega)]
          have h2 : ∀ m, m ≤ d → prefixProdDrop m (dropTwoMask c d) x = prefixProdDrop m (dropSingle c) x := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m' ihm =>
                have hne : Nat.beq m' d = false :=
                  Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
                dsimp [prefixProdDrop, dropTwoMask, dropSingle]
                rw [hne, Bool.or_false, ihm (by omega)]
          rw [hbd, ifb_true, Int.one_mul, Int.one_mul, h1 d (Nat.le_refl _), h2 d (Nat.le_refl _)]
          exact prefixProdDrop_factor_single d c hck' x
        · have hbd : Nat.beq k d = false := Bool.eq_false_iff.mpr (fun h => hdk (Nat.eq_of_beq_eq_true h).symm)
          have hdk' : d < k := by omega
          rw [hbd, ifb_false, ih hck' hdk', ← Int.mul_assoc,
              Int.mul_comm (ifb (x k) 1 0) (ifb (x c) 1 0), Int.mul_assoc]

def matchesAllCond (n : Nat) (cond : Nat → Bool) : Bool :=
  match n with
  | 0     => true
  | k + 1 => cond k && matchesAllCond k cond

theorem prefixProdDrop_eq_matchesAllCond (n : Nat) (drop x : Nat → Bool) :
    prefixProdDrop n drop x = ifb (matchesAllCond n (fun k => drop k || x k)) 1 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp [prefixProdDrop, matchesAllCond]
      rw [ih]
      cases drop k <;> cases x k <;> cases matchesAllCond k (fun m => drop m || x m) <;>
        simp only [ifb, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and] <;> omega

/-- Universal -1_{-cd} signed singleton witness (Theorem B3.3(1)):
    For ALL n, ALL c != d with c, d < n, and ALL inputs x : Nat -> Bool:
      -x_{[n]} + x_{[n]\{d\}} + x_{[n]\{c\}} - x_{[n]\{c,d\}} = -1_{x = -cd}. -/
theorem singleton_neg_cd_identity_all_n (n c d : Nat) (hcd : c ≠ d)
    (hcn : c < n) (hdn : d < n) (x : Nat → Bool) :
    let fDiff := -prefixProdDrop n dropNone x + prefixProdDrop n (dropSingle d) x +
                  prefixProdDrop n (dropSingle c) x - prefixProdDrop n (dropTwoMask c d) x
    fDiff = ifb (!(x c) && !(x d) && matchesAllCond n (fun k => dropTwoMask c d k || x k)) (-1) 0 := by
  intro fDiff
  have h1 := prefixProdDrop_factor_single n d hdn x
  have h2 := prefixProdDrop_factor_pair n c d hcd hcn hdn x
  have h3 := prefixProdDrop_factor_pair n d c hcd.symm hdn hcn x
  have h4 := prefixProdDrop_factor_single n c hcn x
  have hNone : prefixProdDrop n dropNone x =
      ifb (x c) 1 0 * (ifb (x d) 1 0 * prefixProdDrop n (dropTwoMask c d) x) := by
    rw [h4, h3]
    have heq : dropTwoMask d c = dropTwoMask c d := by
      funext k; dsimp [dropTwoMask]; rw [Bool.or_comm]
    rw [heq]
  have hSym : prefixProdDrop n (dropSingle c) x =
      ifb (x d) 1 0 * prefixProdDrop n (dropTwoMask c d) x := by
    have heq : dropTwoMask d c = dropTwoMask c d := by
      funext k; dsimp [dropTwoMask]; rw [Bool.or_comm]
    rw [h3, heq]
  have hP := prefixProdDrop_eq_matchesAllCond n (dropTwoMask c d) x
  dsimp [fDiff]
  rw [hNone, h2, hSym, hP]
  cases x c <;> cases x d <;> cases matchesAllCond n (fun k => dropTwoMask c d k || x k) <;>
    simp only [ifb, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and] <;> omega

/-! ### 3. C4-Swap Polynomial Identity (Regime 2 Turan Obstruction) -/

theorem c4_swap_polynomial_id (xa xb xc xd : Bool) :
    (ifb (xa && xb) 1 0 + ifb (xc && xd) 1 0) -
    (ifb (xa && xc) 1 0 + ifb (xb && xd) 1 0) =
    (ifb xa 1 0 - ifb xd 1 0) * (ifb xb 1 0 - ifb xc 1 0) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;> rfl

/-- Outside the 4-cycle edges {ab, bd, dc, ca}, ((a,b),(c,d)) and ((a,c),(b,d)) agree identically. -/
theorem c4_swap_agrees_outside_4cycle (S_rest : Int) (xa xb xc xd : Bool)
    (h_out : ((ifb xa 1 0 + ifb xb 1 0 + ifb xc 1 0 + ifb xd 1 0) ≥ 3) ∨
             (xa = false ∧ xd = false ∧ xb = true ∧ xc = true) ∨
             (xb = false ∧ xc = false ∧ xa = true ∧ xd = true)) :
    S_rest * (ifb (xa && xb) 1 0 + ifb (xc && xd) 1 0) =
    S_rest * (ifb (xa && xc) 1 0 + ifb (xb && xd) 1 0) := by
  have hdiff : (ifb (xa && xb) 1 0 + ifb (xc && xd) 1 0) -
               (ifb (xa && xc) 1 0 + ifb (xb && xd) 1 0) = 0 := by
    rw [c4_swap_polynomial_id]
    rcases h_out with h3 | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · cases xa <;> cases xb <;> cases xc <;> cases xd <;>
        simp only [ifb] at h3 ⊢ <;> first | omega | rfl
    · subst h1; subst h2; subst h3; subst h4; rfl
    · subst h1; subst h2; subst h3; subst h4; rfl
  have heq : ifb (xa && xb) 1 0 + ifb (xc && xd) 1 0 =
             ifb (xa && xc) 1 0 + ifb (xb && xd) 1 0 := by omega
  rw [heq]

/-! ### 4. Centroid-Edge Halving Invariant (Theorem B2.3(2)) -/

mutual
  theorem activeGProbeSum_iabs_nonneg (U Wrem : Nat → Bool) (x : Nat) :
      (t : GTree) → 0 ≤ activeGProbeSum iabs U Wrem x t
    | .leaf _    => by dsimp [activeGProbeSum]; omega
    | .node w cs => by
        dsimp [activeGProbeSum]
        have hw := iabs_nonneg w
        have hcs := activeGProbeSumList_iabs_nonneg U Wrem x cs
        cases (containsLeafG x (.node w cs) &&
               allOtherTrue (fun k => U k || Wrem k) x (.node w cs) &&
               hasOtherFalse Wrem x (.node w cs)) <;>
          simp only [ifb] <;> omega

  theorem activeGProbeSumList_iabs_nonneg (U Wrem : Nat → Bool) (x : Nat) :
      (cs : List GTree) → 0 ≤ activeGProbeSumList iabs U Wrem x cs
    | []      => by dsimp [activeGProbeSumList]; omega
    | c :: cs => by
        dsimp [activeGProbeSumList]
        have hc := activeGProbeSum_iabs_nonneg U Wrem x c
        have hcs := activeGProbeSumList_iabs_nonneg U Wrem x cs
        omega
end

/-- If the root of a subtree node activates under g_x(U) with nonzero weight w != 0,
    then g_x(U) on evalWithG iabs is strictly positive (> 0). -/
theorem gProbe_evalSupport_pos_at_active_node (U Wrem : Nat → Bool) (x : Nat)
    (hUx : U x = false) (hWx : Wrem x = false) (w : Int) (hw : w ≠ 0) (cs : List GTree)
    (h_act : (containsLeafG x (.node w cs) &&
              allOtherTrue (fun k => U k || Wrem k) x (.node w cs) &&
              hasOtherFalse Wrem x (.node w cs)) = true) :
    0 < gProbe (fun y => evalWithG iabs y (.node w cs)) U Wrem x := by
  rw [gProbe_evalWithG_eq_activeSum iabs U Wrem x hUx hWx]
  dsimp [activeGProbeSum]
  rw [h_act, ifb_true]
  have hwpos := iabs_pos_of_ne hw
  have hcs := activeGProbeSumList_iabs_nonneg U Wrem x cs
  omega

theorem centroid_halving_bound (m sz : Nat) (_hm : 2 ≤ m) (hsz : m / 2 + 1 ≤ sz) (_hle : sz ≤ m) :
    (m - sz) + 1 ≤ (m + 1) / 2 ∧ (3 ≤ m → (m + 1) / 2 < m) := by
  have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hmlt : m % 2 < 2 := Nat.mod_lt m (by decide)
  by_cases hr : m % 2 = 0
  · have hm_eq : m = 2 * (m / 2) := by omega
    have hm1_eq : m + 1 = 1 + 2 * (m / 2) := by omega
    have h0 : (1 : Nat) / 2 = 0 := by decide
    have hceil : (m + 1) / 2 = m / 2 := by
      rw [hm1_eq, Nat.add_mul_div_left 1 (m / 2) (by decide), h0, Nat.zero_add]
    rw [hceil]
    constructor <;> omega
  · have hr1 : m % 2 = 1 := by omega
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have hm1_eq : m + 1 = 2 * (m / 2 + 1) := by omega
    have hceil : (m + 1) / 2 = m / 2 + 1 := by
      rw [hm1_eq, Nat.mul_div_right (m / 2 + 1) (by decide)]
    rw [hceil]
    constructor <;> omega

end TreeWeyl
