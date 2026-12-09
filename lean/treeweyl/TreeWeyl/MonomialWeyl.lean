/-
  TreeWeyl.MonomialWeyl — General reversible monomial Weyl-chart execution,
  arbitrary-depth word composition, reversible Toffoli involution gate, and
  exact EDROH dual-rail defect transport under general monomial operators.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/

namespace TreeWeyl

/-! ### 1. Length-q bit vectors BV q (F_2^q), dot product, and sums -/

@[reducible] def BV : Nat → Type
  | 0     => Unit
  | q + 1 => Bool × BV q

def instDecEqBVAux : (q : Nat) → DecidableEq (BV q)
  | 0     => inferInstanceAs (DecidableEq Unit)
  | q + 1 => @instDecidableEqProd Bool (BV q) _ (instDecEqBVAux q)

instance instDecEqBV {q : Nat} : DecidableEq (BV q) := instDecEqBVAux q

def bzero : (q : Nat) → BV q
  | 0     => ()
  | q + 1 => (false, bzero q)

def bxor : {q : Nat} → BV q → BV q → BV q
  | 0,     (),     ()     => ()
  | _ + 1, (a, u), (b, v) => (xor a b, bxor u v)

def bdot : {q : Nat} → BV q → BV q → Bool
  | 0,     (),     ()     => false
  | _ + 1, (a, u), (b, v) => xor (a && b) (bdot u v)

def bget : {q : Nat} → BV q → Fin q → Bool
  | 0,     _,      r          => Fin.elim0 r
  | _ + 1, (a, _), ⟨0, _⟩     => a
  | _ + 1, (_, u), ⟨i + 1, h⟩ => bget u ⟨i, Nat.lt_of_succ_lt_succ h⟩

def bsetFlip : {q : Nat} → BV q → Fin q → BV q
  | 0,     _,      r          => Fin.elim0 r
  | _ + 1, (a, u), ⟨0, _⟩     => (!a, u)
  | _ + 1, (a, u), ⟨i + 1, h⟩ => (a, bsetFlip u ⟨i, Nat.lt_of_succ_lt_succ h⟩)

def pm1 (b : Bool) : Int := if b then -1 else 1

def iabs (x : Int) : Int := if x < 0 then -x else x

theorem pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  by_cases h : x < 0 <;> simp only [h, ite_true, ite_false] <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs
  by_cases h1 : -x < 0 <;> by_cases h2 : x < 0 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hab : ¬ (a * b < 0) := by
      have hna : 0 < -a := by omega
      have hnb : 0 < -b := by omega
      have hmul : 0 < (-a) * (-b) := Int.mul_pos hna hnb
      have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
      omega
    simp only [ha, hb, hab, ite_true, ite_false]
    exact (Int.neg_mul_neg a b).symm
  · by_cases hbz : b = 0
    · subst hbz
      simp only [ha, hb, ite_true, ite_false, Int.mul_zero, Int.neg_zero]
    · have hbp : 0 < b := by omega
      have hna : 0 < -a := by omega
      have hmul : a * b < 0 := by
        have hpos : 0 < (-a) * b := Int.mul_pos hna hbp
        have heq : (-a) * b = -(a * b) := Int.neg_mul a b
        omega
      simp only [ha, hb, hmul, ite_true, ite_false]
      exact (Int.neg_mul a b).symm
  · by_cases haz : a = 0
    · subst haz
      simp only [ha, hb, ite_true, ite_false, Int.zero_mul, Int.neg_zero]
    · have hap : 0 < a := by omega
      have hnb : 0 < -b := by omega
      have hmul : a * b < 0 := by
        have hpos : 0 < a * (-b) := Int.mul_pos hap hnb
        have heq : a * (-b) = -(a * b) := Int.mul_neg a b
        omega
      simp only [ha, hb, hmul, ite_true, ite_false]
      exact (Int.mul_neg a b).symm
  · have hab : ¬ (a * b < 0) := by
      have hle : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
      omega
    simp only [ha, hb, hab, ite_false]

theorem bxor_comm : {q : Nat} → (u v : BV q) → bxor u v = bxor v u
  | 0,     (),     ()     => rfl
  | _ + 1, (a, u), (b, v) => by
      have h : xor a b = xor b a := by cases a <;> cases b <;> rfl
      show (xor a b, bxor u v) = (xor b a, bxor v u)
      rw [h, bxor_comm u v]

theorem bxor_assoc : {q : Nat} → (u v w : BV q) → bxor (bxor u v) w = bxor u (bxor v w)
  | 0,     (),     (),     ()     => rfl
  | _ + 1, (a, u), (b, v), (c, w) => by
      have h : xor (xor a b) c = xor a (xor b c) := by cases a <;> cases b <;> cases c <;> rfl
      show (xor (xor a b) c, bxor (bxor u v) w) = (xor a (xor b c), bxor u (bxor v w))
      rw [h, bxor_assoc u v w]

theorem bxor_zero_left : {q : Nat} → (u : BV q) → bxor (bzero q) u = u
  | 0,     ()     => rfl
  | _ + 1, (a, u) => by
      have h : xor false a = a := by cases a <;> rfl
      show (xor false a, bxor (bzero _) u) = (a, u)
      rw [h, bxor_zero_left u]

theorem bxor_zero_right {q : Nat} (u : BV q) : bxor u (bzero q) = u := by
  rw [bxor_comm, bxor_zero_left]

theorem bxor_self : {q : Nat} → (u : BV q) → bxor u u = bzero q
  | 0,     ()     => rfl
  | _ + 1, (a, u) => by
      have h : xor a a = false := by cases a <;> rfl
      show (xor a a, bxor u u) = (false, bzero _)
      rw [h, bxor_self u]

theorem bdot_symm : {q : Nat} → (u v : BV q) → bdot u v = bdot v u
  | 0,     (),     ()     => rfl
  | _ + 1, (a, u), (b, v) => by
      have h : (a && b) = (b && a) := by cases a <;> cases b <;> rfl
      show xor (a && b) (bdot u v) = xor (b && a) (bdot v u)
      rw [h, bdot_symm u v]

theorem bdot_zero_left : {q : Nat} → (u : BV q) → bdot (bzero q) u = false
  | 0,     ()     => rfl
  | _ + 1, (_, u) => by
      show xor (false && _) (bdot (bzero _) u) = false
      rw [bdot_zero_left u]; rfl

theorem bdot_zero_right {q : Nat} (u : BV q) : bdot u (bzero q) = false := by
  rw [bdot_symm, bdot_zero_left]

theorem bdot_xor_left : {q : Nat} → (u1 u2 v : BV q) →
    bdot (bxor u1 u2) v = xor (bdot u1 v) (bdot u2 v)
  | 0,     (),       (),       ()     => rfl
  | _ + 1, (a1, u1), (a2, u2), (b, v) => by
      show xor ((xor a1 a2) && b) (bdot (bxor u1 u2) v) =
           xor (xor (a1 && b) (bdot u1 v)) (xor (a2 && b) (bdot u2 v))
      rw [bdot_xor_left u1 u2 v]
      cases a1 <;> cases a2 <;> cases b <;> cases bdot u1 v <;> cases bdot u2 v <;> rfl

theorem bdot_xor_right {q : Nat} (u v1 v2 : BV q) :
    bdot u (bxor v1 v2) = xor (bdot u v1) (bdot u v2) := by
  rw [bdot_symm, bdot_xor_left, bdot_symm v1 u, bdot_symm v2 u]

def sumBV : (q : Nat) → (BV q → Int) → Int
  | 0,     f => f ()
  | q + 1, f => sumBV q (fun v => f (false, v)) + sumBV q (fun v => f (true, v))

theorem sumBV_congr : {q : Nat} → {f g : BV q → Int} →
    (∀ x : BV q, f x = g x) → sumBV q f = sumBV q g
  | 0,     _, _, h => h ()
  | q + 1, _, _, h => by
      simp only [sumBV]
      rw [sumBV_congr (fun v => h (false, v)), sumBV_congr (fun v => h (true, v))]

theorem sumBV_const_zero : (q : Nat) → sumBV q (fun _ => 0) = 0
  | 0     => rfl
  | q + 1 => by simp only [sumBV, sumBV_const_zero q]; rfl

theorem sumBV_scale : (q : Nat) → (c : Int) → (f : BV q → Int) →
    sumBV q (fun x => c * f x) = c * sumBV q f
  | 0,     _, _ => rfl
  | q + 1, c, f => by
      simp only [sumBV, sumBV_scale q c]
      exact (Int.mul_add c _ _).symm

theorem sumBV_delta_all_q : {q : Nat} → (x0 : BV q) → (f : BV q → Int) →
    sumBV q (fun y => if y = x0 then f y else 0) = f x0
  | 0,     (),       f => rfl
  | q + 1, (b0, v0), f => by
      cases b0
      · show sumBV q (fun v => if ((false, v) : BV (q + 1)) = (false, v0) then f (false, v) else 0) +
             sumBV q (fun v => if ((true,  v) : BV (q + 1)) = (false, v0) then f (true,  v) else 0) =
             f (false, v0)
        have h0 : ∀ v : BV q, (if ((false, v) : BV (q + 1)) = (false, v0) then f (false, v) else 0) =
                              (if v = v0 then f (false, v) else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv; simp only [ite_true]
          · have hne : ((false, v) : BV (q + 1)) ≠ (false, v0) := fun h => hv (congrArg Prod.snd h)
            simp only [hne, hv, ite_false]
        have h1 : ∀ v : BV q, (if ((true, v) : BV (q + 1)) = (false, v0) then f (true, v) else 0) = 0 := by
          intro v
          have hne : ((true, v) : BV (q + 1)) ≠ (false, v0) := fun h => Bool.noConfusion (congrArg Prod.fst h)
          simp only [hne, ite_false]
        rw [sumBV_congr h0, sumBV_congr h1, sumBV_delta_all_q v0 (fun v => f (false, v)),
            sumBV_const_zero, Int.add_zero]
      · show sumBV q (fun v => if ((false, v) : BV (q + 1)) = (true, v0) then f (false, v) else 0) +
             sumBV q (fun v => if ((true,  v) : BV (q + 1)) = (true, v0) then f (true,  v) else 0) =
             f (true, v0)
        have h0 : ∀ v : BV q, (if ((false, v) : BV (q + 1)) = (true, v0) then f (false, v) else 0) = 0 := by
          intro v
          have hne : ((false, v) : BV (q + 1)) ≠ (true, v0) := fun h => Bool.noConfusion (congrArg Prod.fst h)
          simp only [hne, ite_false]
        have h1 : ∀ v : BV q, (if ((true, v) : BV (q + 1)) = (true, v0) then f (true, v) else 0) =
                              (if v = v0 then f (true, v) else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv; simp only [ite_true]
          · have hne : ((true, v) : BV (q + 1)) ≠ (true, v0) := fun h => hv (congrArg Prod.snd h)
            simp only [hne, hv, ite_false]
        rw [sumBV_congr h0, sumBV_congr h1, sumBV_const_zero,
            sumBV_delta_all_q v0 (fun v => f (true, v)), Int.zero_add]

/-! ### 2. General Monomial Operators & Flat Weyl Chart Right Action -/

def matMulBV {q : Nat} (T U : BV q → BV q → Int) (y x : BV q) : Int :=
  sumBV q (fun z => T y z * U z x)

def idMatBV {q : Nat} (y x : BV q) : Int :=
  if y = x then 1 else 0

def hadamardLeft {q : Nat} (T : BV q → BV q → Int) (u x : BV q) : Int :=
  sumBV q (fun y => pm1 (bdot u y) * T y x)

def weylChart {q : Nat} (T : BV q → BV q → Int) (u x : BV q) : Int :=
  pm1 (bdot u x) * hadamardLeft T u x

theorem weylChart_id_all_q {q : Nat} (u x : BV q) :
    weylChart idMatBV u x = 1 := by
  dsimp [weylChart, hadamardLeft, idMatBV]
  have hterm : ∀ y : BV q,
      pm1 (bdot u y) * (if y = x then (1 : Int) else 0) =
      (if y = x then pm1 (bdot u y) else 0) := by
    intro y
    by_cases hy : y = x
    · simp only [hy, ite_true, Int.mul_one]
    · simp only [hy, ite_false, Int.mul_zero]
  rw [sumBV_congr hterm, sumBV_delta_all_q x (fun y => pm1 (bdot u y)), pm1_sq]

/-- General monomial operator U_{pi, phi} |x> = phi(x) |pi(x)>.
    Unlike translation gates x -> x + a in #16, pi : BV q -> BV q may be ANY
    map (in particular any reversible bijection such as CNOT or Toffoli). -/
def monoMat {q : Nat} (pi : BV q → BV q) (phi : BV q → Int) (z x : BV q) : Int :=
  if z = pi x then phi x else 0

/-- Target B1 Theorem: General Monomial Weyl Chart Right Action for all q >= 0:
      K_{T U_{pi, phi}}(u, x) = phi(x) * (-1)^{<u, x + pi(x)>_2} * K_T(u, pi(x)). -/
theorem weylChart_mono_right_all_q {q : Nat}
    (T : BV q → BV q → Int) (pi : BV q → BV q) (phi : BV q → Int) (u x : BV q) :
    weylChart (matMulBV T (monoMat pi phi)) u x =
      phi x * pm1 (bdot u (bxor x (pi x))) * weylChart T u (pi x) := by
  have hcol : ∀ y : BV q,
      matMulBV T (monoMat pi phi) y x = T y (pi x) * phi x := by
    intro y
    dsimp [matMulBV, monoMat]
    have hterm : ∀ z : BV q,
        T y z * (if z = pi x then phi x else 0) =
        (if z = pi x then T y z * phi x else 0) := by
      intro z
      by_cases hz : z = pi x
      · simp only [hz, ite_true]
      · simp only [hz, ite_false, Int.mul_zero]
    rw [sumBV_congr hterm, sumBV_delta_all_q (pi x)]
  dsimp [weylChart, hadamardLeft]
  have hhad : ∀ y : BV q,
      pm1 (bdot u y) * matMulBV T (monoMat pi phi) y x =
        phi x * (pm1 (bdot u y) * T y (pi x)) := by
    intro y
    rw [hcol y, ← Int.mul_assoc, Int.mul_comm _ (phi x)]
  rw [sumBV_congr hhad, sumBV_scale, bdot_xor_right, pm1_xor]
  let S := sumBV q (fun y => pm1 (bdot u y) * T y (pi x))
  have hsq : pm1 (bdot u (pi x)) * pm1 (bdot u (pi x)) = 1 := pm1_sq _
  calc pm1 (bdot u x) * (phi x * S)
      = phi x * (pm1 (bdot u x) * S) := by
          rw [← Int.mul_assoc, Int.mul_comm (pm1 (bdot u x)) (phi x), Int.mul_assoc]
    _ = phi x * (pm1 (bdot u x) * ((pm1 (bdot u (pi x)) * pm1 (bdot u (pi x))) * S)) := by
          rw [hsq, Int.one_mul]
    _ = phi x * (pm1 (bdot u x) * pm1 (bdot u (pi x))) * (pm1 (bdot u (pi x)) * S) := by
          rw [Int.mul_assoc (pm1 (bdot u (pi x))), ← Int.mul_assoc (pm1 (bdot u x)), ← Int.mul_assoc (phi x)]

abbrev MonoGate (q : Nat) := (BV q → BV q) × (BV q → Int)

def execMonoWordMat {q : Nat} : List (MonoGate q) → (BV q → BV q → Int)
  | []      => idMatBV
  | g :: ws => matMulBV (execMonoWordMat ws) (monoMat g.1 g.2)

def compShiftPi {q : Nat} : List (MonoGate q) → BV q → BV q
  | [],      x => x
  | g :: ws, x => compShiftPi ws (g.1 x)

def compMultPhi {q : Nat} : List (MonoGate q) → BV q → Int
  | [],      _ => 1
  | g :: ws, x => g.2 x * compMultPhi ws (g.1 x)

/-- Arbitrary-depth terminal Weyl-chart law for general monomial words:
      K_{U_w}(u, x) = Phi_w(x) * (-1)^{<u, x + Pi_w(x)>_2}. -/
theorem weylChart_mono_word_all_q {q : Nat} :
    (w : List (MonoGate q)) → (u x : BV q) →
      weylChart (execMonoWordMat w) u x =
        compMultPhi w x * pm1 (bdot u (bxor x (compShiftPi w x)))
  | [], u, x => by
      simp only [execMonoWordMat, compMultPhi, compShiftPi, bxor_self,
                 bdot_zero_right, weylChart_id_all_q]
      rfl
  | g :: ws, u, x => by
      simp only [execMonoWordMat, compMultPhi, compShiftPi]
      rw [weylChart_mono_right_all_q, weylChart_mono_word_all_q ws u (g.1 x)]
      have hdot :
          xor (bdot u (bxor x (g.1 x))) (bdot u (bxor (g.1 x) (compShiftPi ws (g.1 x)))) =
          bdot u (bxor x (compShiftPi ws (g.1 x))) := by
        rw [← bdot_xor_right]
        have hcancel :
            bxor (bxor x (g.1 x)) (bxor (g.1 x) (compShiftPi ws (g.1 x))) =
            bxor x (compShiftPi ws (g.1 x)) := by
          rw [bxor_assoc, ← bxor_assoc (g.1 x) (g.1 x), bxor_self, bxor_zero_left]
        rw [hcancel]
      calc (g.2 x * pm1 (bdot u (bxor x (g.1 x)))) *
             (compMultPhi ws (g.1 x) * pm1 (bdot u (bxor (g.1 x) (compShiftPi ws (g.1 x)))))
          = (g.2 x * compMultPhi ws (g.1 x)) *
              (pm1 (bdot u (bxor x (g.1 x))) * pm1 (bdot u (bxor (g.1 x) (compShiftPi ws (g.1 x))))) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (pm1 _), Int.mul_comm (pm1 _) (compMultPhi _ _),
                  Int.mul_assoc (compMultPhi _ _), ← Int.mul_assoc (g.2 x)]
        _ = (g.2 x * compMultPhi ws (g.1 x)) *
              pm1 (bdot u (bxor x (compShiftPi ws (g.1 x)))) := by
              rw [← pm1_xor, hdot]

/-- Orthogonality of any reversible unitary monomial gate (pi invertible, phi(x)^2 = 1). -/
theorem mono_reversible_orthog_all_q {q : Nat}
    (pi piInv : BV q → BV q) (phi : BV q → Int)
    (hL : ∀ x : BV q, piInv (pi x) = x)
    (_hR : ∀ y : BV q, pi (piInv y) = y)
    (hphi : ∀ x : BV q, phi x * phi x = 1)
    (y x : BV q) :
    matMulBV (fun a b => monoMat pi phi b a) (monoMat pi phi) y x = idMatBV y x := by
  dsimp [matMulBV, monoMat, idMatBV]
  have hterm : ∀ z : BV q,
      (if z = pi y then phi y else 0) * (if z = pi x then phi x else 0) =
      (if z = pi x then (if pi x = pi y then phi y * phi x else 0) else 0) := by
    intro z
    by_cases hzx : z = pi x
    · subst hzx
      by_cases hxy : pi x = pi y
      · simp only [hxy, ite_true]
      · simp only [hxy, ite_false, Int.zero_mul, ite_self]
    · simp only [hzx, ite_false, Int.mul_zero]
  rw [sumBV_congr hterm, sumBV_delta_all_q (pi x)]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    exact hphi y
  · have hpi_ne : pi x ≠ pi y := by
      intro heq
      apply hyx
      calc y = piInv (pi y) := (hL y).symm
        _ = piInv (pi x) := by rw [heq]
        _ = x := hL x
    simp only [hyx, hpi_ne, ite_false]

/-! ### 3. Reversible Toffoli Gate CCX as an Involutive Monomial Gate -/

theorem bget_bsetFlip_same : {q : Nat} → (x : BV q) → (tgt : Fin q) →
    bget (bsetFlip x tgt) tgt = !(bget x tgt)
  | 0,     _,      r          => Fin.elim0 r
  | _ + 1, (_, _), ⟨0, _⟩     => rfl
  | _ + 1, (_, u), ⟨i + 1, h⟩ => bget_bsetFlip_same u ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem bget_bsetFlip_ne : {q : Nat} → (x : BV q) → (tgt j : Fin q) →
    tgt ≠ j → bget (bsetFlip x tgt) j = bget x j
  | 0,     _,      r,          _,          _   => Fin.elim0 r
  | _ + 1, (_, _), ⟨0, _⟩,     ⟨0, _⟩,     hne => absurd rfl hne
  | _ + 1, (_, _), ⟨0, _⟩,     ⟨_ + 1, _⟩, _   => rfl
  | _ + 1, (_, _), ⟨_ + 1, _⟩, ⟨0, _⟩,     _   => rfl
  | _ + 1, (_, u), ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hne => by
      have hne' : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin _) ≠ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
        intro heq; apply hne; cases heq; rfl
      exact bget_bsetFlip_ne u ⟨i, _⟩ ⟨j, _⟩ hne'

theorem bsetFlip_invol : {q : Nat} → (x : BV q) → (tgt : Fin q) →
    bsetFlip (bsetFlip x tgt) tgt = x
  | 0,     _,      r          => Fin.elim0 r
  | _ + 1, (a, u), ⟨0, _⟩     => by
      simp only [bsetFlip]
      cases a <;> rfl
  | _ + 1, (a, u), ⟨i + 1, h⟩ => by
      simp only [bsetFlip]
      rw [bsetFlip_invol u ⟨i, Nat.lt_of_succ_lt_succ h⟩]

def toffoliPi {q : Nat} (c1 c2 tgt : Fin q) (x : BV q) : BV q :=
  if bget x c1 && bget x c2 then bsetFlip x tgt else x

/-- Any Toffoli gate CCX_{c1, c2 -> tgt} with tgt distinct from {c1, c2} is an
    exact involution on BV q (hence reversible bijection) and obeys the native Weyl action. -/
theorem toffoli_invol_and_weyl_all_q {q : Nat}
    (c1 c2 tgt : Fin q) (hc1 : tgt ≠ c1) (hc2 : tgt ≠ c2) (T : BV q → BV q → Int) (u x : BV q) :
    toffoliPi c1 c2 tgt (toffoliPi c1 c2 tgt x) = x ∧
    weylChart (matMulBV T (monoMat (toffoliPi c1 c2 tgt) (fun _ => 1))) u x =
      pm1 (bdot u (bxor x (toffoliPi c1 c2 tgt x))) * weylChart T u (toffoliPi c1 c2 tgt x) := by
  constructor
  · dsimp [toffoliPi]
    by_cases hctrl : (bget x c1 && bget x c2) = true
    · simp only [hctrl, ite_true]
      rw [bget_bsetFlip_ne x tgt c1 hc1, bget_bsetFlip_ne x tgt c2 hc2, hctrl]
      simp only [ite_true]
      exact bsetFlip_invol x tgt
    · have hfalse : (bget x c1 && bget x c2) = false := Bool.eq_false_iff.mpr hctrl
      simp only [hfalse, Bool.false_eq_true, ite_false]
  · rw [weylChart_mono_right_all_q]
    rw [Int.one_mul]

/-! ### 4. EDROH General Monomial Defect Transport (Zero False CON) -/

def dualEncode (s p : Int) : Int × Int := (s + p, s - p)
def dualDecode2 (w : Int × Int) : Int × Int := (w.1 + w.2, w.1 - w.2)
def dualDefect2 (w : Int × Int) : Int := (dualDecode2 w).1 - iabs (dualDecode2 w).2

/-- Native dual-rail Weyl update for general monomial operator (pi, phi):
    1) Read cell W(u, pi(x));
    2) Swap rails iff <u, x + pi(x)>_2 = 1 (zero arithmetic negation);
    3) Multiply nonnegative rail components by (phi^+, phi^-) = (max(phi,0), max(-phi,0)). -/
def dualMonoStep {q : Nat} (W : BV q → BV q → Int × Int)
    (pi : BV q → BV q) (phi : BV q → Int) (u x : BV q) : Int × Int :=
  let src := W u (pi x)
  let sw := if bdot u (bxor x (pi x)) then (src.2, src.1) else src
  let ph := phi x
  let phPos := if 0 < ph then ph else 0
  let phNeg := if ph < 0 then -ph else 0
  (phPos * sw.1 + phNeg * sw.2, phPos * sw.2 + phNeg * sw.1)

/-- Target B1 Theorem: Exact EDROH Defect Transport under arbitrary monomial gates:
    Delta_2(W'(u, x)) = |phi(x)| * Delta_2(W(u, pi(x))), preserving rail nonnegativity
    and yielding strict defect invariance (zero false CON) whenever |phi(x)| = 1. -/
theorem edroh_mono_defect_transport_all_q {q : Nat}
    (W : BV q → BV q → Int × Int) (pi : BV q → BV q) (phi : BV q → Int) (u x : BV q) :
    (dualDecode2 (dualMonoStep W pi phi u x)).1 =
      iabs (phi x) * (dualDecode2 (W u (pi x))).1 ∧
    (dualDecode2 (dualMonoStep W pi phi u x)).2 =
      phi x * pm1 (bdot u (bxor x (pi x))) * (dualDecode2 (W u (pi x))).2 ∧
    dualDefect2 (dualMonoStep W pi phi u x) =
      iabs (phi x) * dualDefect2 (W u (pi x)) ∧
    ((0 ≤ (W u (pi x)).1 ∧ 0 ≤ (W u (pi x)).2) →
      0 ≤ (dualMonoStep W pi phi u x).1 ∧ 0 ≤ (dualMonoStep W pi phi u x).2) := by
  dsimp [dualMonoStep, dualDefect2, dualDecode2]
  rcases W u (pi x) with ⟨w1, w2⟩
  have hdec1 : ∀ (a b : Int), (a * w1 + b * w2) + (a * w2 + b * w1) = (a + b) * (w1 + w2) := by
    intro a b
    calc (a * w1 + b * w2) + (a * w2 + b * w1)
        = (a * w1 + a * w2) + (b * w2 + b * w1) := by omega
      _ = a * (w1 + w2) + b * (w2 + w1) := by rw [← Int.mul_add, ← Int.mul_add]
      _ = a * (w1 + w2) + b * (w1 + w2) := by rw [Int.add_comm w2 w1]
      _ = (a + b) * (w1 + w2) := (Int.add_mul a b (w1 + w2)).symm
  have hdec2 : ∀ (a b : Int), (a * w1 + b * w2) - (a * w2 + b * w1) = (a - b) * (w1 - w2) := by
    intro a b
    calc (a * w1 + b * w2) - (a * w2 + b * w1)
        = (a * w1 - a * w2) - (b * w1 - b * w2) := by omega
      _ = a * (w1 - w2) - b * (w1 - w2) := by rw [← Int.mul_sub, ← Int.mul_sub]
      _ = (a - b) * (w1 - w2) := (Int.sub_mul a b (w1 - w2)).symm
  have hdec1_sw : ∀ (a b : Int), (a * w2 + b * w1) + (a * w1 + b * w2) = (a + b) * (w1 + w2) := by
    intro a b
    rw [Int.add_comm (a * w2 + b * w1)]
    exact hdec1 a b
  have hdec2_sw : ∀ (a b : Int), (a * w2 + b * w1) - (a * w1 + b * w2) = (a - b) * (-(w1 - w2)) := by
    intro a b
    calc (a * w2 + b * w1) - (a * w1 + b * w2)
        = -( (a * w1 + b * w2) - (a * w2 + b * w1) ) := by omega
      _ = -((a - b) * (w1 - w2)) := by rw [hdec2]
      _ = (a - b) * (-(w1 - w2)) := (Int.mul_neg (a - b) (w1 - w2)).symm
  cases hb : bdot u (bxor x (pi x))
  · simp only [Bool.false_eq_true, ite_false, pm1, Int.mul_one]
    have hs1 : (if 0 < phi x then phi x else 0) + (if phi x < 0 then -phi x else 0) = iabs (phi x) := by
      unfold iabs
      by_cases hp : 0 < phi x <;> by_cases hn : phi x < 0 <;>
        simp only [hp, hn, ite_true, ite_false] <;> omega
    have hs2 : (if 0 < phi x then phi x else 0) - (if phi x < 0 then -phi x else 0) = phi x := by
      by_cases hp : 0 < phi x <;> by_cases hn : phi x < 0 <;>
        simp only [hp, hn, ite_true, ite_false] <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdec1, hs1]
    · rw [hdec2, hs2]
    · rw [hdec1, hdec2, hs1, hs2, iabs_mul, ← Int.mul_sub]
    · intro ⟨hw1, hw2⟩
      have hpa : 0 ≤ (if 0 < phi x then phi x else 0) := by
        by_cases hp : 0 < phi x <;> simp only [hp, ite_true, ite_false] <;> omega
      have hpb : 0 ≤ (if phi x < 0 then -phi x else 0) := by
        by_cases hn : phi x < 0 <;> simp only [hn, ite_true, ite_false] <;> omega
      constructor
      · exact Int.add_nonneg (Int.mul_nonneg hpa hw1) (Int.mul_nonneg hpb hw2)
      · exact Int.add_nonneg (Int.mul_nonneg hpa hw2) (Int.mul_nonneg hpb hw1)
  · simp only [ite_true, pm1]
    have hs1 : (if 0 < phi x then phi x else 0) + (if phi x < 0 then -phi x else 0) = iabs (phi x) := by
      unfold iabs
      by_cases hp : 0 < phi x <;> by_cases hn : phi x < 0 <;>
        simp only [hp, hn, ite_true, ite_false] <;> omega
    have hs2 : (if 0 < phi x then phi x else 0) - (if phi x < 0 then -phi x else 0) = phi x := by
      by_cases hp : 0 < phi x <;> by_cases hn : phi x < 0 <;>
        simp only [hp, hn, ite_true, ite_false] <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdec1_sw, hs1]
    · rw [hdec2_sw, hs2, Int.mul_neg, Int.mul_neg, Int.mul_one]
      exact (Int.neg_mul (phi x) (w1 - w2)).symm
    · rw [hdec1_sw, hdec2_sw, hs1, hs2, iabs_mul, iabs_neg, ← Int.mul_sub]
    · intro ⟨hw1, hw2⟩
      have hpa : 0 ≤ (if 0 < phi x then phi x else 0) := by
        by_cases hp : 0 < phi x <;> simp only [hp, ite_true, ite_false] <;> omega
      have hpb : 0 ≤ (if phi x < 0 then -phi x else 0) := by
        by_cases hn : phi x < 0 <;> simp only [hn, ite_true, ite_false] <;> omega
      constructor
      · exact Int.add_nonneg (Int.mul_nonneg hpa hw2) (Int.mul_nonneg hpb hw1)
      · exact Int.add_nonneg (Int.mul_nonneg hpa hw1) (Int.mul_nonneg hpb hw2)

end TreeWeyl
