module

public import Mathlib

public section

/-!
# The cyclic action in the odd-prime coclass-two family

A first step toward the general family. A characteristic-`p` Jordan shift
with nilpotence index `p + 1` gives a unit of order exactly `p ^ 2`.
-/

namespace CoclassTwo.OddPrime

open scoped commutatorElement

variable {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]

theorem unipotent_pow_prime (j : R) : (1 + j) ^ p = 1 + j ^ p := by
  simpa using add_pow_char_of_commute p (Commute.one_left j)

theorem unipotent_pow_prime_sq (j : R) (h : j ^ (p + 1) = 0) :
    (1 + j) ^ (p ^ 2) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : p + 1 ≤ p ^ 2 := by nlinarith
  have hj : j ^ (p ^ 2) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, h, zero_mul]
  simpa [hj] using add_pow_char_pow_of_commute p 2 (Commute.one_left j)

/-- The unipotent action, regarded as a unit in the endomorphism ring. -/
def unipotentUnit (j : R) (h : j ^ (p + 1) = 0) : Rˣ :=
  Units.ofPowEqOne (1 + j) (p ^ 2) (unipotent_pow_prime_sq j h)
    (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)

theorem orderOf_unipotentUnit (j : R) (hnil : j ^ (p + 1) = 0)
    (hnonzero : j ^ p ≠ 0) : orderOf (unipotentUnit j hnil) = p ^ 2 := by
  have hpow : unipotentUnit j hnil ^ (p ^ 2) = 1 := by
    apply Units.ext
    change (1 + j) ^ (p ^ 2) = 1
    exact unipotent_pow_prime_sq j hnil
  refine orderOf_eq_of_pow_and_pow_div_prime hpow ?_
  intro q hq hqd
  have heq : q = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (Nat.Prime.dvd_of_dvd_pow hq hqd)).resolve_left (Nat.Prime.ne_one hq)
  subst q
  have hdiv : p ^ 2 / p = p := by
    rw [pow_two, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
  rw [hdiv]
  intro he
  have hv : (1 + j) ^ p = 1 := congrArg Units.val he
  rw [unipotent_pow_prime] at hv
  exact hnonzero (add_left_cancel (hv.trans (add_zero _).symm))

section Shift

variable (K : Type*) [Semiring K] (d : ℕ)

/-- Right shift on coordinates, dropping the final coordinate. -/
def jordanShift : Module.End K (Fin d → K) where
  toFun v i := if h : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩
  map_add' v w := by
    funext i
    by_cases h : i.val = 0 <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : i.val = 0 <;> simp [h]

theorem jordanShift_pow_apply (v : Fin d → K) (n : ℕ) (i : Fin d) :
    (jordanShift K d ^ n) v i =
      if h : n ≤ i.val then v ⟨i.val - n, by omega⟩ else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (if hz : i.val = 0 then 0 else
        (jordanShift K d ^ n) v ⟨i.val - 1, by omega⟩) = _
      by_cases hz : i.val = 0
      · simp [hz]
      · rw [dite_eq_right hz, ih]
        by_cases hn : n + 1 ≤ i.val
        · have hn' : n ≤ i.val - 1 := by omega
          simp only [dite_eq_left hn', dite_eq_left hn]
          apply congrArg v
          apply Fin.ext
          change i.val - 1 - n = i.val - (n + 1)
          omega
        · have hn' : ¬ n ≤ i.val - 1 := by omega
          simp [hn, hn']

theorem jordanShift_pow_dim : jordanShift K d ^ d = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [jordanShift_pow_apply]
  exact dite_eq_right (by omega)

end Shift

theorem jordanShift_pow_prime_ne_zero (p : ℕ) [Fact p.Prime] :
    jordanShift (ZMod p) (p + 1) ^ p ≠ 0 := by
  intro heq
  let i : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have h := congrArg (fun f : Module.End (ZMod p) (Fin (p + 1) → ZMod p) =>
    f (fun _ => 1) i) heq
  simp [jordanShift_pow_apply, i] at h

instance jordanEndCharP (p : ℕ) [Fact p.Prime] :
    CharP (Module.End (ZMod p) (Fin (p + 1) → ZMod p)) p := by
  apply charP_of_injective_algebraMap (R := ZMod p) _ p
  intro x y h
  let i : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
  have he := congrArg (fun f : Module.End (ZMod p) (Fin (p + 1) → ZMod p) =>
    f (fun _ => 1) i) h
  simpa [Algebra.algebraMap_eq_smul_one] using he

/-- The explicit dimension-`p + 1` shift yields a unit of order `p ^ 2`. -/
theorem orderOf_jordanShift_action (p : ℕ) [Fact p.Prime] :
    orderOf (unipotentUnit (jordanShift (ZMod p) (p + 1))
      (jordanShift_pow_dim (ZMod p) (p + 1))) = p ^ 2 :=
  orderOf_unipotentUnit _ _ (jordanShift_pow_prime_ne_zero p)

abbrev Coordinates (p : ℕ) := Fin (p + 1) → ZMod p

/-- Units of the linear endomorphism ring act on the underlying additive group. -/
def unitsToMulAut (p : ℕ) :
    (Module.End (ZMod p) (Coordinates p))ˣ →* MulAut (Multiplicative (Coordinates p)) where
  toFun u := (LinearMap.GeneralLinearGroup.toLinearEquiv u).toAddEquiv.toMultiplicative
  map_one' := by ext v; rfl
  map_mul' u v := by ext x; rfl

def shiftAut (p : ℕ) [Fact p.Prime] : MulAut (Multiplicative (Coordinates p)) :=
  unitsToMulAut p (unipotentUnit (jordanShift (ZMod p) (p + 1))
    (jordanShift_pow_dim (ZMod p) (p + 1)))

theorem shiftAut_pow (p : ℕ) [Fact p.Prime] : shiftAut p ^ (p ^ 2) = 1 := by
  unfold shiftAut
  rw [← map_pow, ← orderOf_jordanShift_action p, pow_orderOf_eq_one, map_one]

private noncomputable def cyclicActionAdd (p : ℕ) [Fact p.Prime] :
    ZMod (p ^ 2) →+ Additive (MulAut (Multiplicative (Coordinates p))) :=
  ZMod.lift (p ^ 2) ⟨zmultiplesHom _ (Additive.ofMul (shiftAut p)), by
    change Additive.ofMul (shiftAut p ^ ((p ^ 2 : ℕ) : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, shiftAut_pow]⟩

/-- The cyclic factor of order `p ^ 2` acts by the unipotent shift. -/
noncomputable def cyclicAction (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod (p ^ 2)) →* MulAut (Multiplicative (Coordinates p)) :=
  (cyclicActionAdd p).toMultiplicative

theorem cyclicAction_generator (p : ℕ) [Fact p.Prime] :
    cyclicAction p (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = shiftAut p := by
  change Additive.toMul (cyclicActionAdd p 1) = shiftAut p
  unfold cyclicActionAdd
  rw [← Int.cast_one (R := ZMod (p ^ 2)), ZMod.lift_coe]
  simp

/-- The underlying group of the proposed all-prime counterexample. -/
abbrev Family (p : ℕ) [Fact p.Prime] :=
  Multiplicative (Coordinates p) ⋊[cyclicAction p] Multiplicative (ZMod (p ^ 2))

theorem family_card (p : ℕ) [Fact p.Prime] : Nat.card (Family p) = p ^ (p + 3) := by
  have hV : Nat.card (Multiplicative (Coordinates p)) = p ^ (p + 1) := by
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Coordinates]
  have hC : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [SemidirectProduct.card, hV, hC, ← pow_add]

theorem family_finite (p : ℕ) [Fact p.Prime] : Finite (Family p) :=
  Nat.finite_of_card_ne_zero (by rw [family_card]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem family_isPGroup (p : ℕ) [Fact p.Prime] : IsPGroup p (Family p) :=
  IsPGroup.of_card (family_card p)

/-- The p-th power of the cyclic generator, in cyclic coordinates. -/
@[expose] noncomputable def witness (p : ℕ) [Fact p.Prime] : Family p :=
  SemidirectProduct.inr (Multiplicative.ofAdd (p : ZMod (p ^ 2)))

theorem cyclicCoordinate_ne_zero (p : ℕ) [Fact p.Prime] :
    (p : ZMod (p ^ 2)) ≠ 0 := by
  intro h
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p) (by nlinarith : p < p ^ 2)
    ((CharP.cast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2) p).mp h)

theorem witness_order (p : ℕ) [Fact p.Prime] : orderOf (witness p) = p := by
  apply orderOf_eq_prime
  · rw [witness, ← map_pow]
    have hz : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul, ← pow_two, CharP.cast_eq_zero]
    have hs : Multiplicative.ofAdd (p : ZMod (p ^ 2)) ^ p = 1 := by
      change p • (p : ZMod (p ^ 2)) = 0
      simpa [nsmul_eq_mul] using hz
    rw [hs, map_one]
  · intro h
    exact cyclicCoordinate_ne_zero p (congrArg (fun g : Family p => g.right.toAdd) h)

theorem witness_not_lowerCentralSeries_two (p : ℕ) [Fact p.Prime] :
    witness p ∉ (⊤ : Subgroup (Family p)).lowerCentralSeries 2 := by
  intro h
  have hc : witness p ∈ commutator (Family p) := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact (⊤ : Subgroup (Family p)).lowerCentralSeries_antitone (by decide : 1 ≤ 2) h
  have hz := Group.Abelianization.commutator_le_ker
    (SemidirectProduct.rightHom (φ := cyclicAction p)) hc
  exact cyclicCoordinate_ne_zero p hz

theorem cyclicAction_natCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    cyclicAction p (Multiplicative.ofAdd (k : ZMod (p ^ 2))) = shiftAut p ^ k := by
  change Additive.toMul (cyclicActionAdd p (k : ZMod (p ^ 2))) = _
  rw [← Int.cast_natCast, cyclicActionAdd, ZMod.lift_coe]
  change shiftAut p ^ (k : ℤ) = _
  rw [zpow_natCast]

theorem shiftAut_pow_apply (p : ℕ) [Fact p.Prime] (k : ℕ) (v : Coordinates p) :
    ((shiftAut p ^ k) (Multiplicative.ofAdd v)).toAdd =
      ((1 + jordanShift (ZMod p) (p + 1)) ^ k) v := by
  unfold shiftAut
  rw [← map_pow]
  rfl

theorem cyclicAction_fixes (p : ℕ) [Fact p.Prime] (w : Coordinates p)
    (hw : jordanShift (ZMod p) (p + 1) w = 0) (a : Multiplicative (ZMod (p ^ 2))) :
    cyclicAction p a (Multiplicative.ofAdd w) = Multiplicative.ofAdd w := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have ha : a = Multiplicative.ofAdd (a.toAdd.val : ZMod (p ^ 2)) := by
    change a.toAdd = (a.toAdd.val : ZMod (p ^ 2))
    exact (ZMod.natCast_zmod_val a.toAdd).symm
  rw [ha, cyclicAction_natCast]
  apply Multiplicative.toAdd.injective
  rw [shiftAut_pow_apply]
  suffices h : ∀ n : ℕ, ((1 + jordanShift (ZMod p) (p + 1)) ^ n) w = w from h _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [hw]

theorem vector_mem_center (p : ℕ) [Fact p.Prime] (w : Coordinates p)
    (hw : jordanShift (ZMod p) (p + 1) w = 0) :
    SemidirectProduct.inl (φ := cyclicAction p) (Multiplicative.ofAdd w) ∈
      Subgroup.center (Family p) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply SemidirectProduct.ext
  · simp [cyclicAction_fixes p w hw, mul_comm]
  · simp

theorem witness_in_second_center (p : ℕ) [Fact p.Prime] :
    witness p ∈ Subgroup.upperCentralSeries (Family p) 2 := by
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro g
  rw [Subgroup.upperCentralSeries_one]
  let J := jordanShift (ZMod p) (p + 1)
  let v := g.left.toAdd
  let z : Family p := SemidirectProduct.inl (Multiplicative.ofAdd ((J ^ p) v))
  have hz : z ∈ Subgroup.center (Family p) := by
    apply vector_mem_center
    have h := congrArg (fun f : Module.End (ZMod p) (Coordinates p) => f v)
      (jordanShift_pow_dim (ZMod p) (p + 1))
    rw [pow_succ', mul_apply_eq_comp] at h
    exact h
  have hact : cyclicAction p (Multiplicative.ofAdd (p : ZMod (p ^ 2))) g.left =
      Multiplicative.ofAdd (v + (J ^ p) v) := by
    rw [cyclicAction_natCast]
    apply Multiplicative.toAdd.injective
    change ((shiftAut p ^ p) (Multiplicative.ofAdd v)).toAdd = _
    rw [shiftAut_pow_apply, unipotent_pow_prime]
    rfl
  have hmul : witness p * g = z * (g * witness p) := by
    apply SemidirectProduct.ext
    · simp only [witness, z, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        map_one, MulAut.one_apply, one_mul, mul_one, hact]
      change v + (J ^ p) v = (J ^ p) v + v
      exact add_comm _ _
    · simp [witness, z, mul_comm]
  have hcomm : ⁅witness p, g⁆ = z := by
    rw [commutatorElement_def, hmul]
    simp [mul_assoc]
  rwa [hcomm]

/-- The inclusion in the first assertion fails in the explicit family. -/
theorem family_second_center_noninclusion (p : ℕ) [Fact p.Prime] :
    ¬ Subgroup.closure {g : Family p |
      g ∈ Subgroup.upperCentralSeries (Family p) 2 ∧ g ^ p = 1} ≤
      (⊤ : Subgroup (Family p)).lowerCentralSeries 2 := by
  intro h
  have hpw : witness p ^ p = 1 := by
    simpa only [witness_order p] using pow_orderOf_eq_one (witness p)
  exact witness_not_lowerCentralSeries_two p
    (h (Subgroup.subset_closure ⟨witness_in_second_center p, hpw⟩))

end CoclassTwo.OddPrime
