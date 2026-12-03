module
public import OddPrimeAction
public section

open scoped BigOperators commutatorElement

namespace CoclassTwo.OddPrime

private theorem geom_sum_prime {p : ℕ} [Fact p.Prime] {R : Type*} [Ring R]
    [Algebra (ZMod p) R] (a : R) :
    (∑ i ∈ Finset.range p, a ^ i) = (a - 1) ^ (p - 1) := by
  let X : Polynomial (ZMod p) := Polynomial.X
  have hne : X - 1 ≠ 0 := by
    simpa [X] using (Polynomial.X_sub_C_ne_zero (1 : ZMod p))
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h : (∑ i ∈ Finset.range p, X ^ i) = (X - 1) ^ (p - 1) := by
    apply mul_left_cancel₀ hne
    rw [mul_geom_sum, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt hp),
      sub_pow_char, one_pow]
  simpa [X, map_sum] using congrArg (Polynomial.aeval a) h

abbrev ShiftEnd (p : ℕ) := Module.End (ZMod p) (Coordinates p)
abbrev shift (p : ℕ) : ShiftEnd p := jordanShift (ZMod p) (p + 1)

@[expose] def actionEnd (p : ℕ) (a : Multiplicative (ZMod (p ^ 2))) : ShiftEnd p :=
  (1 + shift p) ^ a.toAdd.val

theorem action_pow_apply (p : ℕ) [Fact p.Prime] (a : Multiplicative (ZMod (p ^ 2)))
    (n : ℕ) (v : Coordinates p) :
    (cyclicAction p (a ^ n) (Multiplicative.ofAdd v)).toAdd = (actionEnd p a ^ n) v := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have h : (Multiplicative.ofAdd (a.toAdd.val : ZMod (p ^ 2))) = a :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val a.toAdd)
  rw [map_pow, ← h, cyclicAction_natCast, ← pow_mul, shiftAut_pow_apply]
  rw [actionEnd, h, pow_mul]

theorem family_pow_left (p : ℕ) [Fact p.Prime] (g : Family p) (n : ℕ) :
    (g ^ n).left.toAdd =
      (∑ i ∈ Finset.range n, actionEnd p g.right ^ i) g.left.toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ g n, SemidirectProduct.mul_left, Finset.sum_range_succ]
    change (g ^ n).left.toAdd + (cyclicAction p (g ^ n).right g.left).toAdd = _
    have hright : (g ^ n).right = g.right ^ n := map_pow
      (SemidirectProduct.rightHom (φ := cyclicAction p)) g n
    rw [ih, hright]
    change _ + (cyclicAction p (g.right ^ n) (Multiplicative.ofAdd g.left.toAdd)).toAdd = _
    rw [action_pow_apply, LinearMap.add_apply]

theorem family_pth_pow_left (p : ℕ) [Fact p.Prime] (g : Family p) :
    (g ^ p).left.toAdd = ((actionEnd p g.right - 1) ^ (p - 1)) g.left.toAdd := by
  rw [family_pow_left, geom_sum_prime]

theorem actionEnd_sub_one_factor (p : ℕ) (a : Multiplicative (ZMod (p ^ 2))) :
    ∃ B : ShiftEnd p, Commute (shift p) B ∧ actionEnd p a - 1 = shift p * B := by
  let T : ShiftEnd p := 1 + shift p
  let B := ∑ i ∈ Finset.range a.toAdd.val, T ^ i
  have hc : Commute (shift p) T := (Commute.one_right _).add_right (Commute.refl _)
  refine ⟨B, Commute.sum_right _ _ _ (fun i _ => hc.pow_right i), ?_⟩
  change T ^ a.toAdd.val - 1 = shift p * B
  simpa [B, T, add_sub_cancel_left] using (mul_geom_sum T a.toAdd.val).symm

@[expose] def basisVec (p : ℕ) (i : Fin (p + 1)) : Coordinates p := fun j => if j = i then 1 else 0

@[expose] noncomputable def b (p : ℕ) [Fact p.Prime] : Family p :=
  SemidirectProduct.inl (Multiplicative.ofAdd (basisVec p 0))

@[expose] noncomputable def a (p : ℕ) [Fact p.Prime] : Family p :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))

theorem inl_pow_eq_one (p : ℕ) [Fact p.Prime] (v : Coordinates p) :
    (SemidirectProduct.inl (φ := cyclicAction p) (Multiplicative.ofAdd v)) ^ p = 1 := by
  rw [← map_pow]
  have hz : Multiplicative.ofAdd v ^ p = 1 := by
    change p • v = 0
    funext i
    change p • v i = 0
    simp [nsmul_eq_mul]
  rw [hz, map_one]

theorem commutator_mem_vector_range (p : ℕ) [Fact p.Prime] :
    commutator (Family p) ≤ (SemidirectProduct.inl (φ := cyclicAction p)).range := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  exact Group.Abelianization.commutator_le_ker _

theorem b_mul_a_pth_left (p : ℕ) [Fact p.Prime] :
    ((b p * a p) ^ p).left.toAdd = (shift p ^ (p - 1)) (basisVec p 0) := by
  rw [family_pth_pow_left]
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hp : 1 < p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  have hval : (1 : ZMod (p ^ 2)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  simp [a, b, actionEnd, hval]

theorem not_hallRegular_family (p : ℕ) [Fact p.Prime] :
    ¬ (∀ x y : Family p, ∃ c ∈ ⁅Subgroup.closure ({x, y} : Set (Family p)),
      Subgroup.closure ({x, y} : Set (Family p))⁆, x ^ p * y ^ p = (x * y) ^ p * c ^ p) := by
  intro h
  obtain ⟨c, hc, he⟩ := h (b p) (a p)
  have hc' : c ∈ commutator (Family p) := by
    apply (Subgroup.commutator_mono le_top le_top) hc
  obtain ⟨v, rfl⟩ := commutator_mem_vector_range p hc'
  have hb : b p ^ p = 1 := inl_pow_eq_one p _
  have hv : (SemidirectProduct.inl (φ := cyclicAction p) v) ^ p = 1 :=
    inl_pow_eq_one p v.toAdd
  rw [hb, hv, one_mul, mul_one] at he
  have ha : (a p ^ p).left = 1 := by rw [a, ← map_pow, SemidirectProduct.left_inr]
  let i : Fin (p + 1) := ⟨p - 1, by omega⟩
  have hcoord := congrArg (fun g : Family p => g.left.toAdd i) he
  change ((a p ^ p).left.toAdd) i = ((b p * a p) ^ p).left.toAdd i at hcoord
  rw [ha, b_mul_a_pth_left, jordanShift_pow_apply] at hcoord
  simp [i, basisVec] at hcoord

theorem actionEnd_comm_shift (p : ℕ) (a : Multiplicative (ZMod (p ^ 2))) (n : ℕ) :
    Commute (actionEnd p a) (shift p ^ n) := by
  have hc : Commute (1 + shift p) (shift p) :=
    (Commute.one_left _).add_left (Commute.refl _)
  exact (hc.pow_left _).pow_right _

theorem action_apply_add (p : ℕ) [Fact p.Prime] (a : Multiplicative (ZMod (p ^ 2)))
    (v : Coordinates p) :
    (cyclicAction p a (Multiplicative.ofAdd v)).toAdd = actionEnd p a v := by
  simpa using action_pow_apply p a 1 v

@[expose] noncomputable def vectorTail (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (Family p) where
  carrier := {g | g.left.toAdd ∈ LinearMap.range (shift p ^ n)}
  one_mem' := (shift p ^ n).range.zero_mem
  mul_mem' := by
    rintro g h ⟨v, hv⟩ ⟨w, hw⟩
    use v + actionEnd p g.right w
    change (shift p ^ n) (v + actionEnd p g.right w) =
      g.left.toAdd + (cyclicAction p g.right h.left).toAdd
    rw [map_add, hv, ← mul_apply_eq_comp, (actionEnd_comm_shift p g.right n).eq.symm,
      mul_apply_eq_comp, hw, ← action_apply_add]
    rfl
  inv_mem' := by
    rintro g ⟨v, hv⟩
    use actionEnd p g.right⁻¹ (-v)
    change (shift p ^ n) (actionEnd p g.right⁻¹ (-v)) =
      (cyclicAction p g.right⁻¹ g.left⁻¹).toAdd
    rw [← mul_apply_eq_comp, (actionEnd_comm_shift p g.right⁻¹ n).eq.symm,
      mul_apply_eq_comp, map_neg, hv, ← action_apply_add]
    rfl

theorem pth_pow_mem_tail_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (g : Family p) :
    g ^ p ∈ vectorTail p 2 := by
  obtain ⟨B, hB, h⟩ := actionEnd_sub_one_factor p g.right
  have hlo : 2 ≤ p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  change (g ^ p).left.toAdd ∈ LinearMap.range (shift p ^ 2)
  rw [family_pth_pow_left, h, hB.mul_pow]
  use (shift p ^ (p - 3) * B ^ (p - 1)) g.left.toAdd
  have he : 2 + (p - 3) = p - 1 := by omega
  rw [← mul_apply_eq_comp, ← mul_assoc, ← pow_add, he, mul_apply_eq_comp]

theorem shift_pow_apply_zero_first (p : ℕ) (n : ℕ) (i : Fin (p + 1)) (hi : i.val < n)
    (v : Coordinates p) : (shift p ^ n) v i = 0 := by
  rw [jordanShift_pow_apply]
  exact dite_eq_right (Nat.not_le_of_lt hi)

end CoclassTwo.OddPrime
