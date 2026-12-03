module

public import Mathlib

public section

open scoped BigOperators

namespace CoclassTwo.Classification

/-- In characteristic `p`, the norm polynomial for a cyclic group of order
`p ^ r` is the `(p ^ r - 1)`st power of the augmentation element. -/
theorem cyclicNorm_eq {p : ℕ} [Fact p.Prime] {R : Type*} [Ring R]
    [Algebra (ZMod p) R] (r : ℕ) (a : R) :
    (∑ i ∈ Finset.range (p ^ r), a ^ i) = (a - 1) ^ (p ^ r - 1) := by
  let X : Polynomial (ZMod p) := Polynomial.X
  have hne : X - 1 ≠ 0 := by
    simpa [X] using (Polynomial.X_sub_C_ne_zero (1 : ZMod p))
  have hp : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  have h : (∑ i ∈ Finset.range (p ^ r), X ^ i) = (X - 1) ^ (p ^ r - 1) := by
    apply mul_left_cancel₀ hne
    rw [mul_geom_sum, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt hp),
      sub_pow_char_pow, one_pow]
  simpa [X, map_sum] using congrArg (Polynomial.aeval a) h

/-- The norm vanishes whenever the nilpotence index is shorter than the
length of the cyclic group. -/
theorem cyclicNorm_eq_zero_of_short {p : ℕ} [Fact p.Prime] {R : Type*}
    [Ring R] [Algebra (ZMod p) R] (r d : ℕ) (a : R)
    (hd : d < p ^ r) (ha : (a - 1) ^ d = 0) :
    (∑ i ∈ Finset.range (p ^ r), a ^ i) = 0 := by
  rw [cyclicNorm_eq, ← Nat.add_sub_of_le (show d ≤ p ^ r - 1 by omega),
    pow_add, ha, zero_mul]

end CoclassTwo.Classification
