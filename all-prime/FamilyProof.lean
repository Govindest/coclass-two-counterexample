module

public import SeriesWork
public import PowerWork
public import FrattiniWork
public import CenterWork

public section

namespace CoclassTwo.OddPrime

/-- For every odd prime, the explicit group satisfies all the hypotheses of
MathOverflow 165301 and refutes its first conclusion. -/
theorem family_all_hypotheses (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Finite (Family p) ∧
    Nat.card (Family p) = p ^ (p + 3) ∧
    Group.rank (Family p) = 2 ∧
    Group.nilpotencyClass (Family p) + 2 = p + 3 ∧
    (¬ ∀ x y : Family p, ∃ c ∈ ⁅Subgroup.closure ({x, y} : Set (Family p)),
      Subgroup.closure ({x, y} : Set (Family p))⁆, x ^ p * y ^ p = (x * y) ^ p * c ^ p) ∧
    (¬ commutator (Family p) ≤
      Subgroup.closure (Set.range fun g : Family p => g ^ p)) ∧
    Subgroup.centralizer
      (((Subgroup.center (frattini (Family p))).map (frattini (Family p)).subtype :
        Subgroup (Family p)) : Set (Family p)) = frattini (Family p) ∧
    Nonempty (((Subgroup.upperCentralSeries (Family p) 2).map
        (QuotientGroup.mk' (Subgroup.center (Family p)))) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod p))) ∧
    (¬ Subgroup.closure {g : Family p |
      g ∈ Subgroup.upperCentralSeries (Family p) 2 ∧ g ^ p = 1} ≤
      (⊤ : Subgroup (Family p)).lowerCentralSeries 2) := by
  exact ⟨family_finite p, family_card p, family_rank p, by rw [family_nilpotencyClass],
    not_hallRegular_family p, not_powerful_family p hp, frattini_centralizer_family p,
    CenterWork.upper_quotient p, family_second_center_noninclusion p⟩

end CoclassTwo.OddPrime
