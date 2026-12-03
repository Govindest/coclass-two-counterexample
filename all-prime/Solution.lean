module

public import FamilyProof

public section

namespace CoclassTwo.AllPrime

/-- At every odd prime there is a finite group satisfying all the hypotheses
of MathOverflow 165301 and failing its first inclusion. -/
theorem second_center_counterexample (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ (G : Type) (group : Group G), letI := group
      ∃ finite : Finite G, letI := finite
      IsPGroup p G ∧
      Nat.card G = p ^ (p + 3) ∧
      Group.rank G = 2 ∧
      Group.nilpotencyClass G + 2 = p + 3 ∧
      (¬ ∀ x y : G, ∃ c ∈ ⁅Subgroup.closure ({x, y} : Set G),
        Subgroup.closure ({x, y} : Set G)⁆, x ^ p * y ^ p = (x * y) ^ p * c ^ p) ∧
      (¬ commutator G ≤
        Subgroup.closure (Set.range fun g : G => g ^ p)) ∧
      Subgroup.centralizer
        (((Subgroup.center (frattini G)).map (frattini G).subtype :
          Subgroup G) : Set G) = frattini G ∧
      Nonempty (((Subgroup.upperCentralSeries G 2).map
          (QuotientGroup.mk' (Subgroup.center G))) ≃*
        (Multiplicative (ZMod p) × Multiplicative (ZMod p))) ∧
      (¬ Subgroup.closure {g : G |
        g ∈ Subgroup.upperCentralSeries G 2 ∧ g ^ p = 1} ≤
        (⊤ : Subgroup G).lowerCentralSeries 2) := by
  rcases CoclassTwo.OddPrime.family_all_hypotheses p hp with ⟨finite, rest⟩
  exact ⟨CoclassTwo.OddPrime.Family p, inferInstance, finite,
    CoclassTwo.OddPrime.family_isPGroup p, rest⟩

end CoclassTwo.AllPrime
