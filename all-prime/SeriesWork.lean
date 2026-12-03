module

public import OddPrimeAction

public section

namespace CoclassTwo.OddPrime

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

local notation "J" => jordanShift (ZMod p) (p + 1)
local notation "V" => Coordinates p
local notation "F" => Family p

/-- Embed a coordinate vector in the semidirect product. -/
@[expose] noncomputable def vectorIn (v : V) : F := SemidirectProduct.inl (Multiplicative.ofAdd v)

/-- The cyclic generator of the semidirect product. -/
noncomputable def cyclicGen : F := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))

theorem vectorIn_add (v w : V) : vectorIn p (v + w) = vectorIn p v * vectorIn p w :=
  map_mul SemidirectProduct.inl (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)

theorem vectorIn_zero : vectorIn p (0 : V) = 1 :=
  map_one SemidirectProduct.inl

theorem vectorIn_injective : Function.Injective (vectorIn p) :=
  SemidirectProduct.inl_injective.comp Multiplicative.ofAdd.injective

@[expose] noncomputable def shiftImageHom (n : ℕ) : Multiplicative V →* F :=
  MonoidHom.comp SemidirectProduct.inl ((J ^ n).toAddMonoidHom.toMultiplicative)

/-- The embedded image of the indicated power of the Jordan shift. -/
noncomputable def shiftImage (n : ℕ) : Subgroup F := (shiftImageHom p n).range

theorem mem_shiftImage_iff (n : ℕ) (g : F) :
    g ∈ shiftImage p n ↔ ∃ v : V, vectorIn p ((J ^ n) v) = g := by
  change (∃ x : Multiplicative V, shiftImageHom p n x = g) ↔ _
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.toAdd, h⟩
  · rintro ⟨v, h⟩
    exact ⟨Multiplicative.ofAdd v, h⟩

theorem coord_action (a : Multiplicative (ZMod (p ^ 2))) (v : V) :
    (cyclicAction p a (Multiplicative.ofAdd v)).toAdd =
      ((1 + J) ^ a.toAdd.val) v := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have ha : Multiplicative.ofAdd (a.toAdd.val : ZMod (p ^ 2)) = a :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val a.toAdd)
  calc
    _ = (cyclicAction p (Multiplicative.ofAdd (a.toAdd.val : ZMod (p^2)))
        (Multiplicative.ofAdd v)).toAdd := by rw [ha]
    _ = _ := by rw [cyclicAction_natCast, shiftAut_pow_apply]

theorem family_commutator_coords (g h : F) : ⁅g, h⁆ =
    vectorIn p (g.left.toAdd + (cyclicAction p g.right h.left).toAdd -
      (h.left.toAdd + (cyclicAction p h.right g.left).toAdd)) := by
  let d := (g * h).left.toAdd - (h * g).left.toAdd
  have hr : g * h = vectorIn p d * (h * g) := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp only [vectorIn, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply]
      change (g*h).left.toAdd = d + (h*g).left.toAdd
      dsimp [d]
      abel
    · simp [vectorIn, mul_comm]
  change ⁅g, h⁆ = vectorIn p d
  rw [commutatorElement_def, hr]
  simp [mul_assoc]

theorem commutator_generator_vector (v : V) :
    ⁅cyclicGen p, vectorIn p v⁆ = vectorIn p (J v) := by
  rw [family_commutator_coords]
  simp only [cyclicGen, vectorIn, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
    cyclicAction_generator]
  have hv := shiftAut_pow_apply p 1 v
  simp only [pow_one] at hv
  rw [hv]
  change SemidirectProduct.inl (Multiplicative.ofAdd (0 + (v + J v) - (v + 0))) = _
  congr 2
  abel

private theorem one_add_pow_factor {S : Type*} [Ring S] (j : S) (n : ℕ) :
    ∃ b : S, (1 + j) ^ n = 1 + j * b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      rw [pow_succ, hb]
      refine ⟨1 + b + b * j, ?_⟩
      noncomm_ring

theorem action_displacement (n : ℕ) (c : Multiplicative (ZMod (p ^ 2))) (v : V) :
    ∃ w : V, (cyclicAction p c (Multiplicative.ofAdd ((J ^ n) v))).toAdd -
      (J ^ n) v = (J ^ (n + 1)) w := by
  rw [coord_action]
  let k := c.toAdd.val
  obtain ⟨b, hb⟩ := one_add_pow_factor J k
  have hc : Commute J (1 + J) := (Commute.one_right J).add_right (Commute.refl J)
  have hcomm := (hc.pow_pow n k).eq
  refine ⟨b v, ?_⟩
  change ((1 + J) ^ k) ((J ^ n) v) - (J ^ n) v = (J ^ (n + 1)) (b v)
  rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp, hb]
  change (J ^ n) (v + J (b v)) - (J ^ n) v = _
  rw [map_add, pow_succ, mul_apply_eq_comp]
  abel

theorem family_commutator_eq_shiftImage : commutator F = shiftImage p 1 := by
  change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ = _
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro g _ h _
    obtain ⟨v, hv⟩ := action_displacement p 0 g.right h.left.toAdd
    obtain ⟨w, hw⟩ := action_displacement p 0 h.right g.left.toAdd
    simp only [pow_zero, one_apply_eq_self, zero_add] at hv hw
    rw [family_commutator_coords]
    exact (mem_shiftImage_iff p 1 _).mpr ⟨v - w, by
      have hv' : (cyclicAction p g.right h.left).toAdd - h.left.toAdd = (J ^ 1) v := hv
      have hw' : (cyclicAction p h.right g.left).toAdd - g.left.toAdd = (J ^ 1) w := hw
      rw [map_sub, ← hv', ← hw']
      apply congrArg (vectorIn p)
      abel⟩
  · intro g hg
    obtain ⟨v, rfl⟩ := (mem_shiftImage_iff p 1 g).mp hg
    rw [pow_one, ← commutator_generator_vector]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem commutator_shiftImage_top (n : ℕ) :
    ⁅shiftImage p n, (⊤ : Subgroup F)⁆ = shiftImage p (n + 1) := by
  rw [Subgroup.commutator_comm]
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro g _ h hh
    obtain ⟨v, rfl⟩ := (mem_shiftImage_iff p n h).mp hh
    obtain ⟨w, hw⟩ := action_displacement p n g.right v
    rw [family_commutator_coords]
    exact (mem_shiftImage_iff p (n + 1) _).mpr ⟨w, by
      change vectorIn p ((J ^ (n + 1)) w) =
        vectorIn p (g.left.toAdd +
          (cyclicAction p g.right (Multiplicative.ofAdd ((J ^ n) v))).toAdd -
          ((J ^ n) v + (cyclicAction p 1 g.left).toAdd))
      rw [map_one]
      change vectorIn p ((J ^ (n + 1)) w) =
        vectorIn p (g.left.toAdd +
          (cyclicAction p g.right (Multiplicative.ofAdd ((J ^ n) v))).toAdd -
          ((J ^ n) v + g.left.toAdd))
      rw [← hw]
      apply congrArg (vectorIn p)
      abel⟩
  · intro g hg
    obtain ⟨v, rfl⟩ := (mem_shiftImage_iff p (n + 1) g).mp hg
    have he : (J ^ (n + 1)) v = J ((J ^ n) v) := by rw [pow_succ', mul_apply_eq_comp]
    rw [he, ← commutator_generator_vector]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      ((mem_shiftImage_iff p n _).mpr ⟨v, rfl⟩)

theorem family_lowerCentralSeries_succ (n : ℕ) :
    (⊤ : Subgroup F).lowerCentralSeries (n + 1) = shiftImage p (n + 1) := by
  induction n with
  | zero => rw [Subgroup.top_lowerCentralSeries_one, family_commutator_eq_shiftImage]
  | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, ih, commutator_shiftImage_top]

theorem family_nilpotencyClass : Group.nilpotencyClass F = p + 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let _ : Finite F := family_finite p
  let _ : Group.IsNilpotent F := (family_isPGroup p).isNilpotent
  have htop : (⊤ : Subgroup F).lowerCentralSeries (p + 1) = ⊥ := by
    rw [family_lowerCentralSeries_succ]
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨v, rfl⟩ := (mem_shiftImage_iff p (p + 1) x).mp hx
    rw [jordanShift_pow_dim]
    exact Subgroup.mem_bot.mpr (vectorIn_zero p)
  have hnot : (⊤ : Subgroup F).lowerCentralSeries p ≠ ⊥ := by
    intro h
    have hsucc : p - 1 + 1 = p := by omega
    have hl : (⊤ : Subgroup F).lowerCentralSeries p = shiftImage p p := by
      simpa only [hsucc] using family_lowerCentralSeries_succ p (p - 1)
    rw [hl] at h
    apply jordanShift_pow_prime_ne_zero p
    apply LinearMap.ext
    intro v
    have hv : vectorIn p ((J ^ p) v) ∈ shiftImage p p :=
      (mem_shiftImage_iff p p _).mpr ⟨v, rfl⟩
    rw [h] at hv
    apply vectorIn_injective p
    exact (Subgroup.mem_bot.mp hv).trans (vectorIn_zero p).symm
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp htop
  have hnle := mt Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hnot
  omega

open scoped BigOperators IsMulCommutative

/-- The coordinate vector indexed by i. -/
def coordinateVector (i : Fin (p + 1)) : V := Pi.single i 1

theorem jordanShift_pow_coordinateVector_zero (i : Fin (p + 1)) :
    (J ^ i.val) (coordinateVector p 0) = coordinateVector p i := by
  funext j
  rw [jordanShift_pow_apply]
  by_cases he : i = j
  · subst j
    simp [coordinateVector, Pi.single_apply]
  · by_cases hle : i.val ≤ j.val
    · have hn : (⟨j.val - i.val, by omega⟩ : Fin (p + 1)) ≠ 0 := by
        intro hz
        have hv := congrArg Fin.val hz
        change j.val - i.val = 0 at hv
        apply he
        apply Fin.ext
        omega
      simp [coordinateVector, hle, hn, Ne.symm he]
    · simp [coordinateVector, hle, Ne.symm he]

theorem vectorIn_nsmul (n : ℕ) (v : V) : vectorIn p (n • v) = vectorIn p v ^ n :=
  map_pow SemidirectProduct.inl (Multiplicative.ofAdd v) n

theorem cyclicGen_pow (k : ℕ) : (cyclicGen p) ^ k =
    SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod (p ^ 2))) := by
  rw [cyclicGen, ← map_pow]
  apply congrArg SemidirectProduct.inr
  apply Multiplicative.toAdd.injective
  change k • (1 : ZMod (p ^ 2)) = _
  exact Nat.smul_one_eq_cast k

theorem family_two_generators :
    Subgroup.closure ({cyclicGen p, vectorIn p (coordinateVector p 0)} : Set F) = ⊤ := by
  classical
  let H := Subgroup.closure ({cyclicGen p, vectorIn p (coordinateVector p 0)} : Set F)
  have ha : cyclicGen p ∈ H := Subgroup.subset_closure (by simp)
  have hb : vectorIn p (coordinateVector p 0) ∈ H := Subgroup.subset_closure (by simp)
  have hshift (n : ℕ) : vectorIn p ((J ^ n) (coordinateVector p 0)) ∈ H := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hb
    | succ n ih =>
      have he : (J ^ (n + 1)) (coordinateVector p 0) = J ((J ^ n) (coordinateVector p 0)) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [he, ← commutator_generator_vector]
      exact H.commutator_le_self (Subgroup.commutator_mem_commutator ha ih)
  have hscaled (i : Fin (p + 1)) (c : ZMod p) : vectorIn p (Pi.single i c) ∈ H := by
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hbase : vectorIn p (coordinateVector p i) ∈ H := by
      rw [← jordanShift_pow_coordinateVector_zero p i]
      exact hshift i.val
    have he : Pi.single i c = c • coordinateVector p i := by
      funext j
      simp only [coordinateVector, Pi.smul_apply, Pi.single_apply]
      split <;> simp
    rw [he, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, vectorIn_nsmul]
    exact H.pow_mem hbase _
  have hvec (v : V) : vectorIn p v ∈ H := by
    have hs (s : Finset (Fin (p + 1))) : vectorIn p (∑ i ∈ s, Pi.single i (v i)) ∈ H := by
      induction s using Finset.induction_on with
      | empty => simp [vectorIn_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, vectorIn_add]
        exact H.mul_mem (hscaled i (v i)) ih
    rw [← Finset.univ_sum_single v]
    exact hs Finset.univ
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  apply top_unique
  intro g _
  have hright : SemidirectProduct.inr (φ := cyclicAction p) g.right ∈ H := by
    have hk := H.pow_mem ha g.right.toAdd.val
    rw [cyclicGen_pow, ZMod.natCast_zmod_val] at hk
    exact hk
  have hh := H.mul_mem (hvec g.left.toAdd) hright
  change SemidirectProduct.inl g.left * SemidirectProduct.inr g.right ∈ H at hh
  rwa [SemidirectProduct.inl_left_mul_inr_right] at hh

/-- This witness group is finite for every prime p. -/
instance familyFiniteInstance : Finite F := family_finite p

theorem family_rank : Group.rank F = 2 := by
  classical
  have hle : Group.rank F ≤ 2 := by
    let s : Finset F := {cyclicGen p, vectorIn p (coordinateVector p 0)}
    have hs : Subgroup.closure (s : Set F) = ⊤ := by simpa [s] using family_two_generators p
    exact (Group.rank_le hs).trans (by
      exact (Finset.card_insert_le _ _).trans (by simp))
  have hnoncomm : cyclicGen p * vectorIn p (coordinateVector p 0) ≠
      vectorIn p (coordinateVector p 0) * cyclicGen p := by
    intro h
    have hc := commutatorElement_eq_one_iff_mul_comm.mpr h
    rw [commutator_generator_vector, ← vectorIn_zero p] at hc
    have hz := vectorIn_injective p hc
    let i : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le (Fact.out : p.Prime).one_lt.le⟩
    have hv : J (coordinateVector p 0) = coordinateVector p i := by
      simpa [i] using jordanShift_pow_coordinateVector_zero p i
    rw [hv] at hz
    have he := congrFun hz i
    simp [coordinateVector] at he
  by_contra! hne
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec F
  have hsSmall : s.card = 0 ∨ s.card = 1 := by omega
  rcases hsSmall with hs0 | hs1
  · have hb : (⊥ : Subgroup F) = ⊤ := by simpa [Finset.card_eq_zero.mp hs0] using hgen
    have h : ∀ x : F, x = 1 := fun x => Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_top x)
    exact hnoncomm (h _ |>.trans (h _).symm)
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hs1
    have hcyc : IsCyclic F := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, by simpa [Subgroup.zpowers_eq_closure] using hgen⟩
    let _ : IsCyclic F := hcyc
    exact hnoncomm (mul_comm _ _)

/-- A vector lies in the image of J^n precisely when its first n coordinates vanish. -/
theorem shift_range_coords (n : ℕ) (w : V) :
    (∃ v : V, (J ^ n) v = w) ↔ ∀ i : Fin (p + 1), i.val < n → w i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i hi
    rw [jordanShift_pow_apply, dite_eq_right (Nat.not_le_of_gt hi)]
  · intro h
    let v : V := fun i =>
      if hi : i.val + n < p + 1 then w ⟨i.val + n, hi⟩ else 0
    refine ⟨v, ?_⟩
    funext i
    rw [jordanShift_pow_apply]
    by_cases hi : n ≤ i.val
    · rw [dite_eq_left hi]
      have hj : i.val - n + n < p + 1 := by rw [Nat.sub_add_cancel hi]; exact i.isLt
      simp only [v, dite_eq_left hj]
      congr 1
      apply Fin.ext
      exact Nat.sub_add_cancel hi
    · rw [dite_eq_right hi]
      exact (h i (Nat.lt_of_not_ge hi)).symm

theorem shiftImage_one_iff (g : F) :
    g ∈ shiftImage p 1 ↔ g.right = 1 ∧ g.left.toAdd 0 = 0 := by
  rw [mem_shiftImage_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨rfl, ?_⟩
    change ((J ^ 1) v) 0 = 0
    exact (shift_range_coords p 1 _).mp ⟨v, rfl⟩ 0 (by change 0 < 1; decide)
  · rintro ⟨hr, hl⟩
    obtain ⟨v, hv⟩ : ∃ v : V, (J ^ 1) v = g.left.toAdd := by
      apply (shift_range_coords p 1 _).mpr
      intro i hi
      have he : i = 0 := by
        apply Fin.ext
        change i.val = 0
        omega
      rwa [he]
    refine ⟨v, ?_⟩
    rw [hv]
    exact SemidirectProduct.ext rfl hr.symm

theorem coord_action_zero (c : Multiplicative (ZMod (p ^ 2))) (v : V) :
    (cyclicAction p c (Multiplicative.ofAdd v)).toAdd 0 = v 0 := by
  obtain ⟨w, hw⟩ := action_displacement p 0 c v
  simp only [pow_zero, one_apply_eq_self, zero_add] at hw
  have h0 := congrFun hw (0 : Fin (p + 1))
  have ht := (shift_range_coords p 1 _).mp ⟨w, rfl⟩ 0 (by change 0 < 1; decide)
  exact sub_eq_zero.mp (h0.trans ht)

end CoclassTwo.OddPrime
