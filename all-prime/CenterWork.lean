module

public import OddPrimeAction

public section

namespace CoclassTwo.OddPrime

open scoped commutatorElement

namespace CenterWork

noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "J" => jordanShift (ZMod p) (p + 1)
local notation "T" => (1 + J)
local prefix:max "ofA " => Multiplicative.ofAdd

private theorem prime_ge_two : 2 ≤ p := (Fact.out : p.Prime).two_le

private theorem modulus_pos : 0 < p ^ 2 := pow_pos (Fact.out : p.Prime).pos _

private instance : NeZero (p ^ 2) := ⟨Nat.ne_of_gt (modulus_pos p)⟩

/-- The second coordinate is changed by the first when the generator acts. -/
@[expose] def second : Fin (p + 1) := ⟨1, by have := prime_ge_two p; omega⟩

/-- The next-to-last vector coordinate survives in the central quotient. -/
def penult : Fin (p + 1) := ⟨p - 1, by omega⟩

theorem shift_apply (v : Coordinates p) (i : Fin (p + 1)) :
    J v i = if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0 := by
  simpa only [pow_one] using jordanShift_pow_apply (ZMod p) (p + 1) v 1 i

@[simp] theorem shift_apply_zero (v : Coordinates p) : J v 0 = 0 := by
  simp [shift_apply]

@[simp] theorem shift_apply_second (v : Coordinates p) : J v (second p) = v 0 := by
  rw [shift_apply, dite_eq_left (show 1 ≤ (second p).val from le_rfl)]
  rfl

theorem cyclicAction_nat_apply (k : ℕ) (v : Coordinates p) :
    (cyclicAction p (ofA (k : ZMod (p ^ 2))) (ofA v)).toAdd = (T ^ k) v := by
  rw [cyclicAction_natCast, shiftAut_pow_apply]

private theorem cyclicRight_val (a : Multiplicative (ZMod (p ^ 2))) :
    (ofA (a.toAdd.val : ZMod (p ^ 2))) = a :=
  Multiplicative.toAdd.injective (ZMod.natCast_zmod_val _)

theorem cyclicAction_apply_val (a : Multiplicative (ZMod (p ^ 2))) (v : Coordinates p) :
    (cyclicAction p a (ofA v)).toAdd = (T ^ a.toAdd.val) v := by
  conv_lhs => rw [← cyclicRight_val p a]
  exact cyclicAction_nat_apply p _ _

theorem cyclicAction_apply_first (a : Multiplicative (ZMod (p ^ 2))) (v : Coordinates p) :
    (cyclicAction p a (ofA v)).toAdd 0 = v 0 := by
  rw [cyclicAction_apply_val]
  generalize a.toAdd.val = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (T ^ k) v 0 + J ((T ^ k) v) 0 = _
    rw [shift_apply_zero, add_zero, ih]

theorem cyclicAction_apply_second (a : Multiplicative (ZMod (p ^ 2))) (v : Coordinates p) :
    (cyclicAction p a (ofA v)).toAdd (second p) =
      v (second p) + (a.toAdd.val : ZMod p) * v 0 := by
  rw [cyclicAction_apply_val]
  have hfirst (n : ℕ) : (T ^ n) v 0 = v 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (T ^ n) v 0 + J ((T ^ n) v) 0 = _
      rw [shift_apply_zero, add_zero, ih]
  generalize a.toAdd.val = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (T ^ k) v (second p) + J ((T ^ k) v) (second p) =
      v (second p) + ((k + 1 : ℕ) : ZMod p) * v 0
    rw [shift_apply_second, hfirst, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem cyclicAction_below_last_of_dvd (a : Multiplicative (ZMod (p ^ 2))) (v : Coordinates p)
    (ha : p ∣ a.toAdd.val) (i : Fin (p + 1)) (hi : i.val < p) :
    (cyclicAction p a (ofA v)).toAdd i = v i := by
  rw [cyclicAction_apply_val]
  obtain ⟨k, hk⟩ := ha
  rw [hk, pow_mul, unipotent_pow_prime]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((1 + J ^ p) ^ k) v i + (J ^ p) (((1 + J ^ p) ^ k) v) i = _
    rw [jordanShift_pow_apply, dite_eq_right (by omega), add_zero, ih]

theorem jordanShift_ker_iff (v : Coordinates p) :
    J v = 0 ↔ ∀ i : Fin (p + 1), i.val < p → v i = 0 := by
  constructor
  · intro hv i hi
    let j : Fin (p + 1) := ⟨i.val + 1, by omega⟩
    have hj := congrFun hv j
    change J v j = 0 at hj
    rw [shift_apply, dite_eq_left (show 1 ≤ j.val by dsimp [j]; omega)] at hj
    simpa [j] using hj
  · intro hv
    funext i
    change J v i = 0
    rw [shift_apply]
    split
    · exact hv _ (by change i.val - 1 < p; omega)
    · rfl

theorem shiftAut_order : orderOf (shiftAut p) = p ^ 2 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (shiftAut_pow p) ?_
  intro q hq hqd
  have hp : p.Prime := Fact.out
  have heq : q = p := ((Nat.dvd_prime hp).mp (Nat.Prime.dvd_of_dvd_pow hq hqd)).resolve_left hq.ne_one
  subst q
  have hdiv : p ^ 2 / p = p := by
    rw [pow_two, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv]
  intro he
  have he' (v : Coordinates p) := shiftAut_pow_apply p p v
  rw [he, unipotent_pow_prime] at he'
  apply jordanShift_pow_prime_ne_zero p
  apply LinearMap.ext
  intro v
  have hh : v = v + (J ^ p) v := he' v
  exact add_left_cancel ((hh.symm).trans (add_zero _).symm)

theorem cyclicAction_eq_one_iff (a : Multiplicative (ZMod (p ^ 2))) :
    cyclicAction p a = 1 ↔ a = 1 := by
  constructor
  · intro ha
    have hh : shiftAut p ^ a.toAdd.val = 1 := by
      rw [← cyclicAction_natCast, cyclicRight_val, ha]
    have hd := orderOf_dvd_of_pow_eq_one hh
    rw [shiftAut_order] at hd
    have hlt := ZMod.val_lt a.toAdd
    have hz : a.toAdd.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd hlt
    apply Multiplicative.toAdd.injective
    exact (ZMod.val_eq_zero _).mp hz
  · rintro rfl
    exact map_one _

theorem mem_center_coordinates (g : Family p) :
    g ∈ Subgroup.center (Family p) ↔
      g.right = 1 ∧ ∀ i : Fin (p + 1), i.val < p → g.left.toAdd i = 0 := by
  constructor
  · intro hg
    have hg' := Subgroup.mem_center_iff.mp hg
    have hr : cyclicAction p g.right = 1 := by
      apply MulEquiv.ext
      intro x
      have hh := congrArg SemidirectProduct.left
        (hg' (SemidirectProduct.inl x))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hh
      exact (mul_left_cancel ((mul_comm _ _).trans hh)).symm
    refine ⟨(cyclicAction_eq_one_iff _ _).mp hr, (jordanShift_ker_iff _ _).mp ?_⟩
    have hh := congrArg SemidirectProduct.left
      (hg' (SemidirectProduct.inr (ofA (1 : ZMod (p ^ 2)))))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, mul_one, one_mul] at hh
    have hv := congrArg Multiplicative.toAdd hh
    rw [cyclicAction_generator] at hv
    have he := shiftAut_pow_apply p 1 g.left.toAdd
    rw [pow_one] at he
    have he' : (shiftAut p g.left).toAdd = g.left.toAdd + J g.left.toAdd := he
    rw [he'] at hv
    exact add_left_cancel (hv.trans (add_zero _).symm)
  · rintro ⟨hr, hv⟩
    have hg : SemidirectProduct.inl g.left = g := by
      apply SemidirectProduct.ext
      · rfl
      · exact hr.symm
    rw [← hg]
    exact vector_mem_center p _ ((jordanShift_ker_iff _ _).mpr hv)

theorem cyclicAction_fixed_near_last (a : Multiplicative (ZMod (p ^ 2)))
    (v : Coordinates p) (hv : ∀ i : Fin (p + 1), i.val < p - 1 → v i = 0)
    (i : Fin (p + 1)) (hi : i.val < p) :
    (cyclicAction p a (ofA v)).toAdd i = v i := by
  rw [cyclicAction_apply_val]
  generalize a.toAdd.val = k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (T ^ k) v i + J ((T ^ k) v) i = v i
    rw [shift_apply, ih i hi]
    split
    · have ha : (⟨i.val - 1, by omega⟩ : Fin (p + 1)).val < p := by
        change i.val - 1 < p
        omega
      have hb : (⟨i.val - 1, by omega⟩ : Fin (p + 1)).val < p - 1 := by
        change i.val - 1 < p - 1
        omega
      rw [ih _ ha, hv _ hb, add_zero]
    · exact add_zero _

theorem commutator_center_iff_product_left (g h : Family p) :
    ⁅g,h⁆ ∈ Subgroup.center (Family p) ↔
      ∀ i : Fin (p + 1), i.val < p → (g * h).left.toAdd i = (h * g).left.toAdd i := by
  constructor
  · intro hc i hi
    obtain ⟨hr, hl⟩ := (mem_center_coordinates p _).mp hc
    have he : ⁅g,h⁆ * (h * g) = g * h := by
      simp [commutatorElement_def, mul_assoc]
    have he' := congrArg (fun x : Family p => x.left.toAdd i) he
    simp only [SemidirectProduct.mul_left, hr, map_one, MulAut.one_apply] at he'
    change ⁅g,h⁆.left.toAdd i + (h * g).left.toAdd i = (g * h).left.toAdd i at he'
    rw [hl i hi, zero_add] at he'
    exact he'.symm
  · intro he
    let z : Family p := SemidirectProduct.inl (ofA ((g * h).left.toAdd - (h * g).left.toAdd))
    have hz : z ∈ Subgroup.center (Family p) := by
      apply (mem_center_coordinates p _).mpr
      refine ⟨rfl, ?_⟩
      intro i hi
      change (g * h).left.toAdd i - (h * g).left.toAdd i = 0
      exact sub_eq_zero.mpr (he i hi)
    have hm : g * h = z * (h * g) := by
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        rw [show (z * (h * g)).left = z.left * cyclicAction p z.right (h * g).left from rfl,
          show z.right = 1 from rfl, map_one, MulAut.one_apply]
        change (g * h).left.toAdd = _ - _ + (h * g).left.toAdd
        rw [sub_add_cancel]
      · simp only [SemidirectProduct.mul_right, show z.right = 1 from rfl, one_mul, mul_comm g.right h.right]
    have hc : ⁅g,h⁆ = z := by
      rw [commutatorElement_def, hm]
      simp [mul_assoc]
    rwa [hc]

theorem mem_second_center_coordinates (g : Family p) :
    g ∈ Subgroup.upperCentralSeries (Family p) 2 ↔
      (p ∣ g.right.toAdd.val) ∧
        ∀ i : Fin (p + 1), i.val < p - 1 → g.left.toAdd i = 0 := by
  change g ∈ Subgroup.upperCentralSeries (Family p) (1 + 1) ↔ _
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  simp_rw [commutator_center_iff_product_left]
  constructor
  · intro h
    constructor
    · let v : Coordinates p := fun _ => 1
      have hh := h (SemidirectProduct.inl (ofA v)) (second p) (by
        change 1 < p
        exact prime_ge_two p)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hh
      change g.left.toAdd (second p) + (cyclicAction p g.right (ofA v)).toAdd (second p) =
        v (second p) + g.left.toAdd (second p) at hh
      rw [cyclicAction_apply_second] at hh
      simp only [v, mul_one] at hh
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      linear_combination hh
    · intro i hi
      let j : Fin (p + 1) := ⟨i.val + 1, by omega⟩
      have hh := h (SemidirectProduct.inr (ofA (1 : ZMod (p ^ 2)))) j (by
        change i.val + 1 < p
        omega)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, mul_one, one_mul, cyclicAction_generator] at hh
      have he := shiftAut_pow_apply p 1 g.left.toAdd
      rw [pow_one] at he
      have he' : (shiftAut p g.left).toAdd = g.left.toAdd + J g.left.toAdd := he
      rw [he'] at hh
      have hz : J g.left.toAdd j = 0 := add_left_cancel ((hh.symm).trans (add_zero _).symm)
      rw [shift_apply, dite_eq_left (show 1 ≤ j.val by dsimp [j]; omega)] at hz
      simpa [j] using hz
  · rintro ⟨hg, hz⟩ h i hi
    simp only [SemidirectProduct.mul_left]
    change g.left.toAdd i + (cyclicAction p g.right (ofA h.left.toAdd)).toAdd i =
      h.left.toAdd i + (cyclicAction p h.right (ofA g.left.toAdd)).toAdd i
    rw [cyclicAction_below_last_of_dvd _ _ _ hg i hi, cyclicAction_fixed_near_last _ _ _ hz i hi,
      add_comm]

theorem highDigit_add (a b : ZMod (p ^ 2)) (ha : p ∣ a.val) (hb : p ∣ b.val) :
    (((a + b).val / p : ℕ) : ZMod p) =
      ((a.val / p : ℕ) : ZMod p) + ((b.val / p : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  rw [ZMod.val_add, hka, hkb, ← Nat.mul_add, pow_two, Nat.mul_mod_mul_left]
  simp [Nat.mul_div_cancel_left _ hp, ZMod.natCast_mod]

theorem highDigit_eq_zero (a : ZMod (p ^ 2)) (ha : p ∣ a.val) :
    (((a.val / p : ℕ) : ZMod p) = 0) ↔ a = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ := ha
  have hlt := ZMod.val_lt a
  rw [hk, pow_two] at hlt
  have hklt : k < p := Nat.lt_of_mul_lt_mul_left hlt
  rw [hk, Nat.mul_div_cancel_left _ hp, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hd
    apply (ZMod.val_eq_zero _).mp
    rw [hk, Nat.eq_zero_of_dvd_of_lt hd hklt, Nat.mul_zero]
  · intro hz
    have hkv := (ZMod.val_eq_zero _).mpr hz
    rw [hk] at hkv
    exact (Nat.mul_eq_zero.mp hkv).elim (fun h => False.elim (hp.ne' h))
      (fun h => by simp [h])

abbrev U2 : Subgroup (Family p) := Subgroup.upperCentralSeries (Family p) 2

/-- Read the next-to-last vector coordinate and the cyclic coordinate divided by p. -/
def upperCoords : U2 p →* Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun g :=
    (ofA (g.val.left.toAdd (penult p)), ofA (((g.val.right.toAdd.val / p : ℕ) : ZMod p)))
  map_one' := by
    apply Prod.ext
    · rfl
    · change (((0 : ZMod (p ^ 2)).val / p : ℕ) : ZMod p) = 0
      simp
  map_mul' g h := by
    obtain ⟨hg, _⟩ := (mem_second_center_coordinates p g).mp g.property
    obtain ⟨hh, _⟩ := (mem_second_center_coordinates p h).mp h.property
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      change g.val.left.toAdd (penult p) +
          (cyclicAction p g.val.right (ofA h.val.left.toAdd)).toAdd (penult p) =
        g.val.left.toAdd (penult p) + h.val.left.toAdd (penult p)
      rw [cyclicAction_below_last_of_dvd p _ _ hg]
      change p - 1 < p
      have := prime_ge_two p
      omega
    · apply Multiplicative.toAdd.injective
      exact highDigit_add p _ _ hg hh

theorem upperCoords_surjective : Function.Surjective (upperCoords p) := by
  intro y
  classical
  let j := penult p
  let v : Coordinates p := fun i => if i = j then y.1.toAdd else 0
  let k : ℕ := p * y.2.toAdd.val
  have hval : (k : ZMod (p ^ 2)).val = k := by
    apply ZMod.val_natCast_of_lt
    change p * y.2.toAdd.val < p ^ 2
    exact pow_two p ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Fact.out : p.Prime).pos
  let g : Family p := ⟨ofA v, ofA (k : ZMod (p ^ 2))⟩
  have hg : g ∈ U2 p := by
    apply (mem_second_center_coordinates p _).mpr
    constructor
    · change p ∣ (k : ZMod (p ^ 2)).val
      rw [hval]
      use y.2.toAdd.val
    · intro i hi
      change (if i = j then y.1.toAdd else 0) = 0
      have hne : i ≠ j := by
        intro he
        subst i
        exact (Nat.lt_irrefl _) hi
      rw [ite_eq_right hne]
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    exact ite_eq_left rfl
  · apply Multiplicative.toAdd.injective
    change (((k : ZMod (p ^ 2)).val / p : ℕ) : ZMod p) = y.2.toAdd
    rw [hval]
    change ((p * y.2.toAdd.val / p : ℕ) : ZMod p) = y.2.toAdd
    rw [Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ZMod.natCast_zmod_val]

theorem upper_quotient :
    Nonempty (((U2 p).map (QuotientGroup.mk' (Subgroup.center (Family p)))) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  let q := QuotientGroup.mk' (Subgroup.center (Family p))
  let q2 := q.comp (U2 p).subtype
  have hRange : q2.range = (U2 p).map q := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hKer : q2.ker = (upperCoords p).ker := by
    ext x
    obtain ⟨hk, hv⟩ := (mem_second_center_coordinates p x.val).mp x.property
    change (x.val : Family p ⧸ Subgroup.center (Family p)) = 1 ↔ upperCoords p x = 1
    rw [QuotientGroup.eq_one_iff, mem_center_coordinates]
    change _ ↔ (ofA _, ofA _) = ((1, 1) : Multiplicative (ZMod p) × Multiplicative (ZMod p))
    rw [Prod.mk.injEq]
    change _ ↔ x.val.left.toAdd (penult p) = 0 ∧ (((x.val.right.toAdd.val / p : ℕ) : ZMod p) = 0)
    rw [highDigit_eq_zero p _ hk]
    constructor
    · rintro ⟨hr, hl⟩
      refine ⟨hl _ ?_, ?_⟩
      · change p - 1 < p
        have := prime_ge_two p
        omega
      · exact congrArg Multiplicative.toAdd hr
    · rintro ⟨hpv, hr⟩
      refine ⟨Multiplicative.toAdd.injective hr, ?_⟩
      intro i hi
      by_cases he : i.val = p - 1
      · have hidx : i = penult p := Fin.ext he
        simpa [hidx] using hpv
      · exact hv _ (by omega)
  exact ⟨(MulEquiv.subgroupCongr hRange.symm).trans
    ((QuotientGroup.quotientKerEquivRange q2).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hKer).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ (upperCoords_surjective p))))⟩

theorem shift_pow_prime_ker_iff (v : Coordinates p) :
    (J ^ p) v = 0 ↔ v 0 = 0 := by
  constructor
  · intro h
    let i := Fin.last p
    have he := congrFun h i
    change (J ^ p) v i = 0 at he
    rw [jordanShift_pow_apply, dite_eq_left (show p ≤ i.val from le_rfl)] at he
    have hj : (⟨i.val - p, by have := i.isLt; omega⟩ : Fin (p + 1)) = 0 := by
      apply Fin.ext
      change p - p = 0
      exact Nat.sub_self p
    rwa [hj] at he
  · intro h
    funext i
    change (J ^ p) v i = 0
    rw [jordanShift_pow_apply]
    split
    · rename_i hi
      have he : (⟨i.val - p, by omega⟩ : Fin (p + 1)) = 0 := by
        apply Fin.ext
        change i.val - p = 0
        omega
      simpa [he] using h
    · rfl

theorem cyclicAction_fixes_first_zero_of_dvd (a : Multiplicative (ZMod (p ^ 2)))
    (v : Coordinates p) (ha : p ∣ a.toAdd.val) (hv : v 0 = 0) :
    cyclicAction p a (ofA v) = ofA v := by
  apply Multiplicative.toAdd.injective
  rw [cyclicAction_apply_val]
  obtain ⟨k, hk⟩ := ha
  rw [hk, pow_mul, unipotent_pow_prime]
  clear hk
  have hfix := (shift_pow_prime_ker_iff p v).2 hv
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change v + (J ^ p) v = v
    rw [hfix, add_zero]

theorem cyclicAction_mul_p_fixes_iff (v : Coordinates p) :
    cyclicAction p (ofA (p : ZMod (p ^ 2))) (ofA v) = ofA v ↔ v 0 = 0 := by
  rw [cyclicAction_natCast]
  constructor
  · intro h
    have he := congrArg Multiplicative.toAdd h
    rw [shiftAut_pow_apply, unipotent_pow_prime] at he
    change v + (J ^ p) v = v at he
    exact (shift_pow_prime_ker_iff p v).1 (add_left_cancel (he.trans (add_zero _).symm))
  · intro h
    apply Multiplicative.toAdd.injective
    rw [shiftAut_pow_apply, unipotent_pow_prime]
    change v + (J ^ p) v = v
    rw [(shift_pow_prime_ker_iff p v).2 h, add_zero]

def third : Fin (p + 1) := ⟨2, by have := prime_ge_two p; omega⟩

theorem shift_apply_third (v : Coordinates p) : J v (third p) = v (second p) := by
  rw [shift_apply, dite_eq_left (show 1 ≤ (third p).val by change 1 ≤ (2 : ℕ); decide)]
  rfl

theorem cyclicAction_apply_third_of_first_zero (a : Multiplicative (ZMod (p ^ 2)))
    (v : Coordinates p) (hv : v 0 = 0) :
    (cyclicAction p a (ofA v)).toAdd (third p) =
      v (third p) + (a.toAdd.val : ZMod p) * v (second p) := by
  rw [cyclicAction_apply_val]
  have hfirst (n : ℕ) : (T ^ n) v 0 = 0 := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (T ^ n) v 0 + J ((T ^ n) v) 0 = _
      rw [shift_apply_zero, add_zero, ih]
  have hsecond (n : ℕ) : (T ^ n) v (second p) = v (second p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (T ^ n) v (second p) + J ((T ^ n) v) (second p) = _
      rw [shift_apply_second, hfirst, add_zero, ih]
  generalize a.toAdd.val = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (T ^ k) v (third p) + J ((T ^ k) v) (third p) =
      v (third p) + ((k + 1 : ℕ) : ZMod p) * v (second p)
    rw [shift_apply_third, hsecond, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem dvd_of_cyclicAction_fixes_first_zero (a : Multiplicative (ZMod (p ^ 2)))
    (v : Coordinates p) (hv : v 0 = 0) (hv' : v (second p) ≠ 0)
    (he : cyclicAction p a (ofA v) = ofA v) : p ∣ a.toAdd.val := by
  have hc := congrArg (fun w : Multiplicative (Coordinates p) => w.toAdd (third p)) he
  have hc' : (cyclicAction p a (ofA v)).toAdd (third p) = v (third p) := hc
  rw [cyclicAction_apply_third_of_first_zero p a v hv] at hc'
  have hz : (a.toAdd.val : ZMod p) * v (second p) = 0 :=
    add_left_cancel (hc'.trans (add_zero _).symm)
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_right hv')

end

end CenterWork
end CoclassTwo.OddPrime
