module
public import PowerWork
public import SeriesWork
public import CenterWork
public section

open scoped commutatorElement
namespace CoclassTwo.OddPrime
theorem commutator_and_powers_le_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hpGroup : IsPGroup p G) :
    commutator G ⊔ Subgroup.closure (Set.range fun g : G => g ^ p) ≤ frattini G := by
  rw [frattini, Order.radical, le_iInf_iff]
  intro H
  rw [le_iInf_iff]
  intro hH
  let _ : Group.IsNilpotent G := hpGroup.isNilpotent
  let _ : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    Group.normalizerCondition_of_isNilpotent hH
  let q := QuotientGroup.mk' H
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective H
  have hker : q.ker = H := QuotientGroup.ker_mk' H
  have hall (L : Subgroup (G ⧸ H)) : L = ⊥ ∨ L = ⊤ := by
    have hle : H ≤ L.comap q := by
      simpa only [hker] using MonoidHom.ker_le_comap q L
    rcases eq_or_lt_of_le hle with he | hlt
    · left
      apply Subgroup.comap_injective hsurj
      simpa only [MonoidHom.comap_bot, hker] using he.symm
    · right
      apply Subgroup.comap_injective hsurj
      simpa only [Subgroup.comap_top] using hH.2 _ hlt
  let _ : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH.1
  let _ : IsSimpleGroup (G ⧸ H) := ⟨fun L _ => hall L⟩
  have hpQ : IsPGroup p (G ⧸ H) := hpGroup.to_quotient H
  let _ : IsMulCommutative (G ⧸ H) := by
    have hcen : Subgroup.center (G ⧸ H) = ⊤ :=
      (hall _).resolve_left (ne_of_gt hpQ.bot_lt_center)
    exact Subgroup.center_eq_top_iff.mp hcen
  have hprime : (Nat.card (G ⧸ H)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  have hcard : Nat.card (G ⧸ H) = p := by
    rcases hpQ.card_eq_or_dvd with he | hd
    · exact False.elim (hprime.ne_one he)
    · exact (Nat.dvd_prime hprime |>.mp hd).resolve_left (Fact.out : p.Prime).ne_one |>.symm
  apply sup_le
  · exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  · rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    have hg : g ^ p ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_pow, ← hcard]
      exact pow_card_eq_one'
    change g ^ p ∈ H
    simpa only [hker] using hg

noncomputable def firstCoordHom (p : ℕ) [Fact p.Prime] : Family p →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (g.left.toAdd 0)
  map_one' := rfl
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change g.left.toAdd 0 + (cyclicAction p g.right h.left).toAdd 0 =
      g.left.toAdd 0 + h.left.toAdd 0
    have he := CenterWork.cyclicAction_apply_first p g.right h.left.toAdd
    change (cyclicAction p g.right h.left).toAdd 0 = _ at he
    rw [he]

theorem firstCoordHom_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (firstCoordHom p) := by
  intro x
  exact ⟨vectorIn p (fun _ => x.toAdd), rfl⟩

def rightMod (p : ℕ) : Multiplicative (ZMod (p ^ 2)) →* Multiplicative (ZMod p) :=
  (ZMod.castHom (show p ∣ p ^ 2 from dvd_pow_self _ (by decide)) (ZMod p)).toAddMonoidHom.toMultiplicative

noncomputable def rightCoordHom (p : ℕ) [Fact p.Prime] : Family p →* Multiplicative (ZMod p) :=
  (rightMod p).comp SemidirectProduct.rightHom

theorem rightCoordHom_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (rightCoordHom p) := by
  have hs : Function.Surjective (rightMod p) :=
    ZMod.castHom_surjective (show p ∣ p ^ 2 from dvd_pow_self _ (by decide))
  exact hs.comp SemidirectProduct.rightHom_surjective

theorem rightMod_eq_one_iff (p : ℕ) [Fact p.Prime] (c : Multiplicative (ZMod (p ^ 2))) :
    rightMod p c = 1 ↔ p ∣ c.toAdd.val := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have h : (Multiplicative.ofAdd (c.toAdd.val : ZMod (p ^ 2))) = c :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val c.toAdd)
  have hval : (rightMod p c).toAdd = (c.toAdd.val : ZMod p) := by
    conv_lhs => rw [← h]
    change ZMod.castHom (show p ∣ p ^ 2 from dvd_pow_self _ (by decide)) (ZMod p) (c.toAdd.val : ZMod (p ^ 2)) = _
    exact map_natCast _ _
  rw [← (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p).injective.eq_iff]
  change (rightMod p c).toAdd = 0 ↔ _
  rw [hval, CharP.cast_eq_zero_iff (ZMod p) p]

private theorem frattini_le_cyclic_ker {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (f : G →* Multiplicative (ZMod p)) (hf : Function.Surjective f) : frattini G ≤ f.ker := by
  let _ : IsSimpleGroup (Multiplicative (ZMod p)) := isSimpleGroup_of_prime_card (p := p) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have h' := frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective hf
    (isCoatom_bot : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod p)))))
  simpa only [MonoidHom.comap_bot] using h'

theorem shift_image_first (p : ℕ) [Fact p.Prime] (v : Coordinates p) :
    (∃ w : Coordinates p, shift p w = v) ↔ v 0 = 0 := by
  rw [← pow_one (shift p), shift_range_coords]
  constructor
  · intro h
    exact h 0 (by change (0 : ℕ) < 1; decide)
  · intro hv i hi
    have he : i = (0 : Fin (p + 1)) := by
      apply Fin.ext
      change i.val = 0
      omega
    simpa [he] using hv

theorem witness_eq_a_pow (p : ℕ) [Fact p.Prime] : witness p = a p ^ p := by
  unfold a witness
  rw [← map_pow]
  congr 1
  change (p : ZMod (p ^ 2)) = p • (1 : ZMod (p ^ 2))
  exact (Nat.smul_one_eq_cast p).symm

theorem frattini_exact_family (p : ℕ) [Fact p.Prime] (g : Family p) :
    g ∈ frattini (Family p) ↔ g.left.toAdd 0 = 0 ∧ p ∣ g.right.toAdd.val := by
  constructor
  · intro hg
    refine ⟨frattini_le_cyclic_ker _ (firstCoordHom_surjective p) hg, ?_⟩
    exact (rightMod_eq_one_iff p g.right).mp
      (frattini_le_cyclic_ker _ (rightCoordHom_surjective p) hg)
  · rintro ⟨hl, hr⟩
    let _ : Finite (Family p) := family_finite p
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
    have hlo := commutator_and_powers_le_frattini (family_isPGroup p)
    obtain ⟨v, hv⟩ := (shift_image_first p g.left.toAdd).mpr hl
    obtain ⟨j, hj⟩ := hr
    have h1 : SemidirectProduct.inl (φ := cyclicAction p) g.left ∈ frattini (Family p) := by
      apply (le_sup_left.trans hlo)
      rw [family_commutator_eq_shiftImage, mem_shiftImage_iff]
      exact ⟨v, by simpa [vectorIn] using congrArg (fun w => vectorIn p w) hv⟩
    have h2 : witness p ∈ frattini (Family p) := by
      apply le_sup_right.trans hlo
      rw [witness_eq_a_pow]
      exact Subgroup.subset_closure ⟨a p, rfl⟩
    have hright : SemidirectProduct.inr (φ := cyclicAction p) g.right = witness p ^ j := by
      rw [witness, ← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      change g.right.toAdd = j • (p : ZMod (p ^ 2))
      rw [← ZMod.natCast_zmod_val g.right.toAdd, hj, Nat.cast_mul, nsmul_eq_mul, mul_comm]
    rw [← SemidirectProduct.inl_left_mul_inr_right g, hright]
    exact (frattini (Family p)).mul_mem h1 ((frattini (Family p)).pow_mem h2 j)

theorem not_powerful_family (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ¬ commutator (Family p) ≤ Subgroup.closure (Set.range fun g : Family p => g ^ p) := by
  intro h
  have hpow : Subgroup.closure (Set.range fun g : Family p => g ^ p) ≤ vectorTail p 2 :=
    (Subgroup.closure_le (vectorTail p 2)).mpr (by rintro _ ⟨g, rfl⟩; exact pth_pow_mem_tail_two p hp g)
  let g := vectorIn p (shift p (basisVec p 0))
  have hg : g ∈ commutator (Family p) := by
    rw [family_commutator_eq_shiftImage, mem_shiftImage_iff]
    exact ⟨basisVec p 0, by simp [g]⟩
  obtain ⟨v, hv⟩ : g.left.toAdd ∈ LinearMap.range (shift p ^ 2) := hpow (h hg)
  have hv' := congrFun hv (CenterWork.second p)
  change (shift p ^ 2) v (CenterWork.second p) =
    shift p (basisVec p 0) (CenterWork.second p) at hv'
  rw [shift_pow_apply_zero_first _ _ _ (by change (1 : ℕ) < 2; decide), CenterWork.shift_apply_second] at hv'
  simp [basisVec] at hv'

theorem frattini_mul_comm (p : ℕ) [Fact p.Prime] (x y : Family p)
    (hx : x ∈ frattini (Family p)) (hy : y ∈ frattini (Family p)) : x * y = y * x := by
  obtain ⟨hx0, hxp⟩ := (frattini_exact_family p x).mp hx
  obtain ⟨hy0, hyp⟩ := (frattini_exact_family p y).mp hy
  have hleft : cyclicAction p x.right y.left = y.left :=
    CenterWork.cyclicAction_fixes_first_zero_of_dvd p x.right y.left.toAdd hxp hy0
  have hright : cyclicAction p y.right x.left = x.left :=
    CenterWork.cyclicAction_fixes_first_zero_of_dvd p y.right x.left.toAdd hyp hx0
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, hleft, hright, mul_comm]
  · simp only [SemidirectProduct.mul_right, mul_comm]

theorem frattini_centralizer_family (p : ℕ) [Fact p.Prime] :
    Subgroup.centralizer
      (((Subgroup.center (frattini (Family p))).map (frattini (Family p)).subtype :
        Subgroup (Family p)) : Set (Family p)) = frattini (Family p) := by
  let F := frattini (Family p)
  have hf : (Subgroup.center F).map F.subtype = F := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      refine ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
      intro y
      apply Subtype.ext
      exact frattini_mul_comm p y.val x y.property hx
  change Subgroup.centralizer (((Subgroup.center F).map F.subtype : Subgroup (Family p)) :
    Set (Family p)) = F
  rw [hf]
  ext g
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    apply (frattini_exact_family p g).mpr
    have hw : witness p ∈ F := by
      let _ : Finite (Family p) := family_finite p
      apply le_sup_right.trans (commutator_and_powers_le_frattini (family_isPGroup p))
      rw [witness_eq_a_pow]
      exact Subgroup.subset_closure ⟨a p, rfl⟩
    have hew := congrArg (fun x : Family p => x.left) (h _ hw)
    have hact : cyclicAction p (Multiplicative.ofAdd (p : ZMod (p ^ 2))) g.left = g.left := by
      simpa [witness] using hew
    have hfirst : g.left.toAdd 0 = 0 := by
      have he : cyclicAction p (Multiplicative.ofAdd (p : ZMod (p ^ 2)))
          (Multiplicative.ofAdd g.left.toAdd) = Multiplicative.ofAdd g.left.toAdd := hact
      exact (CenterWork.cyclicAction_mul_p_fixes_iff p g.left.toAdd).mp he
    let v := basisVec p (CenterWork.second p)
    have hv0 : v 0 = 0 := by
      have hne : (0 : Fin (p + 1)) ≠ CenterWork.second p := by
        intro he
        have hn := congrArg Fin.val he
        change 0 = 1 at hn
        omega
      simp [v, basisVec, hne]
    have hv1 : v (CenterWork.second p) = 1 := by simp [v, basisVec]
    have hv : vectorIn p v ∈ F := by
      apply (frattini_exact_family p (vectorIn p v)).mpr
      exact ⟨hv0, by change p ∣ (0 : ZMod (p ^ 2)).val; simp⟩
    have hev := congrArg (fun x : Family p => x.left) (h _ hv)
    have hfix : cyclicAction p g.right (Multiplicative.ofAdd v) = Multiplicative.ofAdd v := by
      have hh : Multiplicative.ofAdd v * g.left =
          g.left * cyclicAction p g.right (Multiplicative.ofAdd v) := by
        simpa [vectorIn] using hev
      rw [mul_comm (Multiplicative.ofAdd v) g.left] at hh
      exact (mul_left_cancel hh).symm
    exact ⟨hfirst, CenterWork.dvd_of_cyclicAction_fixes_first_zero p g.right v
      hv0 (by rw [hv1]; exact one_ne_zero) hfix⟩
  · intro hg x hx
    exact frattini_mul_comm p x g hx hg

end CoclassTwo.OddPrime
