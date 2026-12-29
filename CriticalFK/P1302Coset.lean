import CriticalFK.P1302Lattice

/-! P1302: coordinates which separate the points of an integer lattice, chosen so that they contain
given independent coordinates; the Gaussian normalizer of a coset with these coordinates fixed. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302

/-- At most `finrank L` coordinates separate the points of L; given independent ones are among them. -/
theorem separating {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) {ι : Type} [Fintype ι] (J : ι → Fin d)
    (hJ : ∀ z : ι → ℤ, ∃ v ∈ L, ∀ i, v (J i) = z i) :
    ∃ I : Finset (Fin d), (∀ i, J i ∈ I) ∧ I.card ≤ Module.finrank ℤ L ∧
      ∀ v ∈ L, (∀ i ∈ I, v i = 0) → v = 0 := by
  let b := Module.finBasis ℤ L
  let r := Module.finrank ℤ L
  let u : Fin d → Fin r → ℚ := fun i a => ((b a : Fin d → ℤ) i : ℚ)
  have hrep : ∀ (v : L) i, ((v : Fin d → ℤ) i : ℚ) = ∑ a, (b.repr v a : ℚ) * u i a := by
    intro v i
    have h := congrArg (fun w : L => (w : Fin d → ℤ) i) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [← h]; push_cast; rfl
  have hJi : Function.Injective J := by
    intro i j hij
    by_contra hne
    obtain ⟨v, -, hv⟩ := hJ (Pi.single i 1)
    have h1 := hv i
    have h2 := hv j
    rw [Pi.single_eq_same] at h1
    rw [Pi.single_eq_of_ne (Ne.symm hne), ← hij, h1] at h2
    exact one_ne_zero h2
  have hind : LinearIndependent ℚ (u ∘ J) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∀ v : L, ∑ j, g j * ((v : Fin d → ℤ) (J j) : ℚ) = 0 := by
      intro v
      simp only [hrep, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have := congrFun hg a
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply] at this
      calc _ = (b.repr v a : ℚ) * ∑ j, g j * u (J j) a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [this, mul_zero]
    obtain ⟨v, hvL, hv⟩ := hJ (Pi.single i 1)
    have := h0 ⟨v, hvL⟩
    simp only [hv] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; simp [hj]
    · simp
  have hon : LinearIndepOn ℚ u (range J) := (linearIndepOn_range_iff hJi u).mpr hind
  let I₀ := hon.extend (subset_univ _)
  have hI := hon.linearIndepOn_extend (subset_univ (range J))
  refine ⟨I₀.toFinset, fun i => ?_, ?_, ?_⟩
  · rw [Set.mem_toFinset]
    exact hon.subset_extend (subset_univ _) (mem_range_self i)
  · have := LinearIndependent.fintype_card_le_finrank hI
    simpa [Set.toFinset_card, r] using this
  · intro v hv h0
    have hall : ∀ i, ∑ a, (b.repr ⟨v,hv⟩ a : ℚ) * u i a = 0 := by
      let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := ∑ a, (b.repr ⟨v,hv⟩ a : ℚ) • LinearMap.proj a
      have hφ : ∀ w, φ w = ∑ a, (b.repr ⟨v,hv⟩ a : ℚ) * w a := fun w => by simp [φ]
      intro i
      have hs : u i ∈ Submodule.span ℚ (u '' I₀) := by
        rw [hon.span_image_extend_eq_span_image (subset_univ _)]
        exact Submodule.subset_span ⟨i, mem_univ _, rfl⟩
      have hle : Submodule.span ℚ (u '' I₀) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        change φ (u j) = 0
        rw [hφ, ← hrep ⟨v,hv⟩ j]
        exact_mod_cast h0 j (Set.mem_toFinset.mpr hj)
      rw [← hφ]
      exact hle hs
    funext i
    have := hrep ⟨v,hv⟩ i
    rw [hall i] at this
    exact_mod_cast this

theorem fixed_injective {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} {ι : Type}
    {J : ι → Fin d} (hJ : ∀ z : ι → ℤ, ∃ v ∈ L, ∀ i, v (J i) = z i) : Function.Injective J := by
  intro i j hij
  by_contra hne
  obtain ⟨v, -, hv⟩ := hJ (Pi.single i 1)
  have h1 := hv i
  have h2 := hv j
  rw [Pi.single_eq_same] at h1
  rw [Pi.single_eq_of_ne (Ne.symm hne), ← hij, h1] at h2
  exact one_ne_zero h2

/-- The coordinates which remain after J is fixed. -/
theorem free_coordinates {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) {ι : Type} [Fintype ι]
    (J : ι → Fin d) (hJ : ∀ z : ι → ℤ, ∃ v ∈ L, ∀ i, v (J i) = z i) :
    ∃ (n : ℕ) (e : Fin n → Fin d), n + Fintype.card ι ≤ Module.finrank ℤ L ∧
      Function.Injective e ∧
      ∀ v ∈ L, (∀ i, v (J i) = 0) → (∀ a, v (e a) = 0) → v = 0 := by
  obtain ⟨I, hJI, hcard, hsep⟩ := separating L J hJ
  have h1 : (Finset.univ.image J).card = Fintype.card ι :=
    Finset.card_image_of_injective _ (fixed_injective hJ)
  have hs : Finset.univ.image J ⊆ I := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hJI i
  have h2 := Finset.card_sdiff_add_card_eq_card hs
  refine ⟨(I \ Finset.univ.image J).card, fun a => ((I \ Finset.univ.image J).equivFin.symm a).1,
    by omega, fun a a' h => (Finset.equivFin _).symm.injective (Subtype.ext h), ?_⟩
  intro v hv hvJ hve
  refine hsep v hv fun i hi => ?_
  by_cases hi' : i ∈ Finset.univ.image J
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi'
    exact hvJ j
  · have := hve ((I \ Finset.univ.image J).equivFin ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi'⟩⟩)
    simpa only [Equiv.symm_apply_apply] using this

/-- One Gaussian factor of mean 0. -/
def gaussFactor (P : ℝ) (n : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2))

theorem gaussFactor_le_one (P : ℝ) (n : ℤ) : gaussFactor P n ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((n : ℝ)/P)]))

theorem weight_le_factors {d n : ℕ} (P : ℝ) (e : Fin n → Fin d) (he : Function.Injective e)
    (o : Fin d → ℤ) : S13.gaussianWeight P 1 0 o ≤ ∏ a, gaussFactor P (o (e a)) := by
  have h1 : S13.gaussianWeight P 1 0 o = ∏ i, gaussFactor P (o i) := by
    rw [P309.gaussianWeight_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [gaussFactor]
  have h2 : ∏ a, gaussFactor P (o (e a)) = ∏ i ∈ Finset.univ.image e, gaussFactor P (o i) :=
    (Finset.prod_image (f := fun i => gaussFactor P (o i)) fun a _ a' _ h => he h).symm
  rw [h1, h2]
  exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
    fun i _ _ => gaussFactor_le_one P _

theorem factors_total {P : ℝ} (hP : 1 ≤ P) (n : ℕ) :
    ∑' w : Fin n → ℤ, ∏ a, gaussFactor P (w a) ≤ ENNReal.ofReal (8 * P) ^ n := by
  rw [P309.tsum_fin_prod n fun _ => gaussFactor P, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact pow_le_pow_left' (gauss_sum_le hP) n

theorem fiber_total {d : ℕ} (F : Set (Fin d → ℤ)) (P : ℝ) :
    S13.atomicLaw (S13.fiberMass F P 1 0) univ = ∑' o : F, S13.gaussianWeight P 1 0 o.1 := by
  rw [P309.atomicLaw_univ, tsum_subtype F (S13.gaussianWeight P 1 0)]
  refine tsum_congr fun o => ?_
  simp only [S13.fiberMass, Set.indicator_apply]

/-- Normalizer of the Gaussian on a coset on which the coordinates J are fixed. -/
theorem coset_total_le {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) {ι : Type} [Fintype ι]
    (J : ι → Fin d) (hJ : ∀ z : ι → ℤ, ∃ v ∈ L, ∀ i, v (J i) = z i) {P : ℝ} (hP : 1 ≤ P)
    (F : Set (Fin d → ℤ)) (hF : ∀ o ∈ F, ∀ o' ∈ F, o - o' ∈ L ∧ ∀ i, o (J i) = o' (J i)) :
    Fintype.card ι ≤ Module.finrank ℤ L ∧ S13.atomicLaw (S13.fiberMass F P 1 0) univ ≤
      ENNReal.ofReal (8 * P) ^ (Module.finrank ℤ L - Fintype.card ι) := by
  obtain ⟨n, e, hn, he, hsep⟩ := free_coordinates L J hJ
  refine ⟨by omega, ?_⟩
  have hinj : Function.Injective fun (o : F) (a : Fin n) => o.1 (e a) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := hF o o.2 o' o'.2
    refine Subtype.ext (sub_eq_zero.mp (hsep _ h1 (fun i => ?_) fun a => ?_))
    · rw [Pi.sub_apply, h2 i, sub_self]
    · exact sub_eq_zero.mpr (congrFun h a)
  have h1P : 1 ≤ ENNReal.ofReal (8 * P) := by
    rw [ENNReal.one_le_ofReal]; linarith
  rw [fiber_total]
  calc _ ≤ ∑' o : F, ∏ a, gaussFactor P (o.1 (e a)) :=
        ENNReal.tsum_le_tsum fun o => weight_le_factors P e he o
    _ ≤ ∑' w : Fin n → ℤ, ∏ a, gaussFactor P (w a) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun w => ∏ a, gaussFactor P (w a)
    _ ≤ ENNReal.ofReal (8 * P) ^ n := factors_total hP n
    _ ≤ _ := pow_le_pow_right₀ h1P (by omega)

end CriticalFK.P1302
