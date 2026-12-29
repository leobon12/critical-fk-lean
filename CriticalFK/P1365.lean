import CriticalFK.P1316Plan

/-! P1365: multiplication of scalar conditional character identities. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1365
open P1208 P1316

variable {Ω : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A version of the conditional probability which is recorded and bounded everywhere. -/
theorem exists_ver [IsProbabilityMeasure P] (E : Set Ω) :
    ∃ q : Ω → ℂ, StronglyMeasurable[J] q ∧ (∀ ω, ‖q ω‖ ≤ 1) ∧
      P[E.indicator (fun _ => (1 : ℂ)) | J] =ᵐ[P] q := by
  have hb : ∀ ω, ‖E.indicator (fun _ => (1 : ℂ)) ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E <;> simp [hω]
  have h0 : StronglyMeasurable[J] (P[E.indicator (fun _ => (1 : ℂ)) | J]) :=
    stronglyMeasurable_condExp
  have hs : MeasurableSet[J] {ω | ‖(P[E.indicator (fun _ => (1 : ℂ)) | J]) ω‖ ≤ 1} :=
    h0.norm.measurable measurableSet_Iic
  refine ⟨_, h0.indicator hs, fun ω => ?_, ?_⟩
  · by_cases h : ω ∈ {ω | ‖(P[E.indicator (fun _ => (1 : ℂ)) | J]) ω‖ ≤ 1}
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_notMem h]; simp
  · filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := J) (ae_of_all P hb)] with ω hω
    exact (indicator_of_mem (s := {ω | ‖(P[E.indicator (fun _ => (1 : ℂ)) | J]) ω‖ ≤ 1})
      hω _).symm

/-- The character identity of `univ` holds against every bounded recorded factor. -/
theorem chars_pull [IsProbabilityMeasure P] (hJ : J ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {c : ℝ → ℂ} (hu : ScalarChars J P X c univ) {Y : Ω → ℂ} (hY : StronglyMeasurable[J] Y)
    (hb : ∀ ω, ‖Y ω‖ ≤ 1) (t : ℝ) :
    ∫ ω, Y ω * cis (t * X ω) ∂P = c t * ∫ ω, Y ω ∂P := by
  have hc : Integrable (fun ω => cis (t * X ω)) P := P1155.cis_int (hX.const_mul t)
  have hYi : Integrable Y P :=
    Integrable.of_bound (hY.mono hJ).aestronglyMeasurable 1 (ae_of_all _ hb)
  have h := P1155.pull hJ (Z := fun ω => cis (t * X ω) - c t) (hc.sub (integrable_const _))
    (fun B hB => by
      have h1 := hu B hB t
      simp only [indicator_univ, one_mul] at h1
      rw [integral_sub hc.integrableOn (integrable_const _).integrableOn, h1,
        ← integral_const_mul]
      simp) hY hb
  have i1 : Integrable (fun ω => Y ω * cis (t * X ω)) P :=
    P1155.mul_cis_int hYi (hX.const_mul t)
  have i2 : Integrable (fun ω => c t * Y ω) P := hYi.const_mul _
  rw [← sub_eq_zero, ← integral_const_mul, ← integral_sub i1 i2, ← h]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- The variable `X` gives no information on `E` beyond the record `J`. -/
theorem condExp_drop [IsProbabilityMeasure P] (hJ : J ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {c : ℝ → ℂ} (hu : ScalarChars J P X c univ) {E : Set Ω} (hE : MeasurableSet E)
    (he : ScalarChars J P X c E) {q : Ω → ℂ} (hq : StronglyMeasurable[J] q)
    (hb : ∀ ω, ‖q ω‖ ≤ 1) (hqe : P[E.indicator (fun _ => (1 : ℂ)) | J] =ᵐ[P] q) :
    P[E.indicator (fun _ => (1 : ℂ)) | J ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P] q := by
  have hS : J ⊔ MeasurableSpace.comap X inferInstance ≤ mΩ := sup_le hJ hX.comap_le
  have hi : Integrable (E.indicator fun _ => (1 : ℂ)) P := (integrable_const _).indicator hE
  have hqi : Integrable q P :=
    Integrable.of_bound (hq.mono hJ).aestronglyMeasurable 1 (ae_of_all _ hb)
  have hz := zero_sup (M := P) hJ hX.comap_le (hi.sub hqi) (fun B C hB hC => ?_)
  · symm
    have hqS : StronglyMeasurable[J ⊔ MeasurableSpace.comap X inferInstance] q :=
      hq.mono le_sup_left
    refine ae_eq_condExp_of_forall_setIntegral_eq hS hi (fun _ _ _ => hqi.integrableOn)
      (fun s hs _ => ?_) hqS.aestronglyMeasurable
    have h1 := hz s hs
    simp only [Pi.sub_apply] at h1
    rw [integral_sub hi.integrableOn hqi.integrableOn, sub_eq_zero] at h1
    exact h1.symm
  · have hBm := hJ _ hB
    have hCm := hX.comap_le _ hC
    have hk := kill_one hX ((hi.sub hqi).indicator hBm) (fun s => ?_) hC
    · rwa [setIntegral_indicator hBm, inter_comm C B] at hk
    · have hs := hX.const_mul s
      have hYb : ∀ ω, ‖B.indicator q ω‖ ≤ 1 := fun ω => by
        by_cases hω : ω ∈ B
        · rw [indicator_of_mem hω]; exact hb ω
        · rw [indicator_of_notMem hω]; simp
      have h1 := chars_pull hJ hX hu (hq.indicator hB) hYb s
      have h2 : ∫ ω, B.indicator q ω ∂P = ∫ ω in B, E.indicator (fun _ => (1 : ℂ)) ω ∂P := by
        rw [integral_indicator hBm, ← setIntegral_condExp hJ hi hB]
        exact (setIntegral_congr_ae hBm (hqe.mono fun ω h _ => h)).symm
      have h3 := he B hB s
      rw [← integral_indicator hBm] at h3
      rw [h2, ← h3, ← sub_eq_zero, ← integral_sub (P1155.mul_cis_int (hqi.indicator hBm) hs)
        ((P1155.mul_cis_int hi hs).indicator hBm)] at h1
      rw [← neg_eq_zero, ← integral_neg, ← h1]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω, Pi.sub_apply]; ring
      · simp only [indicator_of_notMem hω]; ring

/-- **Scalar multiplication.** -/
theorem Gap1_of : CriticalFK.P1316.Gap1 := by
  intro Ω J mΩ P hP X c E F hJ hX hE hF hu he hf hci B hB t
  obtain ⟨q₁, m₁, b₁, e₁⟩ := exists_ver (P := P) (J := J) E
  obtain ⟨q₂, m₂, b₂, e₂⟩ := exists_ver (P := P) (J := J) F
  have d₁ := condExp_drop hJ hX hu hE he m₁ b₁ e₁
  have d₂ := condExp_drop hJ hX hu hF hf m₂ b₂ e₂
  have hS : J ⊔ MeasurableSpace.comap X inferInstance ≤ mΩ := sup_le hJ hX.comap_le
  have hBm := hJ _ hB
  have hEF := hE.inter hF
  have hi : Integrable ((E ∩ F).indicator fun _ => (1 : ℂ)) P :=
    (integrable_const _).indicator hEF
  have hce : P[(E ∩ F).indicator (fun _ => (1 : ℂ)) |
      J ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => q₁ ω * q₂ ω := by
    filter_upwards [condExp_ind (𝒮 := J ⊔ MeasurableSpace.comap X inferInstance) hEF,
      condExp_ind (𝒮 := J ⊔ MeasurableSpace.comap X inferInstance) hE,
      condExp_ind (𝒮 := J ⊔ MeasurableSpace.comap X inferInstance) hF, hci, d₁, d₂]
      with ω a a₁ a₂ h h₁ h₂
    rw [a, h, Pi.mul_apply, Complex.ofReal_mul, ← a₁, ← a₂, h₁, h₂]
  -- integrals against bounded factors of the larger record
  have key : ∀ Y : Ω → ℂ, StronglyMeasurable[J ⊔ MeasurableSpace.comap X inferInstance] Y →
      (∀ ω, ‖Y ω‖ ≤ 1) → ∫ ω in B, (E ∩ F).indicator (fun _ => (1 : ℂ)) ω * Y ω ∂P =
        ∫ ω, B.indicator (fun ω => q₁ ω * q₂ ω) ω * Y ω ∂P := fun Y hY hYb => by
    have hBS : MeasurableSet[J ⊔ MeasurableSpace.comap X inferInstance] B :=
      (le_sup_left : J ≤ _) _ hB
    have h := int_condExp hS hi (hY.indicator hBS) fun ω => by
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω]; exact hYb ω
      · rw [indicator_of_notMem hω]; simp
    rw [← integral_indicator hBm]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      (h.trans (integral_congr_ae ?_))
    · by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω]; ring
      · simp only [indicator_of_notMem hω]; ring
    · filter_upwards [hce] with ω h
      rw [h]
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω]; ring
      · simp only [indicator_of_notMem hω]; ring
  have hXS : Measurable[J ⊔ MeasurableSpace.comap X inferInstance] X :=
    (comap_measurable X).mono le_sup_right le_rfl
  have k1 := key (fun ω => cis (t * X ω))
    (P1155.cis_meas.comp (hXS.const_mul t)).stronglyMeasurable
    fun ω => (P1155.cis_norm _).le
  have k2 := key (fun _ => 1) stronglyMeasurable_const fun _ => by simp
  simp only [mul_one] at k2
  rw [k1, k2]
  refine chars_pull hJ hX hu ((m₁.mul m₂).indicator hB) (fun ω => ?_) t
  by_cases hω : ω ∈ B
  · rw [indicator_of_mem hω, Pi.mul_apply, norm_mul]
    nlinarith [b₁ ω, b₂ ω, norm_nonneg (q₁ ω), norm_nonneg (q₂ ω)]
  · rw [indicator_of_notMem hω]; simp

#print axioms Gap1_of

end CriticalFK.P1365
