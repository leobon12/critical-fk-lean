import CriticalFK.P1208Mean

/-! P1208: fresh directions give a full record with a harmonic mean. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

theorem kernel_mean_sub {Ω : Type} {𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒦 : 𝒦 ≤ mΩ) {K : Ω → PlaneField} (hK : Measurable K) {G : Set Ω}
    (hG : MeasurableSet[𝒦] G) {m v : PlaneTest → Ω → ℝ} (hm : ∀ φ, Measurable[𝒦] (m φ))
    (hv : ∀ φ, Measurable[𝒦] (v φ)) (hv0 : ∀ φ x, 0 ≤ v φ x)
    (hc : ∀ (φ : PlaneTest) (a : ℝ) (A : Set Ω), MeasurableSet[𝒦] A → A ⊆ G →
      ∫ ω in A, cis (a * K ω φ) ∂P = ∫ ω in A, charGaussian (a * m φ ω) (a ^ 2 * v φ ω) ∂P) :
    ∃ g : Ω → PlaneField, Measurable[𝒦] g ∧ ∀ φ, ∀ᵐ ω ∂P, ω ∈ G → g ω φ = m φ ω :=
  @kernel_mean Ω Ω mΩ 𝒦 P _ K id G hK h𝒦 hG m v hm hv hv0 hc

theorem recd_le {Ω : Type} {𝒥 : MeasurableSpace Ω} {K : Ω → PlaneField} {W : Ω → Window}
    (hW : Measurable[𝒥] W) : recd 𝒥 K W ≤ 𝒥 ⊔ MeasurableSpace.comap K inferInstance := by
  refine sup_le le_sup_left (iSup_le fun φ => ?_)
  letI m : MeasurableSpace Ω := 𝒥 ⊔ MeasurableSpace.comap K inferInstance
  have hK : Measurable K := (comap_measurable K).mono le_sup_right le_rfl
  have hW' : Measurable W := hW.mono le_sup_left le_rfl
  exact (((measurable_distOn_apply φ).comp hK).sub (measurable_Dlim hK hW' φ)).comap_le

theorem measurable_rest {Ω : Type} {𝒥 : MeasurableSpace Ω} {K : Ω → PlaneField} {W : Ω → Window}
    (φ : PlaneTest) : Measurable[recd 𝒥 K W] (rest K W φ) :=
  Measurable.mono (comap_measurable _)
    ((le_iSup (fun φ => MeasurableSpace.comap (rest K W φ) inferInstance) φ).trans le_sup_right) le_rfl

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → PlaneField} {G : Set Ω} {W : Ω → Window}

theorem FreshOn.recd_le' (F : FreshOn 𝒥 P K G W) : recd 𝒥 K W ≤ mΩ :=
  (recd_le F.hW).trans (sup_le F.le F.hK.comap_le)

/-- The difference of the two characters of the part of the field in the window. -/
def ZZ (K : Ω → PlaneField) (W : Ω → Window) (G : Set Ω) (φ : PlaneTest) (a : ℝ) : Ω → ℂ :=
  G.indicator fun ω => cis (a * Dlim K W φ ω) -
    ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ)

theorem green_nonneg {V : Window} (hV : ZBAdmissible V) (φ : PlaneTest) :
    0 ≤ greenCov (points V) φ φ := by
  have h : ‖rv V φ‖ ^ 2 = greenCov (points V) φ φ := norm_rv_sq hV φ
  rw [← h]; positivity

theorem FreshOn.meas_green (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) :
    Measurable[𝒥] fun ω => greenCov (points (W ω)) φ φ := (P1208.meas_green φ).comp F.hW

theorem FreshOn.ZZ_int [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (a : ℝ) :
    Integrable (ZZ K W G φ a) P := by
  have hGm := F.le _ F.hG
  have h1 : Measurable fun ω => ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) := by
    have := (F.meas_green φ).mono F.le le_rfl
    fun_prop
  have h2 : Measurable fun ω => cis (a * Dlim K W φ ω) :=
    P1155.cis_meas.comp ((measurable_Dlim F.hK (F.hW.mono F.le le_rfl) φ).const_mul a)
  refine Integrable.of_bound ((h2.sub h1).indicator hGm).aestronglyMeasurable 2 ?_
  filter_upwards [F.adm] with ω hω
  by_cases hG : ω ∈ G
  · rw [ZZ, indicator_of_mem hG]
    refine (norm_sub_le _ _).trans ?_
    rw [P1155.cis_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (sq_nonneg a) (green_nonneg (hω hG) φ)
      linarith
    linarith
  · rw [ZZ, indicator_of_notMem hG]; simp

/-- **The part in the window is Gaussian given the record.** -/
theorem FreshOn.zero [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (a : ℝ) :
    ∀ E, MeasurableSet[recd 𝒥 K W] E → ∫ ω in E, ZZ K W G φ a ω ∂P = 0 := by
  classical
  have hGm := F.le _ F.hG
  have hrest : ∀ ψ, Measurable (rest K W ψ) := fun ψ => (measurable_rest ψ).mono F.recd_le' le_rfl
  refine zero_sup F.le (iSup_le fun ψ => (hrest ψ).comap_le) (F.ZZ_int φ a) fun b b' hb hb' => ?_
  have hbm := F.le _ hb
  let Y : (PlaneTest →₀ ℝ) → Ω → ℝ := fun f ω =>
    Finsupp.linearCombination ℝ (fun ψ => rest K W ψ ω) f
  have hYe : ∀ f ω, Y f ω = ∑ ψ : ↥f.support, f ψ.1 * (K ω ψ.1 - Dlim K W ψ.1 ω) := fun f ω => by
    show Finsupp.linearCombination ℝ _ f = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_coe_sort f.support fun ψ => f ψ • rest K W ψ ω]
    rfl
  have hY : ∀ f, Measurable (Y f) := fun f => by
    have : Y f = fun ω => ∑ ψ : ↥f.support, f ψ.1 * rest K W ψ.1 ω := funext (hYe f)
    rw [this]
    exact Finset.measurable_sum _ fun ψ _ => (hrest ψ.1).const_mul _
  have hk := P1155.kill (P := P) hY (fun s t => ⟨∑ i ∈ s, t i • i, fun ω => by
      show Finsupp.linearCombination ℝ _ _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl⟩)
    (Z := b.indicator (ZZ K W G φ a)) ((F.ZZ_int φ a).indicator hbm) (fun f => ?_) (B := b') ?_
  · have hb'm : MeasurableSet b' := (iSup_le fun ψ => (hrest ψ).comap_le) _ hb'
    rw [setIntegral_indicator hbm, inter_comm] at hk
    exact hk
  · have hl := F.limit (s := f.support) f (fun ψ => F.lim ψ) (hb.inter F.hG) inter_subset_right φ a
    have hm1 : Measurable fun ω => cis (a * Dlim K W φ ω) :=
      P1155.cis_meas.comp ((measurable_Dlim F.hK (F.hW.mono F.le le_rfl) φ).const_mul a)
    have hS : MeasurableSet (b ∩ G) := hbm.inter hGm
    have i0 : Integrable (fun ω => (b ∩ G).indicator (fun ω => cis (a * Dlim K W φ ω)) ω) P :=
      (Integrable.of_bound hm1.aestronglyMeasurable 1
        (ae_of_all _ fun _ => (P1155.cis_norm _).le)).indicator hS
    have i1 := P1155.mul_cis_int i0 (hY f)
    have iZ := P1155.mul_cis_int ((F.ZZ_int φ a).indicator hbm) (hY f)
    have e : ∀ ω, b.indicator (ZZ K W G φ a) ω * cis (Y f ω) =
        (b ∩ G).indicator (fun ω => cis (a * Dlim K W φ ω)) ω * cis (Y f ω) -
        (b ∩ G).indicator (fun ω => ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) *
          cis (Y f ω)) ω := fun ω => by
      by_cases h1 : ω ∈ b <;> by_cases h2 : ω ∈ G <;> simp [ZZ, h1, h2, sub_mul]
    have i2 : Integrable (fun ω => (b ∩ G).indicator (fun ω =>
        ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) * cis (Y f ω)) ω) P := by
      refine (i1.sub iZ).congr (ae_of_all _ fun ω => ?_)
      have h3 := e ω
      simp only [Pi.sub_apply]
      rw [h3]; ring
    simp only [e]
    rw [integral_sub i1 i2, integral_indicator hS, sub_eq_zero]
    refine Eq.trans ?_ (hl.trans ?_)
    · rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ b ∩ G
      · simp only [indicator_of_mem h, hYe]
      · simp only [indicator_of_notMem h, zero_mul]
    · simp only [hYe]
  · refine (iSup_le fun ψ => ?_ : (⨆ ψ, MeasurableSpace.comap (rest K W ψ) inferInstance) ≤ _) _ hb'
    have e : rest K W ψ = Y (Finsupp.single ψ 1) := by
      funext ω
      show _ = Finsupp.linearCombination ℝ _ _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [e]
    exact le_iSup (fun f => MeasurableSpace.comap (Y f) inferInstance) (Finsupp.single ψ 1)

/-- The characters of the field given the record. -/
theorem FreshOn.char [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (a : ℝ) {E : Set Ω}
    (hE : MeasurableSet[recd 𝒥 K W] E) (hEG : E ⊆ G) :
    ∫ ω in E, cis (a * K ω φ) ∂P =
      ∫ ω in E, charGaussian (a * rest K W φ ω) (a ^ 2 * max 0 (greenCov (points (W ω)) φ φ)) ∂P := by
  have hEm := F.recd_le' _ hE
  have hY : Measurable[recd 𝒥 K W] (E.indicator fun ω => cis (a * rest K W φ ω)) :=
    (P1155.cis_meas.comp ((measurable_rest φ).const_mul a)).indicator hE
  have hp := P1155.pull F.recd_le' (F.ZZ_int φ a) (F.zero φ a) hY.stronglyMeasurable fun ω => by
    by_cases h : ω ∈ E <;> simp [h, P1155.cis_norm]
  have hr : Measurable fun ω => cis (a * rest K W φ ω) :=
    P1155.cis_meas.comp (((measurable_rest φ).mono F.recd_le' le_rfl).const_mul a)
  have i1 : Integrable (fun ω => cis (a * K ω φ)) P :=
    P1155.cis_int (((measurable_distOn_apply φ).comp F.hK).const_mul a)
  have hg : Measurable fun ω => greenCov (points (W ω)) φ φ := (F.meas_green φ).mono F.le le_rfl
  have i2 : Integrable (fun ω => charGaussian (a * rest K W φ ω)
      (a ^ 2 * max 0 (greenCov (points (W ω)) φ φ))) P :=
    Integrable.of_bound (P201.charG_cont.measurable.comp
      ((((measurable_rest φ).mono F.recd_le' le_rfl).const_mul a).prodMk
        ((measurable_const.max hg).const_mul _))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => P201.norm_charG (mul_nonneg (sq_nonneg _) (le_max_left _ _)))
  rw [← sub_eq_zero, ← integral_sub i1.integrableOn i2.integrableOn, ← hp, ← integral_indicator hEm]
  refine integral_congr_ae ?_
  filter_upwards [F.adm] with ω hω
  by_cases h : ω ∈ E
  · have hG := hEG h
    simp only [indicator_of_mem h, ZZ, indicator_of_mem hG]
    rw [max_eq_right (green_nonneg (hω hG) φ), mul_sub, ← P1155.cis_add, ← mul_add]
    congr 1
    · unfold rest; rw [sub_add_cancel]
    · unfold charGaussian cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp only [indicator_of_notMem h, zero_mul]

/-- **A full record on the random window, with one measurable distribution as mean.** -/
theorem FreshOn.exists_mean [IsProbabilityMeasure P] (F : FreshOn 𝒥 P K G W) :
    ∃ g : Ω → PlaneField, Measurable[recd 𝒥 K W] g ∧
      (∀ φ, ∀ᵐ ω ∂P, ω ∈ G → g ω φ = rest K W φ ω) ∧
      ∀ E, MeasurableSet[recd 𝒥 K W] E → E ⊆ G → ∀ (φ : PlaneTest) (a : ℝ),
        ∫ ω in E, cis (a * K ω φ) ∂P =
          ∫ ω in E, charGaussian (a * g ω φ) (a ^ 2 * greenCov (points (W ω)) φ φ) ∂P := by
  have h𝒥 : 𝒥 ≤ recd 𝒥 K W := le_sup_left
  obtain ⟨g, hg, hgm⟩ := kernel_mean_sub (P := P) F.recd_le' F.hK (h𝒥 _ F.hG)
    (m := rest K W) (v := fun φ ω => max 0 (greenCov (points (W ω)) φ φ)) (fun φ => measurable_rest φ)
    (fun φ => Measurable.max (@measurable_const _ _ _ (recd 𝒥 K W) _)
      ((F.meas_green φ).mono h𝒥 le_rfl)) (fun _ _ => le_max_left _ _)
    fun φ a A hA hAG => F.char φ a hA hAG
  refine ⟨g, hg, hgm, fun E hE hEG φ a => (F.char φ a hE hEG).trans ?_⟩
  refine setIntegral_congr_ae (F.recd_le' _ hE) ?_
  filter_upwards [hgm φ, F.adm] with ω h1 h2 hω
  rw [h1 (hEG hω), max_eq_right (green_nonneg (h2 (hEG hω)) φ)]

end CriticalFK.P1208
