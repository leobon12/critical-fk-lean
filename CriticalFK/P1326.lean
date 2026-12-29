import CriticalFK.P1326Limit
import CriticalFK.P1326Mean
import CriticalFK.P1208Rec

/-! P1326: fresh directions on a fixed admissible window give a full record: `P1308.Gap4`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1326
open S10 P801 P1180 P1308
open P1208 (zero_sup)

variable {U : Window}

/-- What is recorded of the field besides its part in the window. -/
def rest {Ω : Type} (K : Ω → Fld U) (W : Ω → Window) (φ : Test U) (ω : Ω) : ℝ :=
  K ω φ - Dlim K W φ ω

/-- The record: the old one and the rest of the field. -/
def recd {Ω : Type} (𝒥 : MeasurableSpace Ω) (K : Ω → Fld U) (W : Ω → Window) : MeasurableSpace Ω :=
  𝒥 ⊔ ⨆ φ, MeasurableSpace.comap (rest K W φ) inferInstance

theorem measurable_rest {Ω : Type} {𝒥 : MeasurableSpace Ω} {K : Ω → Fld U} {W : Ω → Window}
    (φ : Test U) : Measurable[recd 𝒥 K W] (rest K W φ) :=
  Measurable.mono (comap_measurable _)
    ((le_iSup (fun φ => MeasurableSpace.comap (rest K W φ) inferInstance) φ).trans le_sup_right) le_rfl

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → Fld U} {W : Ω → Window}

theorem FreshIn.meas_Dlim (F : FreshIn 𝒥 P U K W) (φ : Test U) : Measurable (Dlim K W φ) :=
  measurable_Dlim F.hK F.meas_W φ

theorem FreshIn.meas_rest (F : FreshIn 𝒥 P U K W) (φ : Test U) : Measurable (rest K W φ) :=
  ((measurable_distOn_apply φ).comp F.hK).sub (F.meas_Dlim φ)

theorem FreshIn.recd_le (F : FreshIn 𝒥 P U K W) : recd 𝒥 K W ≤ mΩ :=
  sup_le F.le (iSup_le fun φ => (F.meas_rest φ).comap_le)

/-- The difference of the two characters of the part of the field in the window. -/
def ZZ (K : Ω → Fld U) (W : Ω → Window) (φ : Test U) (a : ℝ) (ω : Ω) : ℂ :=
  cis (a * Dlim K W φ ω) - ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ)

theorem FreshIn.meas_green (F : FreshIn 𝒥 P U K W) (φ : Test U) :
    Measurable[𝒥] fun ω => greenCov (points (W ω)) φ φ := by
  have h := (P1208.meas_green (pl φ)).comp F.hW
  rw [coe_pl] at h; exact h

theorem FreshIn.green_nonneg (F : FreshIn 𝒥 P U K W) (φ : Test U) :
    ∀ᵐ ω ∂P, 0 ≤ greenCov (points (W ω)) φ φ :=
  F.sub.mono fun _ h => N26_1Fin.greenCov_nonneg F.adm h φ

theorem FreshIn.meas_exp (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) :
    Measurable fun ω => ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) := by
  have := (F.meas_green φ).mono F.le le_rfl
  fun_prop

theorem FreshIn.int_exp [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) :
    Integrable (fun ω => ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ)) P := by
  refine Integrable.of_bound (F.meas_exp φ a).aestronglyMeasurable 1 ?_
  filter_upwards [F.green_nonneg φ] with ω hω
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := mul_nonneg (sq_nonneg a) hω
  linarith

theorem FreshIn.int_cis [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) :
    Integrable (fun ω => cis (a * Dlim K W φ ω)) P :=
  P1155.cis_int ((F.meas_Dlim φ).const_mul a)

theorem FreshIn.ZZ_int [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) :
    Integrable (ZZ K W φ a) P := (F.int_cis φ a).sub (F.int_exp φ a)

/-- **The part in the window is Gaussian given the record.** -/
theorem FreshIn.zero [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) :
    ∀ E, MeasurableSet[recd 𝒥 K W] E → ∫ ω in E, ZZ K W φ a ω ∂P = 0 := by
  classical
  refine zero_sup F.le (iSup_le fun ψ => (F.meas_rest ψ).comap_le) (F.ZZ_int φ a)
    fun b b' hb hb' => ?_
  have hbm := F.le _ hb
  let Y : (Test U →₀ ℝ) → Ω → ℝ := fun f ω =>
    Finsupp.linearCombination ℝ (fun ψ => rest K W ψ ω) f
  have hYe : ∀ f ω, Y f ω = ∑ ψ : ↥f.support, f ψ.1 * (K ω ψ.1 - Dlim K W ψ.1 ω) := fun f ω => by
    show Finsupp.linearCombination ℝ _ f = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_coe_sort f.support fun ψ => f ψ • rest K W ψ ω]
    rfl
  have hY : ∀ f, Measurable (Y f) := fun f => by
    have : Y f = fun ω => ∑ ψ : ↥f.support, f ψ.1 * rest K W ψ.1 ω := funext (hYe f)
    rw [this]
    exact Finset.measurable_sum _ fun ψ _ => (F.meas_rest ψ.1).const_mul _
  have hk := P1155.kill (P := P) hY (fun s t => ⟨∑ i ∈ s, t i • i, fun ω => by
      show Finsupp.linearCombination ℝ _ _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl⟩)
    (Z := b.indicator (ZZ K W φ a)) ((F.ZZ_int φ a).indicator hbm) (fun f => ?_) (B := b') ?_
  · rw [setIntegral_indicator hbm, inter_comm] at hk
    exact hk
  · have hl := F.limit (s := f.support) f (fun ψ => F.lim ψ) hb φ a
    simp only [← hYe] at hl
    have i1 := (P1155.mul_cis_int (F.int_cis φ a) (hY f)).integrableOn (s := b)
    have i2 := (P1155.mul_cis_int (F.int_exp φ a) (hY f)).integrableOn (s := b)
    have e : ∀ ω, b.indicator (ZZ K W φ a) ω * cis (Y f ω) =
        b.indicator (fun ω => cis (a * Dlim K W φ ω) * cis (Y f ω) -
          ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) * cis (Y f ω)) ω :=
      fun ω => by by_cases h1 : ω ∈ b <;> simp [ZZ, h1, sub_mul]
    simp only [e]
    rw [integral_indicator hbm, integral_sub i1 i2, hl, sub_self]
  · refine (iSup_le fun ψ => ?_ : (⨆ ψ, MeasurableSpace.comap (rest K W ψ) inferInstance) ≤ _) _ hb'
    have e : rest K W ψ = Y (Finsupp.single ψ 1) := by
      funext ω
      show _ = Finsupp.linearCombination ℝ _ _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [e]
    exact le_iSup (fun f => MeasurableSpace.comap (Y f) inferInstance) (Finsupp.single ψ 1)

/-- The characters of the field given the record. -/
theorem FreshIn.char [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (a : ℝ) {E : Set Ω}
    (hE : MeasurableSet[recd 𝒥 K W] E) :
    ∫ ω in E, cis (a * K ω φ) ∂P =
      ∫ ω in E, charGaussian (a * rest K W φ ω) (a ^ 2 * max 0 (greenCov (points (W ω)) φ φ)) ∂P := by
  have hEm := F.recd_le _ hE
  have hY : Measurable[recd 𝒥 K W] (E.indicator fun ω => cis (a * rest K W φ ω)) :=
    (P1155.cis_meas.comp ((measurable_rest φ).const_mul a)).indicator hE
  have hp := P1155.pull F.recd_le (F.ZZ_int φ a) (F.zero φ a) hY.stronglyMeasurable fun ω => by
    by_cases h : ω ∈ E <;> simp [h, P1155.cis_norm]
  have i1 : Integrable (fun ω => cis (a * K ω φ)) P :=
    P1155.cis_int (((measurable_distOn_apply φ).comp F.hK).const_mul a)
  have hg : Measurable fun ω => greenCov (points (W ω)) φ φ := (F.meas_green φ).mono F.le le_rfl
  have i2 : Integrable (fun ω => charGaussian (a * rest K W φ ω)
      (a ^ 2 * max 0 (greenCov (points (W ω)) φ φ))) P :=
    Integrable.of_bound (P201.charG_cont.measurable.comp
      (((F.meas_rest φ).const_mul a).prodMk
        ((measurable_const.max hg).const_mul _))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => P201.norm_charG (mul_nonneg (sq_nonneg _) (le_max_left _ _)))
  rw [← sub_eq_zero, ← integral_sub i1.integrableOn i2.integrableOn, ← hp, ← integral_indicator hEm]
  refine integral_congr_ae ?_
  filter_upwards [F.green_nonneg φ] with ω hω
  by_cases h : ω ∈ E
  · simp only [indicator_of_mem h, ZZ]
    rw [max_eq_right hω, mul_sub, ← P1155.cis_add, ← mul_add]
    congr 1
    · unfold rest; rw [sub_add_cancel]
    · unfold charGaussian cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp only [indicator_of_notMem h, zero_mul]

/-- **A full record on the random window.** -/
theorem FreshIn.exists_record [IsProbabilityMeasure P] (F : FreshIn 𝒥 P U K W) :
    ∃ g : Ω → Fld U, FullRecord (recd 𝒥 K W) P U K g W := by
  have h𝒥 : 𝒥 ≤ recd 𝒥 K W := le_sup_left
  obtain ⟨g, hg, hgm⟩ := kernel_mean_sub (P := P) F.recd_le F.hK
    (m := rest K W) (v := fun φ ω => max 0 (greenCov (points (W ω)) φ φ)) (fun φ => measurable_rest φ)
    (fun φ => Measurable.max (@measurable_const _ _ _ (recd 𝒥 K W) _)
      ((F.meas_green φ).mono h𝒥 le_rfl)) (fun _ _ => le_max_left _ _)
    fun φ a A hA => F.char φ a hA
  refine ⟨g, F.recd_le, F.hK, hg, F.hW.mono h𝒥 le_rfl, F.sub, fun E hE φ => ?_⟩
  have h := F.char φ 1 hE
  simp only [one_mul, one_pow] at h
  refine h.trans (setIntegral_congr_ae (F.recd_le _ hE) ?_)
  filter_upwards [hgm φ, F.green_nonneg φ] with ω h1 h2 _
  rw [h1, max_eq_right h2]

/-- **The full record from the recorded directions.** -/
theorem Gap4_of : CriticalFK.P1308.Gap4 := by
  intro U hU Ω mΩ _ P _ h E hh hE hs hd
  have F : FreshIn (MeasurableSpace.comap E inferInstance) P U h E :=
    ⟨hE.comap_le, hh, comap_measurable E, hs, hU, fun θ S hS hθ => hd θ S hS hθ⟩
  obtain ⟨g, hg⟩ := F.exists_record
  exact ⟨_, g, hg⟩

#print axioms Gap4_of
end CriticalFK.P1326
