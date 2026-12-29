import CriticalFK.P59BoundaryScalarExists
import CriticalFK.P59BoundaryMixed
import CriticalFK.P59BoundaryNear
import CriticalFK.P59BoundaryMeasureConstruction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

/-- Positive measurable approximants used only to construct the common measure. -/
def positiveDensity {U : Window} (T : ℝ) (h : Fld U) (x : ℝ) : ℝ :=
  (Real.sqrt T / Real.sqrt (2 / Real.pi)) * exponential criticalExponent T h x

def positiveMeasure {U : Window} (T : ℝ) (h : Fld U) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (positiveDensity T h x))

lemma positiveDensity_nonneg {U : Window} (T : ℝ) (h : Fld U) (x : ℝ) :
    0 ≤ positiveDensity T h x :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le

lemma positiveDensity_measurable {U : Window} (T : ℝ) :
    Measurable (fun p : Fld U × ℝ => positiveDensity T p.1 p.2) :=
  measurable_const.mul (measurable_exponential (U := U) criticalExponent T)

lemma positiveMeasure_measurable {U : Window} (T : ℝ) :
    Measurable (positiveMeasure (U := U) T) := by
  unfold positiveMeasure
  exact MoT.S03A2M.meas_wd volume (g := fun p : Fld U × ℝ =>
    positiveDensity (U := U) T p.1 p.2) (positiveDensity_measurable (U := U) T)

lemma positiveMeasure_integral_measurable {U : Window} (T : ℝ) (f : C(ℝ, ℝ)) :
    Measurable (fun h : Fld U => ∫ x, f x ∂positiveMeasure T h) :=
  MoT.S03A2M.meas_wd_int volume (positiveDensity_measurable (U := U) T) f.continuous

lemma integral_withDensity_nonneg {d : ℝ → ℝ} (hd : Measurable d) (hn : ∀ x, 0 ≤ d x)
    (f : ℝ → ℝ) : (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (d x))) =
      ∫ x, d x * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

lemma positiveMeasure_integral {U : Window} (T : ℝ) (f : C(ℝ, ℝ)) (h : Fld U) :
    (∫ x, f x ∂positiveMeasure T h) =
      (Real.sqrt (2 / Real.pi))⁻¹ * (Real.sqrt T * addMass 0 T f h) := by
  have hp : Measurable (fun x : ℝ => (h, x)) := measurable_const.prodMk measurable_id
  have hd : Measurable (fun x => positiveDensity (U := U) T h x) :=
    (positiveDensity_measurable (U := U) T).comp (f := fun x : ℝ => (h, x)) hp
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (positiveDensity (U := U) T h x))) = _
  rw [integral_withDensity_nonneg hd (positiveDensity_nonneg (U := U) T h)]
  calc
    (∫ x, positiveDensity (U := U) T h x * f x) =
        ∫ x, (Real.sqrt (2 / Real.pi))⁻¹ *
          (Real.sqrt T * (f x * exponential (U := U) criticalExponent T h x)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only [positiveDensity]; ring
    _ = _ := by
      rw [integral_const_mul, integral_const_mul]
      simp only [S32.addMass, S32.Kernel.addMass, S32.mass, S32.Kernel.mass, sub_zero]

lemma continuousOn_space_section {c : ℝ × ℝ → ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hc : ContinuousOn c (K ×ˢ Ici t₀)) (hT : t₀ ≤ T) :
    ContinuousOn (fun x => c (x, T)) K :=
  hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hT⟩)

lemma positiveMeasure_finite (hR : S31.A3_Regularity) (hD : S32.D1_Ceilings)
    {z : ℝ} {r : ℝ} (hr : 0 < r) (K : Set ℝ) (hK : IsCompact K)
    (hKD : K ⊆ edgeInterval z r) :
    ∀ᶠ T in atTop, ∀ᵐ h ∂S01.diskLaw z r, positiveMeasure T h K < ⊤ := by
  obtain ⟨t₀, ha, -⟩ := hD z r hr K hK hKD
  filter_upwards [eventually_ge_atTop t₀] with T hT
  filter_upwards [line_continuous hR ha] with h hc
  have hc' := continuousOn_space_section hc hT
  have hd : ContinuousOn (positiveDensity T h) K :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hc').sub continuousOn_const))
  exact (show (volume.withDensity (fun x => ENNReal.ofReal (positiveDensity T h x))) K < ⊤ by
    rw [withDensity_apply _ hK.measurableSet]
    exact (hd.integrableOn_compact hK).lintegral_lt_top)

lemma positiveMeasure_limit {z : ℝ} {r : ℝ} (f : C(ℝ, ℝ))
    {L : Fld (S01.diskWindow z r) → ℝ}
    (h : TendstoInMeasure (S01.diskLaw z r)
      (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * L h)) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun T h => ∫ x, f x ∂positiveMeasure T h) atTop L := by
  have hc : Real.sqrt (2 / Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  simpa only [positiveMeasure_integral, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using
    inMeasure_const_mul h (Real.sqrt (2 / Real.pi))⁻¹

theorem E1_Existence_from_inputs (hR : S31.A3_Regularity) (hA : S32.C0_Masses)
    (hC : S32.C4_L2Cauchy) (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass)
    (hE0 : S32.E0_JointAdditiveZero) (hD4 : S32.D4_SubcriticalRemainder)
    (hS : S32.R_Subcritical) : S32.E1_Existence := by
  intro z r hr
  letI := diskLaw_probability z r
  have hl : ∀ f : C(ℝ, ℝ), HasCompactSupport f → tsupport f ⊆ edgeInterval z r →
      (∀ x, 0 ≤ f x) → ∃ L : Fld (S01.diskWindow z r) → ℝ, Measurable L ∧
        TendstoInMeasure (S01.diskLaw z r)
          (fun T h => ∫ x, f x ∂positiveMeasure T h) atTop L := by
    intro f hc hO hf
    obtain ⟨L, hLm, hL⟩ := derivative_scalar_exists hA hC hD1 hD2 hE0 hr hc hO f ⟨subset_rfl, hf⟩
    exact ⟨L, hLm, positiveMeasure_limit f
      (sh_limit_of_derivative hA hC hD1 hD2 hE0 hr hc hO f ⟨subset_rfl, hf⟩ hL)⟩
  obtain ⟨M, hMm, hMfin, hMlim⟩ := exists_measure_of_nonneg_limits isOpen_Ioo
    (m := fun (T : ℝ) (h : Fld (S01.diskWindow z r)) => positiveMeasure T h)
    (fun T => positiveMeasure_measurable T) (fun f T => positiveMeasure_integral_measurable T f)
    (positiveMeasure_finite hR hD1 hr) hl
  refine ⟨M, hMm, hMfin, ?_⟩
  intro K hK hKD f hf
  have hc := hK.of_isClosed_subset (isClosed_tsupport f) hf.1
  have hO := hf.1.trans hKD
  have hMf := hMlim f hc hO
  obtain ⟨L, hLm, hL⟩ := derivative_scalar_exists hA hC hD1 hD2 hE0 hr hK hKD f hf
  have hSH := sh_limit_of_derivative hA hC hD1 hD2 hE0 hr hK hKD f hf hL
  have he := tendstoInMeasure_ae_unique (positiveMeasure_limit f hSH) hMf.2
  refine ⟨hMf.1, ?_, ?_, ?_⟩
  · exact TendstoInMeasure.congr' (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) he hL
  · exact TendstoInMeasure.congr' (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
      (he.mono fun h hh => congrArg (fun x => Real.sqrt (2 / Real.pi) * x) hh) hSH
  · exact TendstoInMeasure.congr' (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) he
      (near_limit_of_derivative hR hA hC hD1 hD2 hE0 hD4 hS hr hK hKD f hf hL)

end CriticalFK.P59.Boundary
