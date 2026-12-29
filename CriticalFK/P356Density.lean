import CriticalFK.S16StatementsReconstruction
import MoT.S03F1B
import Mathlib.MeasureTheory.Function.L2Space

/-! Decorrelation of two fields with fixed marginal law: convergence of the joint characters gives
the product limit for all square integrable functions of the two fields. The characters are dense in
`L²` of a field law, because a law on fields is determined by its characters. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P356

variable {U : Window} {μ : Measure (Fld U)} [IsProbabilityMeasure μ]

/-- `cos (h φ + a)`. -/
def wave (φ : Test U) (a : ℝ) (h : Fld U) : ℝ := Real.cos (h φ + a)

theorem measurable_wave (φ : Test U) (a : ℝ) : Measurable (wave φ a) :=
  Real.measurable_cos.comp ((LQGMetric.measurable_distOn_apply φ).add_const a)

theorem abs_wave_le (φ : Test U) (a : ℝ) (h : Fld U) : |wave φ a h| ≤ 1 := Real.abs_cos_le_one _

theorem memLp_wave (φ : Test U) (a : ℝ) : MemLp (wave φ a) 2 μ :=
  MemLp.of_bound (measurable_wave φ a).aestronglyMeasurable 1
    (ae_of_all _ fun h => abs_wave_le φ a h)

def waveLp (μ : Measure (Fld U)) [IsProbabilityMeasure μ] (p : Test U × ℝ) : Lp ℝ 2 μ :=
  (memLp_wave (μ := μ) p.1 p.2).toLp _

/-- The waves have dense span. -/
theorem waves_dense : (Submodule.span ℝ (range (waveLp μ))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hgi : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have h1 : ∀ φ a, ∫ h, wave φ a h * g h ∂μ = 0 := by
    intro φ a
    have h2 := (Submodule.mem_orthogonal _ g).1 hg _ (Submodule.subset_span ⟨(φ, a), rfl⟩)
    rw [L2.inner_def] at h2
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_wave (μ := μ) φ a).coeFn_toLp] with h hh
    rw [show (waveLp μ (φ, a) : Fld U → ℝ) h = wave φ a h from hh]
    simp [mul_comm]
  have hwi : ∀ φ a, Integrable (fun h => wave φ a h * g h) μ := fun φ a =>
    hgi.bdd_mul (measurable_wave φ a).aestronglyMeasurable (ae_of_all _ fun h => abs_wave_le φ a h)
  -- the positive and the negative part have the same characters
  let gp : Fld U → ℝ≥0∞ := fun h => ENNReal.ofReal (g h)
  let gn : Fld U → ℝ≥0∞ := fun h => ENNReal.ofReal (-g h)
  have hgm : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hf1 : IsFiniteMeasure (μ.withDensity gp) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hf2 : IsFiniteMeasure (μ.withDensity gn) := isFiniteMeasure_withDensity_ofReal hgi.neg.2
  have hcis : ∀ φ : Test U, Measurable fun h : Fld U => cis (h φ) := fun φ => by
    unfold cis
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)
  have hchar : ∀ φ : Test U, ∫ h, cis (h φ) * (g h : ℂ) ∂μ = 0 := by
    intro φ
    have e : ∀ h : Fld U, cis (h φ) * (g h : ℂ) =
        ((wave φ 0 h * g h : ℝ) : ℂ) + ((wave φ (-(Real.pi / 2)) h * g h : ℝ) : ℂ) * Complex.I := by
      intro h
      rw [cis, Complex.exp_mul_I, wave, wave, add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      push_cast
      ring
    simp_rw [e]
    rw [integral_add (hwi _ _).ofReal ((hwi _ _).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, h1, h1]
    simp
  have heq : μ.withDensity gp = μ.withDensity gn := by
    refine MoT.S03F1.fld_law_ext fun φ => ?_
    have hb : ∀ h : Fld U, ‖cis (h φ)‖ ≤ 1 := fun h => by
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    have a1 : ∫ h, cis (h φ) ∂μ.withDensity gp = ∫ h, (max (g h) 0 : ℝ) • cis (h φ) ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal']
    have a2 : ∫ h, cis (h φ) ∂μ.withDensity gn = ∫ h, (max (-g h) 0 : ℝ) • cis (h φ) ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul (f := gn) hgm.neg.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [gn, ENNReal.toReal_ofReal']
    have i1 : Integrable (fun h => (max (g h) 0 : ℝ) • cis (h φ)) μ :=
      hgi.pos_part.smul_bdd 1 (hcis φ).aestronglyMeasurable (ae_of_all _ hb)
    have i2 : Integrable (fun h => (max (-g h) 0 : ℝ) • cis (h φ)) μ :=
      hgi.neg.pos_part.smul_bdd 1 (hcis φ).aestronglyMeasurable (ae_of_all _ hb)
    rw [a1, a2, ← sub_eq_zero, ← integral_sub i1 i2, ← hchar φ]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    show (max (g h) 0 : ℝ) • cis (h φ) - (max (-g h) 0 : ℝ) • cis (h φ) = cis (h φ) * (g h : ℂ)
    rw [← sub_smul, show max (g h) 0 - max (-g h) 0 = g h from ?_, Complex.real_smul, mul_comm]
    rcases le_total 0 (g h) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hae := (withDensity_eq_iff hgm.ennreal_ofReal.aemeasurable
    hgm.neg.ennreal_ofReal.aemeasurable (by
      have := measure_ne_top (μ.withDensity gp) univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this)).1 heq
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [hae] with h hh
  have h3 : ENNReal.ofReal (g h) = ENNReal.ofReal (-g h) := hh
  rcases lt_trichotomy (g h) 0 with h0 | h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0.le] at h3
    exact absurd h3.symm (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · exact h0
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -g h ≤ 0)] at h3
    exact absurd h3 (ENNReal.ofReal_pos.2 h0).ne'

end CriticalFK.P356
