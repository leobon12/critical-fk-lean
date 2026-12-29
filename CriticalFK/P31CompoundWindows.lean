import CriticalFK.P31PoissonBernstein
import CriticalFK.P31SignedMeasures

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def windowSum (f : ℝ → ℝ) (ν : Measure JumpSpace) (s t : ℝ≥0) : ℝ :=
  poissonSum (fun z => f z.2) (ν.restrict (Ioc s t ×ˢ univ))

def compound (μ : Measure ℝ) (f : ℝ → ℝ) (ν : Measure JumpSpace)
    (t : ℝ≥0) : ℝ := windowSum f ν 0 t - t * ∫ x, f x ∂μ

lemma measurable_windowSum {f : ℝ → ℝ} (hf : Measurable f) (s t : ℝ≥0) :
    Measurable (fun ν => windowSum f ν s t) :=
  (measurable_poissonSum (hf.comp measurable_snd)).comp
    (measurable_restrict_measure (measurableSet_Ioc.prod .univ))

lemma finite_time_window (s t : ℝ≥0) :
    IsFiniteMeasure (MoT.Lev.leb.restrict (Ioc s t)) := by
  constructor
  rw [Measure.restrict_apply_univ, MoT.Pf.S27_F1.leb_Ioc]
  exact ENNReal.coe_lt_top

lemma integral_window_snd {μ : Measure ℝ} [SigmaFinite μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) (s t : ℝ≥0) :
    (∫ z in Ioc s t ×ˢ univ, f z.2 ∂MoT.Lev.leb.prod μ) =
      ((t - s : ℝ≥0) : ℝ) * ∫ x, f x ∂μ := by
  letI := finite_time_window s t
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ (hf.comp_snd _)]
  simp only [Prod.snd]
  rw [integral_const]
  change ((MoT.Lev.leb.restrict (Ioc s t)) univ).toReal * _ = _
  rw [Measure.restrict_apply_univ, MoT.Pf.S27_F1.leb_Ioc, ENNReal.coe_toReal]

theorem window_centered_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {f : ℝ → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, |f x| ≤ b) (s t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (windowSum f (N ω) s t -
      ((t - s : ℝ≥0) : ℝ) * ∫ x, f x ∂μ)) ∂P) =
      ENNReal.ofReal (Real.exp (((t - s : ℝ≥0) : ℝ) *
        ∫ x, (Real.exp (f x) - 1 - f x) ∂μ)) := by
  letI := finite_time_window s t
  have hfinite : IsFiniteMeasure ((MoT.Lev.leb.prod μ).restrict (Ioc s t ×ˢ univ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  have hi := integrable_bounded_real (M := μ) hf hb
  have he := integrable_exp_bounded (M := μ) hf
    (fun x => (le_abs_self _).trans (hb x))
  have hc : Integrable (fun x => Real.exp (f x) - 1 - f x) μ :=
    (he.sub (integrable_const 1)).sub hi
  have h := poisson_centered_exp
    (MoT.POIA.isPoisson_restrict hN (A := Ioc s t ×ˢ univ) (measurableSet_Ioc.prod .univ))
    ((measurable_restrict_measure (measurableSet_Ioc.prod .univ)).comp hm)
    (hf.comp measurable_snd) (fun z => hb z.2)
  simp only [Function.comp_apply] at h
  rw [integral_window_snd hi, integral_window_snd hc] at h
  exact h

lemma cumulant_nonneg {μ : Measure ℝ} (f : ℝ → ℝ) :
    0 ≤ ∫ x, (Real.exp (f x) - 1 - f x) ∂μ :=
  integral_nonneg fun x => exp_remainder_nonneg (f x)

end CriticalFK.P31
