import CriticalFK.F04StableClock
import CriticalFK.F04CauchyCharacteristic
import MoT.S04L1A

/-! # One-time laws of Brownian motion on the half-stable clock. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Subordination

abbrev BrownianPath := C(ℝ≥0, ℝ)

def run {Ω : Type*} (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0)
    (p : Ω × BrownianPath) : ℝ := Real.sqrt 2 * p.2 (T t p.1)

lemma measurable_run {Ω : Type*} [MeasurableSpace Ω] {T : ℝ≥0 → Ω → ℝ≥0}
    (hT : ∀ t, Measurable (T t)) (t : ℝ≥0) : Measurable (run T t) := by
  have he : Measurable (fun p : BrownianPath × ℝ≥0 => p.1 p.2) :=
    continuous_eval.measurable
  exact (he.comp (measurable_snd.prodMk ((hT t).comp measurable_fst))).const_mul _

lemma integrable_phase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (u : ℝ) :
    Integrable (fun ω => Complex.exp (((u * f ω : ℝ) : ℂ) * Complex.I)) P := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun ω => ?_)
  · exact ((by fun_prop : Measurable (fun x : ℝ =>
      Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))).comp_aemeasurable hf).aestronglyMeasurable
  · exact (Complex.norm_exp_ofReal_mul_I _).le

lemma brownian_scaled_char (t : ℝ≥0) (u : ℝ) :
    ∫ w : BrownianPath, Complex.exp (((u * (Real.sqrt 2 * w t) : ℝ) : ℂ) * Complex.I)
      ∂MoT.Lev.wiener = Complex.exp (-((u ^ 2 * t : ℝ) : ℂ)) := by
  have h := MoT.S04L1.isPreBrownianReal_wiener.hasLaw_eval t
  have hi := h.integral_comp (f := fun x => Complex.exp (((u * (Real.sqrt 2 * x) : ℝ) : ℂ) *
    Complex.I)) (by fun_prop)
  simp only [Function.comp_def] at hi
  rw [hi]
  have he : (fun x : ℝ => Complex.exp (((u * (Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I)) =
      (fun x : ℝ => Complex.exp ((u * Real.sqrt 2 : ℝ) * (x : ℂ) * Complex.I)) := by
    funext x
    push_cast
    ring_nf
  rw [he, ← charFun_apply_real, charFun_gaussianReal]
  congr 1
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast
  ring_nf
  rw [hs]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0 → Ω → ℝ≥0}

lemma run_integral_phase (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) (t : ℝ≥0) (u : ℝ) :
    ∫ p, Complex.exp (((u * run T t p : ℝ) : ℂ) * Complex.I) ∂P.prod MoT.Lev.wiener =
      Complex.exp (-((t * |u| : ℝ) : ℂ)) := by
  rw [integral_prod _ (integrable_phase (measurable_run hT.meas t).aemeasurable u)]
  simp only [run, brownian_scaled_char]
  have he : (fun ω => Complex.exp (-((u ^ 2 * T t ω : ℝ) : ℂ))) =
      (fun ω => (Real.exp (-u ^ 2 * (T t ω : ℝ)) : ℂ)) := by
    funext ω
    simp [Complex.ofReal_exp]
  rw [he, integral_complex_ofReal, hT.stable.laplace t (u ^ 2) (sq_nonneg u)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  simp [Complex.ofReal_exp]

lemma run_law (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) (t : ℝ≥0) :
    HasLaw (run T t) (cauchyMeasure 0 t) (P.prod MoT.Lev.wiener) := by
  refine ⟨(measurable_run hT.meas t).aemeasurable, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [cauchy_characteristic, charFun_apply_real,
    integral_map (measurable_run hT.meas t).aemeasurable (by fun_prop)]
  simpa only [Complex.ofReal_mul] using run_integral_phase hT t u

lemma run_cadlag (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) :
    ∀ᵐ p ∂P.prod MoT.Lev.wiener, IsCadlag (fun t => run T t p) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT.stable.cadlag] with p hp
  have hc : Continuous (fun x : ℝ => Real.sqrt 2 * p.2 x.toNNReal) := by fun_prop
  simpa only [Function.comp_def, MoT.Lev.path, Real.toNNReal_coe, run] using
    hp.continuous_comp hc

lemma brownian_increment_char {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    ∫ w : BrownianPath, Complex.exp (((u * (Real.sqrt 2 * (w t - w s)) : ℝ) : ℂ) *
      Complex.I) ∂MoT.Lev.wiener =
      Complex.exp (-((u ^ 2 * ((t : ℝ) - s) : ℝ) : ℂ)) := by
  have hv : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    change dist (t : ℝ) (s : ℝ) = ((t - s : ℝ≥0) : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)),
      NNReal.coe_sub hst]
  have h := MoT.S04L1.isPreBrownianReal_wiener.hasLaw_sub t s
  change HasLaw (fun w : BrownianPath => w t - w s)
    (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) MoT.Lev.wiener at h
  rw [hv] at h
  have hi := h.integral_comp (f := fun x => Complex.exp (((u * (Real.sqrt 2 * x) : ℝ) : ℂ) *
    Complex.I)) (by fun_prop)
  simp only [Function.comp_def, Pi.sub_apply] at hi
  rw [hi]
  have he : (fun x : ℝ => Complex.exp (((u * (Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I)) =
      (fun x : ℝ => Complex.exp ((u * Real.sqrt 2 : ℝ) * (x : ℂ) * Complex.I)) := by
    funext x
    push_cast
    ring_nf
  rw [he, ← charFun_apply_real, charFun_gaussianReal]
  congr 1
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast
  rw [NNReal.coe_sub hst]
  push_cast
  ring_nf
  rw [hs]
  ring

lemma clock_increment_laplace (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T)
    {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    ∫ ω, Real.exp (-u ^ 2 * ((T t ω : ℝ) - T s ω)) ∂P =
      Real.exp (-((t - s : ℝ≥0) : ℝ) * |u|) := by
  have hi := ((hT.stable.stat s t hst).comp
    (show Measurable (fun x : ℝ => Real.exp (-u ^ 2 * x)) by fun_prop)).integral_eq
  simp only [Function.comp_def] at hi
  rw [hi, hT.stable.laplace (t - s) (u ^ 2) (sq_nonneg u),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  congr 1
  ring

lemma run_increment_integral_phase (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T)
    {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    ∫ p, Complex.exp (((u * (run T t p - run T s p) : ℝ) : ℂ) * Complex.I)
      ∂P.prod MoT.Lev.wiener = Complex.exp (-(((t - s : ℝ≥0) * |u| : ℝ) : ℂ)) := by
  have hm : Measurable (fun p => run T t p - run T s p) :=
    (measurable_run hT.meas t).sub (measurable_run hT.meas s)
  rw [integral_prod _ (integrable_phase hm.aemeasurable u)]
  have he : (fun ω => ∫ w : BrownianPath,
      Complex.exp (((u * (run T t (ω, w) - run T s (ω, w)) : ℝ) : ℂ) * Complex.I)
        ∂MoT.Lev.wiener) =ᵐ[P]
      (fun ω => (Real.exp (-u ^ 2 * ((T t ω : ℝ) - T s ω)) : ℂ)) := by
    filter_upwards [hT.stable.mono] with ω hω
    simp only [run, ← mul_sub]
    rw [brownian_increment_char (by exact_mod_cast hω hst)]
    simp [Complex.ofReal_exp]
  rw [integral_congr_ae he, integral_complex_ofReal, clock_increment_laplace hT hst u]
  simp [Complex.ofReal_exp]

lemma run_increment_law (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun p => run T t p - run T s p) (cauchyMeasure 0 (t - s))
      (P.prod MoT.Lev.wiener) := by
  have hm : AEMeasurable (fun p => run T t p - run T s p) (P.prod MoT.Lev.wiener) :=
    ((measurable_run hT.meas t).sub (measurable_run hT.meas s)).aemeasurable
  refine ⟨hm, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [cauchy_characteristic, charFun_apply_real, integral_map hm (by fun_prop)]
  simpa only [Complex.ofReal_mul] using run_increment_integral_phase hT hst u

#print axioms run_integral_phase
#print axioms run_law
#print axioms run_cadlag
#print axioms run_increment_law

end CriticalFK.F04.Subordination
