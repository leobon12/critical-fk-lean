import CriticalFK.S16StatementsReconstruction
import CriticalFK.P94WholeTail
import LQGMetric.Papers.DFGPS.P3_10Moment
import IGBlueprint.Lib.N80_5FinJnExc2
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Independence.InfinitePi

/-! U8.6lower, and general probability: exponential tails from moments, moments of logarithms from
exponential tails, independent copies on a space which carries one atomless variable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P356
open P94 (ExpTail)

theorem U8_6lower_of : CriticalFK.S16.U8_6lower := by
  intro Ω _ P _ n M Z H z₀ p₀ a b m hM hZ hH hpos hz hp hp1 ha hb hexp hHb hind hlaw hdom
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | Real.log (M ω) < -m} →
      ω ∈ Hᶜ ∪ ⋂ j ∈ (Finset.univ : Finset (Fin n)), Z j ⁻¹' Iio z₀ := by
    filter_upwards [hpos, (ae_restrict_iff' hH).1 hdom] with ω h0 h1 h2
    by_cases hω : ω ∈ H
    · refine Or.inr (mem_iInter₂.2 fun j _ => ?_)
      have h3 : M ω < Real.exp (-m) := (Real.log_lt_iff_lt_exp h0).1 h2
      have h4 := h1 hω j
      exact lt_of_mul_lt_mul_left (h4.trans_lt (h3.trans_le hexp)) ha.le
    · exact Or.inl hω
  have hone : ∀ j, P (Z j ⁻¹' Iio z₀) = ENNReal.ofReal (1 - p₀) := by
    intro j
    have h1 : Z j ⁻¹' Iio z₀ = {ω | z₀ ≤ Z j ω}ᶜ := by ext ω; simp
    rw [h1, prob_compl_eq_one_sub (measurableSet_le measurable_const (hZ j)), hlaw j,
      ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_one]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Iio)]
  simp only [hone, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_add hb (pow_nonneg (by linarith) n), ENNReal.ofReal_pow (by linarith)]
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential tails of the logarithm of a mass, above and below. -/
def Up (P : Measure Ω) (X : Ω → ℝ≥0∞) : Prop :=
  ExpTail P fun b => {ω | ENNReal.ofReal (Real.exp b) < X ω}
def Lo (P : Measure Ω) (X : Ω → ℝ≥0∞) : Prop :=
  ExpTail P fun b => {ω | X ω < ENNReal.ofReal (Real.exp (-b))}

theorem up_of_moment {X : Ω → ℝ≥0∞} (hX : Measurable X) {p : ℝ} (hp : 0 < p)
    (h : ∫⁻ ω, X ω ^ p ∂P < ⊤) : Up P X := by
  refine ⟨(∫⁻ ω, X ω ^ p ∂P).toReal, p, ENNReal.toReal_nonneg, hp, fun b => ?_⟩
  have h1 : {ω | ENNReal.ofReal (Real.exp b) < X ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (p * b)) ≤ X ω ^ p} := by
    intro ω hω
    have h2 := ENNReal.rpow_le_rpow (le_of_lt hω) hp.le
    rwa [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm b p] at h2
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div (hX.pow_const p).aemeasurable
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _), div_eq_mul_inv]

theorem lo_of_moment {X : Ω → ℝ≥0∞} (hX : Measurable X) {p : ℝ} (hp : 0 < p)
    (h : ∫⁻ ω, X ω ^ (-p) ∂P < ⊤) : Lo P X := by
  have h1 : Up P fun ω => (X ω)⁻¹ := by
    refine up_of_moment hX.inv hp ?_
    simpa only [ENNReal.inv_rpow, ← ENNReal.rpow_neg] using h
  obtain ⟨C, c, hC, hc, h1⟩ := h1
  refine ⟨C, c, hC, hc, fun b => (measure_mono fun ω hω => ?_).trans (h1 b)⟩
  have h2 : X ω < ENNReal.ofReal (Real.exp (-b)) := hω
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)] at h2
  exact ENNReal.lt_inv_iff_lt_inv.1 h2

/-- Fractional moments from an exponential tail of the logarithm. -/
theorem moment_of_up [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (h : Up P X) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p < c → ∫⁻ ω, X ω ^ p ∂P < ⊤ := by
  obtain ⟨C, c, hC, hc, h⟩ := h
  refine ⟨c, hc, fun p hp hpc => lt_of_le_of_lt
    (LQGMetric.DFGPS.lintegral_rpow_le_of_tail P X hp hpc hC le_rfl fun t ht => ?_)
    ENNReal.ofReal_lt_top⟩
  have ht0 : 0 < t := by linarith
  have h1 := h (Real.log t)
  simp only [Real.exp_log ht0] at h1
  rwa [Real.rpow_def_of_pos ht0, show Real.log t * -c = -(c * Real.log t) by ring]

/-- All powers of the logarithm are integrable. -/
theorem log_moments [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M) (h0 : ∀ ω, 0 ≤ M ω)
    (hu : Up P fun ω => ENNReal.ofReal (M ω)) (hl : Lo P fun ω => ENNReal.ofReal (M ω)) (k : ℕ) :
    Integrable (fun ω => |Real.log (M ω)| ^ k) P := by
  have h1 : Up P fun ω => ENNReal.ofReal (Real.exp |Real.log (M ω)|) := by
    refine P94.ExpTail.union hu hl one_pos one_pos fun b hb => ae_of_all _ fun ω hω => ?_
    have h2 : b < |Real.log (M ω)| := by
      have h3 : ENNReal.ofReal (Real.exp b) < ENNReal.ofReal (Real.exp |Real.log (M ω)|) := hω
      exact Real.exp_lt_exp.1 ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 h3)
    have hpos : 0 < M ω := by
      rcases (h0 ω).eq_or_lt with h | h
      · rw [← h, Real.log_zero, abs_zero] at h2; linarith
      · exact h
    simp only [one_mul]
    rcases lt_abs.1 h2 with h | h
    · left
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 ((Real.lt_log_iff_exp_lt hpos).1 h)
    · right
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
        ((Real.log_lt_iff_lt_exp hpos).1 (by linarith))
  obtain ⟨c, hc, h2⟩ := moment_of_up h1
  have hp : 0 < c / 2 := by linarith
  have h3 := h2 (c / 2) hp (by linarith)
  have hm : Measurable fun ω => |Real.log (M ω)| := (Real.measurable_log.comp hM).abs
  have h4 : Integrable (fun ω => Real.exp (c / 2 * |Real.log (M ω)|)) P := by
    refine ⟨(hm.const_mul _).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) h3
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
  refine Integrable.mono' (h4.const_mul (k.factorial / (c / 2) ^ k))
    (hm.pow_const k).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h5 := Real.pow_div_factorial_le_exp (c / 2 * |Real.log (M ω)|) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h5
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Independent variables of any given law on a space which carries an atomless variable. -/
theorem exists_iid [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T)
    (hat : ∀ a, P (T ⁻¹' {a}) = 0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ V : ℕ → Ω → ℝ, (∀ n, Measurable (V n)) ∧ (∀ n, P.map (V n) = ν) ∧ iIndepFun V P := by
  obtain ⟨u, hu, hlaw⟩ := IGBlueprint.Root80_5.uniform_of_atomless P (fun _ => (0 : ℝ)) T
    measurable_const hT (fun B hB hc => by
      have h1 : {x | ((0 : ℝ), T x) ∈ B} = ⋃ a ∈ Prod.mk (0 : ℝ) ⁻¹' B, T ⁻¹' {a} := by
        ext x; simp
      rw [h1, measure_biUnion_null_iff (hc 0)]
      exact fun a _ => hat a)
  have hu1 : P.map u = volume := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hu)] at h1
    have h2 : IsProbabilityMeasure (P.map fun _ : Ω => (0 : ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).2 inferInstance
    rw [← Measure.snd, Measure.snd_prod] at h1
    exact h1
  obtain ⟨f, hf, hfl⟩ := Measure.exists_measurable_map_eq
    (Measure.infinitePi fun _ : ℕ => ν)
  have hw : Measurable fun ω => f (u ω) := hf.comp hu
  have hmap : P.map (fun ω => f (u ω)) = Measure.infinitePi fun _ : ℕ => ν := by
    rw [← hfl, ← hu1, Measure.map_map hf hu]; rfl
  have hV : ∀ n, Measurable fun ω => f (u ω) n := fun n => (measurable_pi_apply n).comp hw
  have hVl : ∀ n, P.map (fun ω => f (u ω) n) = ν := fun n => by
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) n).map_eq
    rw [← hmap, Measure.map_map (measurable_pi_apply n) hw] at h1
    exact h1
  refine ⟨fun n ω => f (u ω) n, hV, hVl, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n => (hV n).aemeasurable]
  simp only [hVl]
  exact hmap

end CriticalFK.P356
