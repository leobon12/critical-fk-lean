import CriticalFK.F04GeneratorDefinitions

/-! # Principal-value integrals for the killed Cauchy generator.

The calculation is performed on finite intervals first. Both limits are then
taken explicitly; no nonintegrable Bochner integral is treated as an integral.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04
namespace IntegralCalculation

def integrand (k : ℕ) (u : ℝ) : ℝ := (((1 + u) ^ k)⁻¹ - 1) / u ^ 2

def primitive (k : ℕ) (u : ℝ) : ℝ :=
  (k : ℝ) * (Real.log (1 + u) - Real.log u) - ((k : ℝ) - 1) / (1 + u)

theorem primitive_deriv {k : ℕ} (hk : k = 1 ∨ k = 2) {u : ℝ}
    (hu : u ≠ 0) (hu1 : 1 + u ≠ 0) :
    HasDerivAt (primitive k) (integrand k u) u := by
  have ha := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
  have hb := ((ha.log hu1).sub ((hasDerivAt_id u).log hu)).const_mul (k : ℝ)
  have hc := (hasDerivAt_const u ((k : ℝ) - 1)).div ha hu1
  convert hb.sub hc using 1
  all_goals
    first
    | rfl
    | rcases hk with rfl | rfl <;>
        simp [integrand] <;> field_simp <;> ring

theorem finite_integral {k : ℕ} (hk : k = 1 ∨ k = 2) {a b : ℝ}
    (h0 : ∀ u ∈ uIcc a b, u ≠ 0) (h1 : ∀ u ∈ uIcc a b, 1 + u ≠ 0) :
    (∫ u in a..b, integrand k u) = primitive k b - primitive k a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => primitive_deriv hk (h0 u hu) (h1 u hu))
  apply ContinuousOn.intervalIntegrable
  unfold integrand
  exact (((continuousOn_const.add continuousOn_id).pow k).inv₀
    (fun u hu => pow_ne_zero _ (h1 u hu))).sub continuousOn_const |>.div
      (continuousOn_id.pow 2) (fun u hu => pow_ne_zero _ (h0 u hu))

theorem truncation_eq {k : ℕ} (hk : k = 1 ∨ k = 2) {l ε R : ℝ}
    (hl : 0 < l) (hl1 : l < 1) (he : 0 < ε) (hel : ε < l) (heR : ε ≤ R) :
    killedSideTruncation k l ε R =
      primitive k R - primitive k (-l) +
        (primitive k (-ε) - primitive k ε) - 1 / l := by
  have hn : -l ≤ -ε := by linarith
  have hneg : (∫ u in -l..-ε, integrand k u) =
      primitive k (-ε) - primitive k (-l) := by
    apply finite_integral hk
    · intro u hu
      rw [uIcc_of_le hn] at hu
      linarith [hu.2]
    · intro u hu
      rw [uIcc_of_le hn] at hu
      linarith [hu.1]
  have hpos : (∫ u in ε..R, integrand k u) = primitive k R - primitive k ε := by
    apply finite_integral hk
    · intro u hu
      rw [uIcc_of_le heR] at hu
      linarith [hu.1]
    · intro u hu
      rw [uIcc_of_le heR] at hu
      linarith [hu.1]
  change (∫ u in -l..-ε, integrand k u) + (∫ u in ε..R, integrand k u) - 1 / l = _
  rw [hneg, hpos]
  ring

theorem primitive_atTop (k : ℕ) : Tendsto (primitive k) atTop (𝓝 0) := by
  unfold primitive
  have hlog : Tendsto (fun u : ℝ => Real.log (1 + u) - Real.log u) atTop (𝓝 0) := by
    simpa only [add_comm] using Real.tendsto_log_comp_add_sub_log 1
  have hinv : Tendsto (fun u : ℝ => ((k : ℝ) - 1) / (1 + u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  simpa only [mul_zero, sub_zero] using
    (hlog.const_mul (k : ℝ)).sub hinv

theorem primitive_gap (k : ℕ) :
    Tendsto (fun ε : ℝ => primitive k (-ε) - primitive k ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ =>
      (k : ℝ) * (Real.log (1 - ε) - Real.log (1 + ε)) -
        ((k : ℝ) - 1) / (1 - ε) + ((k : ℝ) - 1) / (1 + ε)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ =>
      (k : ℝ) * (Real.log (1 - ε) - Real.log (1 + ε)) -
        ((k : ℝ) - 1) / (1 - ε) + ((k : ℝ) - 1) / (1 + ε)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  apply (h.mono_left nhdsWithin_le_nhds).congr
  intro ε
  simp only [primitive, Real.log_neg_eq_log, ← sub_eq_add_neg]
  ring

theorem generator {k : ℕ} (hk : k = 1 ∨ k = 2) {l : ℝ}
    (hl : 0 < l) (hl1 : l < 1) :
    HasKilledSideGenerator k l (-primitive k (-l) - 1 / l) := by
  have hR : Tendsto (fun p : ℝ × ℝ => primitive k p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) :=
    (primitive_atTop k).comp tendsto_snd
  have he : Tendsto (fun p : ℝ × ℝ => primitive k (-p.1) - primitive k p.1)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) :=
    (primitive_gap k).comp tendsto_fst
  have hlim := ((hR.sub_const (primitive k (-l))).add he).sub_const (1 / l)
  simp only [zero_sub, add_zero] at hlim
  apply hlim.congr'
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < l ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds] with ε he hl h1
    exact ⟨he, hl, h1⟩
  filter_upwards [hevent.prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
  exact (truncation_eq hk hl hl1 hp.1.1 hp.1.2.1
    (le_trans hp.1.2.2.le hp.2)).symm

end IntegralCalculation

theorem harmonic_side_generator {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    HasKilledSideGenerator 2 l (harmonicSideValue l) := by
  have h := IntegralCalculation.generator (Or.inr rfl) hl hl1
  convert h using 1
  simp only [IntegralCalculation.primitive, harmonicSideValue, Real.log_neg_eq_log,
    ← sub_eq_add_neg, Real.log_div hl.ne' (by linarith : 1 - l ≠ 0)]
  norm_num
  ring

theorem drift_side_generator {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    HasKilledSideGenerator 1 l (driftSideValue l) := by
  have h := IntegralCalculation.generator (Or.inl rfl) hl hl1
  convert h using 1
  simp only [IntegralCalculation.primitive, driftSideValue, Real.log_neg_eq_log,
    ← sub_eq_add_neg, Real.log_div hl.ne' (by linarith : 1 - l ≠ 0)]
  norm_num

end CriticalFK.F04
