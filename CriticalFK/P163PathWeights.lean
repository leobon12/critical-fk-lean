import CriticalFK.P163Ratios
import CriticalFK.P163Endpoint
import CriticalFK.P163Compact

/-! Rounded endpoints extend the exact discrete density to all path inputs.
Positive compact boxes make this extension uniformly bounded and continuous
along convergent paths at a continuity time of the limit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma scaled_floor_limit {P x : ℕ → ℝ} {a : ℝ}
    (hP : Tendsto P atTop atTop) (hP0 : ∀ n, 0 < P n)
    (hx : Tendsto x atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => (⌊P n * x n⌋₊ : ℝ) / P n) atTop (𝓝 a) := by
  have hz : Tendsto (fun n => (1 : ℝ) / P n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hP
  have hlo : Tendsto (fun n => x n - 1 / P n) atTop (𝓝 a) := by
    simpa only [sub_zero] using hx.sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hx
  · filter_upwards with n
    rw [le_div_iff₀ (hP0 n)]
    have hh := (Nat.sub_one_lt_floor (P n * x n)).le
    convert hh using 1 <;> field_simp [(hP0 n).ne'] <;> ring
  · filter_upwards [hx.eventually (lt_mem_nhds ha)] with n hn
    rw [div_le_iff₀ (hP0 n)]
    simpa only [mul_comm] using Nat.floor_le (mul_nonneg (hP0 n).le hn.le)

lemma rounded_box {P x δ M : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hlarge : 2 / δ ≤ P) (hx : x ∈ Icc δ M) :
    (⌊P * x⌋₊ : ℝ) / P ∈ Icc (δ / 2) M := by
  constructor
  · rw [le_div_iff₀ hP]
    have hprod : 2 ≤ P * δ := (div_le_iff₀ hδ).mp hlarge
    have hfloor := Nat.sub_one_lt_floor (P * x)
    have hmul := mul_le_mul_of_nonneg_left hx.1 hP.le
    nlinarith
  · rw [div_le_iff₀ hP]
    exact (Nat.floor_le (mul_nonneg hP.le (hδ.le.trans hx.1))).trans
      (by nlinarith [hx.2])

lemma path_likelihood_limit (h1 : S08.L5_10e)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ}
    (hs : ConvergingStarts P b z) {y : ℕ → VectorPath} {x : VectorPath} {h : ℝ≥0}
    (hy : Tendsto (fun n => y n h) atTop (𝓝 (x h)))
    (hl : 0 < x h 0) (hr : 0 < x h 1) :
    Tendsto (fun n => (pathLikelihood (P n) (b n) h (y n)).toReal) atTop
      (𝓝 (((z.1 + z.2) / (x h 0 + x h 1)) ^ 2)) := by
  have hP0 : ∀ n, 0 < P n := fun n => lt_trans zero_lt_one (hs.1 n)
  have hleft := scaled_floor_limit hs.2.1 hP0
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousAt.tendsto.comp hy) hl
  have hright := scaled_floor_limit hs.2.1 hP0
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt.tendsto.comp hy) hr
  have hep : Tendsto (fun n => ((pathEndpoint (P n) h (y n)).perimeter : ℝ) / P n)
      atTop (𝓝 (x h 0 + x h 1)) := perimeter_limit hs.2.1 (hleft.add hright)
  have hbp := perimeter_limit hs.2.1 (hs.2.2.2.2.1.add hs.2.2.2.2.2)
  have hrat := likelihood_limit h1 hs.2.1 hP0 hep (add_pos hl hr) hbp
    (add_pos hs.2.2.1 hs.2.2.2.1)
  have ht := hrat.max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [pathLikelihood, ENNReal.toReal_ofReal', max_eq_left (sq_nonneg _)] using ht

lemma path_likelihood_bound (h1 : S08.L5_10e)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ}
    (hs : ConvergingStarts P b z) {h : ℝ≥0} {δ M : ℝ}
    (hδ : 0 < δ) (hM : δ < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ p : VectorPath,
      CompactSurvival h δ M p → (pathLikelihood (P n) (b n) h p).toReal ≤ C := by
  obtain ⟨C, hC, hb⟩ := bounded_likelihoods_of h1 P b z hs (δ / 2) M
    (by positivity) (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb 1 zero_lt_one, hs.2.1.eventually_ge_atTop (2 / δ)] with n hn hlarge
  intro p hp
  have hl := rounded_box (lt_trans zero_lt_one (hs.1 n)) hδ hlarge
    ⟨(hp h le_rfl 0).1, (hp h le_rfl 0).2.1⟩
  have hr := rounded_box (lt_trans zero_lt_one (hs.1 n)) hδ hlarge
    ⟨(hp h le_rfl 1).1, (hp h le_rfl 1).2.1⟩
  have hle := (hn (pathEndpoint (P n) h p) hl hr).1
  simpa only [pathLikelihood, ENNReal.toReal_ofReal'] using max_le hle hC.le

#print axioms path_likelihood_limit
#print axioms path_likelihood_bound
end CriticalFK.P163
