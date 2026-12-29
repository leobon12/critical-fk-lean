import CriticalFK.P31ApproximationProbability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma approximation_event_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y A B : Ω → ℝ≥0 → ℝ) (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    P {ω | ∃ t ≤ T, u < |X ω t - Y ω t|} ≤
      P {ω | ∃ t ≤ T, u / 3 < |X ω t - A ω t|} +
      P {ω | ∃ t ≤ T, u / 3 < |A ω t - B ω t|} +
      P {ω | ∃ t ≤ T, u / 3 < |Y ω t - B ω t|} := by
  have hs : {ω | ∃ t ≤ T, u < |X ω t - Y ω t|} ⊆
      ({ω | ∃ t ≤ T, u / 3 < |X ω t - A ω t|} ∪
       {ω | ∃ t ≤ T, u / 3 < |A ω t - B ω t|}) ∪
       {ω | ∃ t ≤ T, u / 3 < |Y ω t - B ω t|} := by
    rintro ω ⟨t, ht, hx⟩
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hn
    have h1 := hn.1.1 t ht
    have h2 := hn.1.2 t ht
    have h3 := hn.2 t ht
    have h := (abs_sub_le (X ω t) (A ω t) (Y ω t)).trans
      (add_le_add le_rfl (abs_sub_le (A ω t) (B ω t) (Y ω t)))
    rw [abs_sub_comm (B ω t) (Y ω t)] at h
    linarith
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

theorem scalar_uniform_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) (hm : Measurable N)
    (skew : Bool) (r : ℕ → Index) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1))
    {Y : ℕ → Ω → Path} {Y0 : Ω → Path}
    (hmax : ∀ n, ExponentialMaximal P c (r n) skew (Y n)
      (fun ω => transportAtoms (r n) skew (N ω)))
    (hmax0 : ExponentialMaximal P c 1 false Y0 N)
    (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, u < |eval (Y n ω) t - eval (Y0 ω) t|})
      atTop (𝓝 0) := by
  let C : ℝ → Bool → ℝ → ℝ≥0∞ := fun a b δ => ENNReal.ofReal (2 * Real.exp
    (-(u / 3) ^ 2 / (2 * (T * varianceRate c a b δ + δ * (u / 3) / 3))))
  let D : ℕ → ℕ → ℝ≥0∞ := fun k n => P {ω | ∃ t ≤ T,
    u / 3 < |compensatedSum c (r n) skew (transportAtoms (r n) skew (N ω)) (cutoff k) t -
      cutoffSum (N ω) (cutoff k) t|}
  have hu3 : 0 < u / 3 := by positivity
  apply tendsto_zero_of_approximate_bounds
    (B := fun k n => C (r n) skew (cutoff k) + D k n + C 1 false (cutoff k))
    (b := fun k => C 1 false (cutoff k) + C 1 false (cutoff k))
  · intro k
    have h1 := maximal_bound_index_limit hc (cutoff_pos k) hu3 T skew r hr
    have h2 := transported_cutoff_probability hc.le hN hm skew r hr
      (cutoff_pos k) (cutoff_le_one k) T hu3
    simpa only [C, D, add_zero] using (h1.add h2).add_const (C 1 false (cutoff k))
  · have h := (maximal_bound_tendsto hc criticalIndex false T hu3).comp
      (cutoff_scaled_tendsto (a := 1) zero_lt_one)
    simp only [div_one, Function.comp_def, criticalIndex] at h
    simpa only [C, zero_add] using h.add h
  · intro k n
    have h := approximation_event_le P (fun ω => eval (Y n ω)) (fun ω => eval (Y0 ω))
      (fun ω => compensatedSum c (r n) skew (transportAtoms (r n) skew (N ω)) (cutoff k))
      (fun ω => cutoffSum (N ω) (cutoff k)) T hu
    apply h.trans
    apply add_le_add
    · exact add_le_add ((hmax n (cutoff k) (cutoff_pos k) T (u / 3) hu3).2) le_rfl
    · simpa only [smallPart, compensatedSum, cutoffDrift_critical, mul_zero, add_zero] using
        (hmax0 (cutoff k) (cutoff_pos k) T (u / 3) hu3).2

end CriticalFK.P31
