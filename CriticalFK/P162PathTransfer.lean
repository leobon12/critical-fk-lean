import CriticalFK.P162WalkCoupling
import CriticalFK.P162WeakTransfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

theorem sumPath_coupling_bound {μ ν : Measure (ℝ × ℝ)}
    (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν)
    {h : ℝ≥0} (hh : 0 < h) (z : ℝ × ℝ) (T : ℕ)
    (r : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ) (hr : Measurable r)
    {C : ℝ} (hb : ∀ p, |(r p).1| ≤ C ∧ |(r p).2| ≤ C)
    {a b v : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hv0 : 0 ≤ v)
    (hbad : γ.real {p | p.1 - p.2 ≠ r p} ≤ b)
    (hv1 : (∫ p, (r p).1 ^ 2 ∂γ) ≤ v) (hv2 : (∫ p, (r p).2 ^ 2 ∂γ) ≤ v)
    (hd1 : ⌊(T : ℝ≥0) / h⌋₊ * |∫ p, (r p).1 ∂γ| ≤ a)
    (hd2 : ⌊(T : ℝ≥0) / h⌋₊ * |∫ p, (r p).2 ∂γ| ≤ a) :
    ∃ Γ : Measure (VectorPath × VectorPath), IsProbabilityMeasure Γ ∧
      Γ.map Prod.fst = (Measure.infinitePi (fun _ : ℕ => μ)).map (sumPath h z) ∧
      Γ.map Prod.snd = (Measure.infinitePi (fun _ : ℕ => ν)).map (sumPath h z) ∧
      Γ.real {p | ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < edist p.1 p.2} ≤
        ⌊(T : ℝ≥0) / h⌋₊ * b + 2 * ⌊(T : ℝ≥0) / h⌋₊ * v / a ^ 2 := by
  let Q := Measure.infinitePi (fun _ : ℕ => γ)
  let L : (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) → ℕ → ℝ × ℝ := fun w i => (w i).1
  let R : (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) → ℕ → ℝ × ℝ := fun w i => (w i).2
  have hL : Measurable L := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst
  have hR : Measurable R := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).snd
  let A := sumPath h z ∘ L
  let D := sumPath h z ∘ R
  have hA : Measurable A := (measurable_sumPath h z).comp hL
  have hD : Measurable D := (measurable_sumPath h z).comp hR
  let Γ := Q.map (fun w => (A w, D w))
  let N := ⌊(T : ℝ≥0) / h⌋₊
  have hΓ : IsProbabilityMeasure Γ := by dsimp [Γ, Q]; infer_instance
  let _ := hΓ
  refine ⟨Γ, hΓ, ?_, ?_, ?_⟩
  · rw [show Γ = Q.map (fun w => (A w, D w)) from rfl, Measure.map_map measurable_fst (hA.prodMk hD)]
    change Q.map A = _
    rw [show A = sumPath h z ∘ L from rfl, ← Measure.map_map (measurable_sumPath h z) hL,
      (iid_coupling_marginals h1 h2).1]
  · rw [show Γ = Q.map (fun w => (A w, D w)) from rfl, Measure.map_map measurable_snd (hA.prodMk hD)]
    change Q.map D = _
    rw [show D = sumPath h z ∘ R from rfl, ← Measure.map_map (measurable_sumPath h z) hR,
      (iid_coupling_marginals h1 h2).2]
  · have hBm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 ≠ r p} :=
      (measurableSet_eq_fun (measurable_fst.sub measurable_snd) hr).compl
    have H := iid_residual_maximal γ r hr hb _ hBm (fun p hp => not_not.mp hp) N ha hd1 hd2
    have hEm : MeasurableSet {p : VectorPath × VectorPath |
        ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < edist p.1 p.2} :=
      measurableSet_lt measurable_const (measurable_fst.edist measurable_snd)
    have he : Γ {p | ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < edist p.1 p.2} ≤
        Q {w | ∃ k ≤ N, 4 * a ≤
          |∑ i ∈ Finset.range k, ((w i).1.1 - (w i).2.1)| +
          |∑ i ∈ Finset.range k, ((w i).1.2 - (w i).2.2)|} := by
      rw [show Γ = Q.map (fun w => (A w, D w)) from rfl, Measure.map_apply (hA.prodMk hD) hEm]
      apply measure_mono
      intro w hw
      by_contra hn
      apply not_lt_of_ge (sumPath_dist_le hh z (L w) (R w) T (by positivity) ?_) hw
      intro k hk
      exact (not_le.mp (fun hk' => hn ⟨k, hk, hk'⟩)).le
    have H' := he.trans H
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hq : γ {p | p.1 - p.2 ≠ r p} ≤ ENNReal.ofReal b := by
      rw [← ofReal_measureReal (μ := γ)]
      exact ENNReal.ofReal_le_ofReal hbad
    have H'' : Γ {p | ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < edist p.1 p.2} ≤
        ENNReal.ofReal ((N : ℝ) * b + 2 * N * v / a ^ 2) := by
      refine H'.trans ?_
      calc
        _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal b + ENNReal.ofReal (N * v / a ^ 2) +
            ENNReal.ofReal (N * v / a ^ 2) := by
          gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr H'' |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))

end CriticalFK.P162
