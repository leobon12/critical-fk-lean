import CriticalFK.P05BoundaryCrossing
import CriticalFK.P05CeilingSeries
import CriticalFK.P05BoundaryCell

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open LQGMetric DFGPS
namespace CriticalFK.P05.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma ceilingRadius_cancel (n : ℕ) :
    (ceilingRadius n)⁻¹ * Real.exp (-(ceilingTime n : ℝ)) = 4 := by
  rw [← ceilingRadius_time]
  field_simp [(ceilingRadius_pos n).ne']

def ceilingCoeff (C A : ℝ) : ℝ :=
  C * A * 4 * (2 / (Real.sqrt (2 * Real.pi * Real.log 2) * Real.log 2))

lemma ceiling_counted_tail {C A L a : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (n m : ℕ) (hm : (m : ℝ) ≤ A * (ceilingRadius n)⁻¹) :
    (m : ℝ) * (C * Real.exp ((3 - slope) * L - 3 * a - ceilingTime n) *
      (Real.sqrt (2 * Real.pi * ceilingTime n))⁻¹ * (2 * L / ceilingTime n)) ≤
    ceilingCoeff C A * L * Real.exp ((3 - slope) * L - 3 * a) * ceilingWeight n := by
  calc
    _ ≤ (A * (ceilingRadius n)⁻¹) *
        (C * Real.exp ((3 - slope) * L - 3 * a - ceilingTime n) *
        (Real.sqrt (2 * Real.pi * ceilingTime n))⁻¹ * (2 * L / ceilingTime n)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (C * A * ((ceilingRadius n)⁻¹ * Real.exp (-ceilingTime n))) *
        Real.exp ((3 - slope) * L - 3 * a) *
        ((Real.sqrt (2 * Real.pi * ceilingTime n))⁻¹ * (2 * L / ceilingTime n)) := by
      rw [show (3 - slope) * L - 3 * a - (ceilingTime n : ℝ) =
        ((3 - slope) * L - 3 * a) + (-(ceilingTime n : ℝ)) by ring, Real.exp_add]
      ring
    _ = _ := by rw [ceilingRadius_cancel, ceiling_density]; unfold ceilingCoeff; ring

lemma measure_union_fin_le (P : Measure Ω) (m : ℕ)
    (E : Fin m → Set Ω) {q : ℝ}
    (hq : ∀ i, P (E i) ≤ ENNReal.ofReal q) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((m : ℝ) * q) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _i : Fin m, ENNReal.ofReal q := ENNReal.tsum_le_tsum hq
    _ = _ := by
      rw [tsum_fintype]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      simp

/-- The union of all barrier-respecting failing cells has a finite bound. -/
theorem ceiling_union_tail (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hcard : ∀ n, (m n : ℝ) ≤ A * (ceilingRadius n)⁻¹) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 0 ≤ L → ∀ a : ℝ,
      P (⋃ n, ⋃ i, ceilingCell H n (w n i) L a) ≤
        ENNReal.ofReal (D * L * Real.exp ((3 - slope) * L - 3 * a)) := by
  obtain ⟨C, hC, hc⟩ := circle_cell_tail hh hH hm
  have hd : 0 ≤ ceilingCoeff C A := by unfold ceilingCoeff; positivity
  refine ⟨ceilingCoeff C A * ∑' n, ceilingWeight n, mul_nonneg hd
    (tsum_nonneg ceilingWeight_nonneg), fun L hL a => ?_⟩
  have hn : ∀ n, P (⋃ i, ceilingCell H n (w n i) L a) ≤
      ENNReal.ofReal (ceilingCoeff C A * L * Real.exp ((3 - slope) * L - 3 * a) * ceilingWeight n) := by
    intro n
    apply (measure_union_fin_le P (m n) _ (fun i =>
      hc _ (ceilingRadius_pos n) (w n i) (ceilingTime n) (ceilingTime_pos n)
        (ceilingRadius_time n) L hL a)).trans
    exact ENNReal.ofReal_le_ofReal (ceiling_counted_tail hC hA hL n (m n) (hcard n))
  calc
    _ ≤ ∑' n, P (⋃ i, ceilingCell H n (w n i) L a) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal
        (ceilingCoeff C A * L * Real.exp ((3 - slope) * L - 3 * a) * ceilingWeight n) :=
      ENNReal.tsum_le_tsum hn
    _ = ENNReal.ofReal (∑' n,
        ceilingCoeff C A * L * Real.exp ((3 - slope) * L - 3 * a) * ceilingWeight n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (ceilingWeight_nonneg n))
        (summable_ceilingWeight.mul_left _)).symm
    _ = _ := by rw [tsum_mul_left]; congr 1; ring

end CriticalFK.P05.Boundary
