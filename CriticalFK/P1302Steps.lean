import CriticalFK.P1302Lattice
import CriticalFK.P1302BlockMass
import CriticalFK.P1297Endpoints
import CriticalFK.P33Paper
import CriticalFK.P393
import CriticalFK.P161
import CriticalFK.P73Proofs

/-! P1302: endpoints of the raw walk with a random duration. Long durations have a bounded density at
scale P (local limit theorem of P33), short durations have a small total mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

theorem raw_law : S08.E5_1 := P161.E5_1_of P73.E3_3_of

theorem endpoint_probability (n : ℕ) : IsProbabilityMeasure (S12.endpointLaw n) := by
  have := P1297.rawMove_probability raw_law
  unfold S12.endpointLaw S08.rawWordLaw
  exact ⟨by rw [Measure.map_apply Measurable.of_discrete .univ, preimage_univ, measure_univ]⟩

/-- One more step does not raise the maximum of the point masses. -/
theorem endpoint_succ_le {n : ℕ} {s : ℝ≥0∞} (h : ∀ z, S12.endpointLaw n {z} ≤ s)
    (z : S12.IntegerEndpoint) : S12.endpointLaw (n+1) {z} ≤ s := by
  have := P1297.rawMove_probability raw_law
  set μ := S08.rawMoveLaw S03.cStar S03.f S03.gTilde
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have h0 : ∀ n z, S12.endpointLaw n {z} =
      Measure.pi (fun _ : Fin n => μ) {w | S12.integerEndpoint w = z} := fun n z => by
    rw [S12.endpointLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]; rfl
  rw [h0, ← h1.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    Measure.prod_apply MeasurableSet.of_discrete]
  calc _ ≤ ∫⁻ _, s ∂μ := by
        refine lintegral_mono fun a => ?_
        let d : S12.IntegerEndpoint := match a.1 with | .left => (a.2,0) | .right => (0,a.2)
        refine le_trans (measure_mono ?_) ((h0 n (z - d)).symm.le.trans (h _))
        intro w hw
        change S12.integerEndpoint (Fin.insertNth 0 a w) = z at hw
        change S12.integerEndpoint w = z - d
        rw [← hw, eq_sub_iff_add_eq']
        simp only [S12.integerEndpoint, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero,
          Fin.cons_succ]
        rfl
    _ = s := by simp

theorem cauchy_le {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) :
    S12.cauchyPairDensity t z ≤ (1 / t) ^ 2 := by
  have h : ∀ x : ℝ, 0 ≤ F05.cauchyDensity (Real.pi * t / 2) x ∧
      F05.cauchyDensity (Real.pi * t / 2) x ≤ 1 / t := by
    intro x
    have hp := Real.pi_gt_three
    unfold F05.cauchyDensity
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) ht]
    have : (Real.pi * t/2) * t ≤ Real.pi * (Real.pi * t/2)^2 := by
      have h1 : 1 ≤ Real.pi ^ 2 / 2 := by nlinarith
      calc (Real.pi * t/2) * t = (Real.pi * t^2/2) * 1 := by ring
        _ ≤ (Real.pi * t^2/2) * (Real.pi^2/2) := by gcongr
        _ = _ := by ring
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg x)]
  rw [S12.cauchyPairDensity, sq]
  exact mul_le_mul (h _).2 (h _).2 (h _).1 (by positivity)

/-- Uniform bound of the endpoint masses for all durations from η units on. -/
theorem long_steps {η : ℝ} (hη : 0 < η) : ∃ B P₀ : ℝ, 0 < B ∧ ∀ P ≥ P₀, 1 < P →
    ∀ n ≥ S12.stepCount P η, ∀ z, S12.endpointLaw n {z} ≤ ENNReal.ofReal (B / P ^ 2) := by
  obtain ⟨P₀, H⟩ := P33.joint_local_limit_time (P393.logTail_of P73.E3_3_of) hη
    (by linarith : η < 2*η) one_pos
  refine ⟨(1/η)^2 + 1, P₀, by positivity, fun P hP h1 n hn => ?_⟩
  have hP0 : 0 < P ^ 2 := by positivity
  induction n, hn using Nat.le_induction with
  | base =>
    intro z
    have := endpoint_probability (S12.stepCount P η)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (S12.endpointLaw (S12.stepCount P η)) {z}),
      P33.endpointLaw_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hP0]
    have h2 := (abs_lt.1 (H P hP h1 η ⟨le_rfl, by linarith⟩ z)).2
    have h3 := cauchy_le hη (S12.scaledEndpoint P z)
    linarith
  | succ n _ ih => exact endpoint_succ_le ih

/-- Endpoint mass with the random duration of the reference. -/
def greenMass (P : ℝ) (z : S12.IntegerEndpoint) : ℝ≥0∞ :=
  ∑' n, S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n {z}

/-- Its part from durations below η units. -/
def shortMass (η P : ℝ) (z : S12.IntegerEndpoint) : ℝ≥0∞ :=
  ∑' n, if n < S12.stepCount P η then
    S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n {z} else 0

theorem endpoint_sum (n : ℕ) : ∑' z, S12.endpointLaw n {z} = 1 := by
  have := endpoint_probability n
  rw [← measure_univ (μ := S12.endpointLaw n)]
  exact (Measure.tsum_indicator_apply_singleton (S12.endpointLaw n) univ .univ).symm ▸
    tsum_congr fun z => by simp

theorem green_sum {P : ℝ} (hP : 1 < P) :
    ∑' z, greenMass P z ≤ ENNReal.ofReal (10 * F05.peelingTime P) := by
  unfold greenMass
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, endpoint_sum, mul_one]
  exact count_sum_le (one_le_peelingTime hP)

theorem count_le_one (S : ℝ) (n : ℕ) : S13.positiveCountMass S n ≤ 1 := by
  unfold S13.positiveCountMass
  split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ((n:ℝ)/S)]))

theorem short_sum {η P : ℝ} (hη : 0 ≤ η) (hP : 1 < P) :
    ∑' z, shortMass η P z ≤ ENNReal.ofReal (η * F05.peelingTime P) := by
  unfold shortMass
  rw [ENNReal.tsum_comm]
  have hT := peelingTime_pos hP
  calc _ ≤ ∑' n, if n < S12.stepCount P η then (1:ℝ≥0∞) else 0 := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs
        · rw [ENNReal.tsum_mul_left, endpoint_sum, mul_one]; exact count_le_one _ _
        · simp
    _ = (S12.stepCount P η : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range (S12.stepCount P η)) (fun n hn => by
          simpa using hn)]
        rw [Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.1 hn)]
        simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact Nat.floor_le (by positivity)

/-- Pointwise: a bounded part and the short part. -/
theorem green_split {η P B : ℝ} (hP : 1 < P)
    (hB : ∀ n ≥ S12.stepCount P η, ∀ z, S12.endpointLaw n {z} ≤ ENNReal.ofReal (B / P ^ 2))
    (z : S12.IntegerEndpoint) :
    greenMass P z ≤ ENNReal.ofReal (10 * F05.peelingTime P) * ENNReal.ofReal (B / P ^ 2) +
      shortMass η P z := by
  calc greenMass P z ≤ ∑' n, (S13.positiveCountMass (F05.peelingTime P) n *
          ENNReal.ofReal (B / P ^ 2) + if n < S12.stepCount P η then
            S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n {z} else 0) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h
        · exact le_add_self
        · rw [add_zero]; gcongr; exact hB n (not_lt.1 h) z
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        gcongr
        exacts [count_sum_le (one_le_peelingTime hP), le_rfl]

end CriticalFK.P1302
