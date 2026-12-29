import CriticalFK.P1298Plan
import CriticalFK.P1429Product

/-! One nuisance sweep: the scaled layer has mass at most a constant, uniformly in the endpoint,
and so has its limit. The product over all sweeps, with a point mass for a retained sweep. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429
open I01 P1298

theorem peelingTime_ge {P : ℝ} (hP : 2 ≤ P) : 1 ≤ F05.peelingTime P := by
  have h2 : 0 < Real.log P := Real.log_pos (by linarith)
  have h3 := Real.log_le_self (show 0 ≤ P by linarith)
  unfold F05.peelingTime
  rw [le_div_iff₀ h2, one_mul]
  have h4 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- Mass of one word in a layer. -/
def layerMass (m : ℕ) (P : ℝ) (z : ℤ × ℤ) (w : List S08.RawMove) : ℝ≥0∞ :=
  if wordEndpoint w = z then
    ENNReal.ofReal (P ^ 2 / F05.peelingTime P) *
      S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w *
      ENNReal.ofReal (timeCut m ((w.length : ℝ) / F05.peelingTime P)) else 0

theorem timeCut_support {m : ℕ} {t : ℝ} (h : timeCut m t ≠ 0) :
    1 / ((m : ℝ) + 1) ≤ t ∧ t ≤ 2 * ((m : ℝ) + 1) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  constructor
  · by_contra hn
    push Not at hn
    rw [lt_div_iff₀ hm] at hn
    refine h ?_
    rw [timeCut, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
  · by_contra hn
    push Not at hn
    have : 2 < t / ((m : ℝ) + 1) := (lt_div_iff₀ hm).2 hn
    refine h ?_
    rw [timeCut, max_eq_left (b := min 1 (2 - t / ((m : ℝ) + 1)))
      ((min_le_right _ _).trans (by linarith)), mul_zero]

/-- The endpoint bound C/P² and the duration cutoff bound the mass of a layer. -/
theorem layer_bound (h2 : P1298.Gap2) (m : ℕ) : ∃ B P₀ : ℝ, 0 ≤ B ∧ ∀ P ≥ P₀, 2 ≤ P →
    ∀ z, sweepLayer m P z univ ≤ ENNReal.ofReal B := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  obtain ⟨C, P₀, hC⟩ := h2 (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨max C 0 * (2 * ((m : ℝ) + 1) + 1), P₀, by positivity, fun P hP hP2 z => ?_⟩
  set T := F05.peelingTime P with hTdef
  have hT : 1 ≤ T := peelingTime_ge hP2
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  have h1 : sweepLayer m P z univ = ∑' w, layerMass m P z w := by
    rw [sweepLayer, Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr fun w => by
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; rfl
  have h3 : ∀ w, layerMass m P z w = ∑' n : ℕ, ENNReal.ofReal (P ^ 2 / T) *
      S13.positiveCountMass T n * ENNReal.ofReal (timeCut m ((n : ℝ) / T)) *
      (if w.length = n ∧ wordEndpoint w = z then P1297.rawWordWeight w else 0) := by
    intro w
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    simp only [layerMass, true_and]
    split_ifs
    · ring
    · simp
  rw [h1]
  simp_rw [h3]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, P1297.rawWords_endpoint_sum raw_law]
  let N : ℕ := ⌊2 * ((m : ℝ) + 1) * T⌋₊
  have hterm : ∀ n : ℕ, ENNReal.ofReal (P ^ 2 / T) * S13.positiveCountMass T n *
      ENNReal.ofReal (timeCut m ((n : ℝ) / T)) * S12.endpointLaw n {z} ≤
      if n ∈ Finset.range (N + 1) then ENNReal.ofReal (max C 0 / T) else 0 := by
    intro n
    by_cases hz : timeCut m ((n : ℝ) / T) = 0
    · simp [hz]
    obtain ⟨a1, a2⟩ := timeCut_support hz
    rw [le_div_iff₀ hT0] at a1
    rw [div_le_iff₀ hT0] at a2
    rw [ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor a2)))]
    have b1 : S13.positiveCountMass T n ≤ 1 := by
      unfold S13.positiveCountMass
      split_ifs
      · exact zero_le
      · rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
        nlinarith [sq_nonneg ((n : ℝ) / T - 1)]
    have b2 : ENNReal.ofReal (timeCut m ((n : ℝ) / T)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (timeCut_mem _ _).2
    have b3 : S12.endpointLaw n {z} ≤ ENNReal.ofReal (max C 0 / P ^ 2) :=
      (hC P hP (by linarith) n a1 z).trans (ENNReal.ofReal_le_ofReal (by
        gcongr; exact le_max_left _ _))
    calc _ ≤ ENNReal.ofReal (P ^ 2 / T) * 1 * 1 * ENNReal.ofReal (max C 0 / P ^ 2) := by
          gcongr
      _ = _ := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => ite_eq_right hn,
    Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN : ((N + 1 : ℕ) : ℝ) ≤ (2 * ((m : ℝ) + 1) + 1) * T := by
    have := Nat.floor_le (show 0 ≤ 2 * ((m : ℝ) + 1) * T by positivity)
    push_cast; linarith
  calc _ ≤ (2 * ((m : ℝ) + 1) + 1) * T * (max C 0 / T) := by gcongr
    _ = _ := by field_simp

/-- The family κ of Gap1 for the cutoff m. -/
def IsSweepLimit (m : ℕ) (κ : ℝ × ℝ → Measure (ℝ × S12.SidePath)) : Prop :=
  (∀ ζ, κ ζ univ ≠ 0) ∧
    (∀ (ζ : ℕ → ℝ × ℝ) (ζ₀ : ℝ × ℝ), Tendsto ζ atTop (𝓝 ζ₀) →
      S03.WeakLimit (fun j => κ (ζ j)) (κ ζ₀)) ∧
    ∀ (P : ℕ → ℝ) (z : ℕ → ℤ × ℤ) (ζ : ℝ × ℝ), (∀ j, 1 < P j) → Tendsto P atTop atTop →
      Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 ζ) →
      S03.WeakLimit (fun j => sweepLayer m (P j) (z j)) (κ ζ)

theorem floor_scaled (x : ℝ) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun j => (⌊x * P j⌋ : ℝ) / P j) atTop (𝓝 x) := by
  have h : Tendsto (fun j => x - 1 / P j) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (hP.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, one_div, inv_mul_cancel₀ hj.ne']
    linarith [Int.sub_one_lt_floor (x * P j)]
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj]; exact Int.floor_le _

theorem limit_bound {m : ℕ} {κ : ℝ × ℝ → Measure (ℝ × S12.SidePath)} (hκ : IsSweepLimit m κ)
    {B P₀ : ℝ} (hB : ∀ P ≥ P₀, 2 ≤ P → ∀ z, sweepLayer m P z univ ≤ ENNReal.ofReal B)
    (hB0 : 0 ≤ B) (ζ : ℝ × ℝ) : κ ζ univ ≤ ENNReal.ofReal B := by
  let P : ℕ → ℝ := fun j => max P₀ 2 + j
  have hP : Tendsto P atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hP2 : ∀ j, max P₀ 2 ≤ P j := fun j => by
    have := j.cast_nonneg (α := ℝ); simp only [P]; linarith
  have h := hκ.2.2 P (fun j => (⌊ζ.1 * P j⌋, ⌊ζ.2 * P j⌋)) ζ
    (fun j => by linarith [hP2 j, le_max_right P₀ 2]) hP
    ((floor_scaled ζ.1 hP).prodMk_nhds (floor_scaled ζ.2 hP))
  have := h.1
  have := h.2.1
  have h1 := h.2.2 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
  have h2 : (κ ζ).real univ ≤ B := le_of_tendsto' h1 fun j =>
    ENNReal.toReal_le_of_le_ofReal hB0
      (hB _ ((le_max_left _ _).trans (hP2 j)) ((le_max_right _ _).trans (hP2 j)) _)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB0).2 h2

end CriticalFK.P1429
