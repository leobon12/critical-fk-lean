import CriticalFK.P96Init
import CriticalFK.P96Ballot
import CriticalFK.P05CeilingSeries

/-! P96. The continuous-time barrier for whole-plane circle averages with real centres: slope `√2`
is critical, the union over all cells costs a polynomial factor of degree one only. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric LQGMetric.CircleAvg DFGPS

namespace CriticalFK.P96
open CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- failure somewhere near `w` in block `n`, after survival of `w` -/
def cell (hH : IsCircleAvgVersion h P H) (n : ℕ) (w : ℂ) (b : ℝ) : Set Ω :=
  {ω | (-radialPath hH w ω, blockSup H (ceilingRadius n) w 1 ω) ∈
    cellSet √2 (b + 1 - (H 1 w ω - H 4 0 ω)) (b - (H 1 w ω - H 4 0 ω)) (ceilingTime n)}

theorem cell_le (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ b : ℝ, 0 ≤ b →
      P (cell hH n w b) ≤ ENNReal.ofReal
        (K * ((b + 1) * Real.exp (-√2 * b)) *
          (Real.exp (-(ceilingTime n : ℝ)) * ceilingWeight n)) := by
  have := hh.gaussian.isProbabilityMeasure
  obtain ⟨C, hC, hM⟩ := blockSup_exp_moment hh hH hm 1
  set k := 2 / (Real.sqrt (2 * Real.pi * Real.log 2) * Real.log 2)
  have hk : 0 ≤ k := by positivity
  set D := 2 * Real.exp (4 * (√2 + 1) ^ 2)
  have hs2 : (√2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨C * Real.exp 1 * k * D, by positivity, fun n w hw b hb => ?_⟩
  have hρ := ceilingRadius_pos n
  have hB : Measurable (fun ω => -radialPath hH w ω) :=
    ContinuousMap.measurable_iff_eval.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp (measurable_radialPath hH hm w)).neg
  have hV := blockSup_measurable hH hm hρ w 1
  have hMV : ∫⁻ ω, ENNReal.ofReal (Real.exp ((√2 + 1) * blockSup H (ceilingRadius n) w 1 ω)) ∂P ≤
      ENNReal.ofReal C := by
    refine (lintegral_mono fun ω => ?_).trans (hM _ hρ w)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have := blockSup_nonneg hH hρ w 1 ω
    nlinarith
  have hc := cell_random hB (map_neg_radialPath hh hH hm w) (Real.sqrt_nonneg 2) hV hC hMV
    (ceilingTime_pos n) (blockSup_independent_stopped_path hh hH hρ w _ (ceilingRadius_time n))
    ((hm 1 one_pos w).sub (hm 4 (by norm_num) 0))
    (start_indep hh hH hρ w hw _ (ceilingRadius_time n)) (start_moment hh hH w hw (√2 + 1)) hb
  refine hc.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hd := ceiling_density n (b + 1)
  have he : Real.exp (1 - √2 * b - √2 ^ 2 * (ceilingTime n : ℝ) / 2) =
      Real.exp 1 * Real.exp (-√2 * b) * Real.exp (-(ceilingTime n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.sq_sqrt (by norm_num)]; congr 1; ring
  rw [he]
  calc _ = C * (Real.exp 1 * Real.exp (-√2 * b) * Real.exp (-(ceilingTime n : ℝ))) *
        ((Real.sqrt (2 * Real.pi * (ceilingTime n : ℝ)))⁻¹ *
          (2 * (b + 1) / (ceilingTime n : ℝ))) * D := by ring
    _ = _ := by rw [hd]; ring

/-- a net of `O(1/ρ)` points of the interval `[-1,1]` -/
lemma interval_net {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m → ℝ, (m : ℝ) ≤ 3 * ρ⁻¹ ∧ (∀ i, w i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ∃ i, |x - w i| ≤ ρ := by
  set m : ℕ := ⌈2 / ρ⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hstep : 2 / (m : ℝ) ≤ ρ := by
    have h := Nat.le_ceil (2 / ρ)
    rw [div_le_iff₀ hρ] at h
    rw [div_le_iff₀ hmR]; linarith
  refine ⟨m, fun i => -1 + (i : ℝ) * (2 / m), ?_, fun i => ?_, fun x hx => ?_⟩
  · have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / ρ)).le
    have hr : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
    rw [div_eq_mul_inv] at h
    change (m : ℝ) ≤ _ at h
    linarith
  · have hi : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    have h2 : (i : ℝ) * (2 / m) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hmR]; nlinarith
    have h3 : 0 ≤ (i : ℝ) * (2 / m) := by positivity
    constructor <;> linarith
  · have hy : 0 ≤ (x + 1) / (2 / m) := div_nonneg (by linarith [hx.1]) (by positivity)
    have h2m : (0 : ℝ) < 2 / m := by positivity
    by_cases hlt : x < 1
    · have hf : ⌊(x + 1) / (2 / m)⌋₊ < m := by
        rw [Nat.floor_lt hy, div_lt_iff₀ h2m]
        rw [mul_div_cancel₀ _ hmR.ne']; linarith
      refine ⟨⟨_, hf⟩, ?_⟩
      have a1 := Nat.floor_le hy
      have a2 := (Nat.lt_floor_add_one ((x + 1) / (2 / m))).le
      rw [le_div_iff₀ h2m] at a1
      rw [div_le_iff₀ h2m] at a2
      rw [abs_le]
      constructor <;> simp only <;> nlinarith
    · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.1 hlt)
      refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_⟩
      have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      have e2 : x - (-1 + ((m - 1 : ℕ) : ℝ) * (2 / m)) = 2 / m := by
        rw [e, hx1]; field_simp; ring
      simp only
      rw [e2, abs_of_pos h2m]
      exact hstep

lemma radius_cancel (n : ℕ) :
    (ceilingRadius n)⁻¹ * Real.exp (-(ceilingTime n : ℝ)) = 4 := by
  rw [← ceilingRadius_time n]
  field_simp [(ceilingRadius_pos n).ne']

/-- **All cells.** -/
theorem cells_le (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → ℝ)
    (hcard : ∀ n, (m n : ℝ) ≤ 3 * (ceilingRadius n)⁻¹) (hw : ∀ n i, w n i ∈ Icc (-1 : ℝ) 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 ≤ b →
      P (⋃ n, ⋃ i, cell hH n (w n i : ℂ) b) ≤
        ENNReal.ofReal (K * ((b + 1) * Real.exp (-√2 * b))) := by
  obtain ⟨K, hK, hc⟩ := cell_le hh hH hm
  refine ⟨12 * K * ∑' n, ceilingWeight n,
    mul_nonneg (by positivity) (tsum_nonneg ceilingWeight_nonneg), fun b hb => ?_⟩
  set q := (b + 1) * Real.exp (-√2 * b)
  have hq : 0 ≤ q := by positivity
  have hn : ∀ n, P (⋃ i, cell hH n (w n i : ℂ) b) ≤
      ENNReal.ofReal (12 * K * q * ceilingWeight n) := by
    intro n
    have hW := ceilingWeight_nonneg n
    calc _ ≤ ∑ i, P (cell hH n (w n i : ℂ) b) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (m n), ENNReal.ofReal
          (K * q * (Real.exp (-(ceilingTime n : ℝ)) * ceilingWeight n)) := by
          refine Finset.sum_le_sum fun i _ => hc n _ ?_ b hb
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 (hw n i)
      _ = ENNReal.ofReal ((m n : ℝ) *
          (K * q * (Real.exp (-(ceilingTime n : ℝ)) * ceilingWeight n))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ (3 * (ceilingRadius n)⁻¹) *
                (K * q * (Real.exp (-(ceilingTime n : ℝ)) * ceilingWeight n)) :=
                mul_le_mul_of_nonneg_right (hcard n) (by positivity)
            _ = 3 * K * q * ceilingWeight n *
                ((ceilingRadius n)⁻¹ * Real.exp (-(ceilingTime n : ℝ))) := by ring
            _ = _ := by rw [radius_cancel]; ring
  calc _ ≤ ∑' n, P (⋃ i, cell hH n (w n i : ℂ) b) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (12 * K * q * ceilingWeight n) := ENNReal.tsum_le_tsum hn
    _ = ENNReal.ofReal (∑' n, 12 * K * q * ceilingWeight n) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (by positivity) (ceilingWeight_nonneg n))
        (summable_ceilingWeight.mul_left _)).symm
    _ = _ := by rw [tsum_mul_left]; congr 1; ring

end CriticalFK.P96
