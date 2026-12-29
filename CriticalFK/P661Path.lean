import CriticalFK.P661Repair
import CriticalFK.P488Paths

/-! P661: the scaled side lengths of a caller converge in J1 on the whole time axis, and the lifetimes converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 F14

/-- The limit path of a cell of length `L`: the path of the unit disk in the units of the root, zero after its end. -/
def limPath (v : S07.CornerPath) (L : ℝ) : S12.SidePath where
  toFun t := WithLp.toLp 2 ![L * (v.2.val (Real.toNNReal L⁻¹ * t)).1, L * (v.2.val (Real.toNNReal L⁻¹ * t)).2]
  cadlag := by
    have h : IsCadlag fun t : ℝ≥0 => v.2.val (Real.toNNReal L⁻¹ * t) :=
      v.2.property.comp_of_monotone_of_continuous (fun a b h => mul_le_mul_of_nonneg_left h zero_le) (by fun_prop)
    exact h.continuous_comp (g := fun p : ℝ × ℝ => (WithLp.toLp 2 ![L * p.1, L * p.2] : EuclideanSpace ℝ (Fin 2)))
      (by fun_prop)

theorem dist_vec (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) ≤ |a - c| + |b - d| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a - c)) (abs_nonneg (b - d)), sq_abs (a - c), sq_abs (b - d)]

/-- The end of a regular path is small. -/
theorem end_small {v : S07.CornerPath} (hv : S07.CornerRegular v) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u : ℝ≥0, v.1.toReal - δ < u → |(v.2.val u).1| ≤ η ∧ |(v.2.val u).2| ≤ η := by
  obtain ⟨h0, h1, h2, h3, -, h4, -⟩ := hv
  have hx : v.1 = v.1.toNNReal := (ENNReal.coe_toNNReal h1.ne).symm
  have hp : 0 < v.1.toNNReal := ENNReal.toNNReal_pos h0.ne' h1.ne
  obtain ⟨c, hc, h5⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hp).1 (h2.eventually (gt_mem_nhds hη))
  have hc' : (c : ℝ) < v.1.toReal := by rw [← ENNReal.coe_toNNReal_eq_toReal]; exact_mod_cast hc
  refine ⟨v.1.toReal - c, sub_pos.2 hc', fun u hu => ?_⟩
  have hu' : c < u := by exact_mod_cast (by linarith : (c : ℝ) < u)
  rcases lt_or_ge u v.1.toNNReal with h6 | h6
  · have h7 : (v.2.val u).1 + (v.2.val u).2 < η := h5 ⟨hu', h6⟩
    have h8 := h3 u (by rw [hx]; exact_mod_cast h6)
    have h9 : 0 < (v.2.val u).1 := h8.1
    have h10 : 0 < (v.2.val u).2 := h8.2
    rw [abs_of_pos h9, abs_of_pos h10]
    constructor <;> linarith
  · rw [h4 u (by rw [hx]; exact_mod_cast h6)]
    simp [hη.le]

theorem path_bounded {v : S07.CornerPath} (hv : S07.CornerRegular v) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ≥0, |(v.2.val u).1| ≤ B ∧ |(v.2.val u).2| ≤ B := by
  obtain ⟨M, -, hM⟩ := (limPath v 1).exists_bound v.1.toNNReal
  refine ⟨max M 1, by positivity, fun u => ?_⟩
  rcases le_or_gt u v.1.toNNReal with h | h
  · have h1 := hM u h
    have e : limPath v 1 u = WithLp.toLp 2 ![(v.2.val u).1, (v.2.val u).2] := by
      change WithLp.toLp 2 ![1 * (v.2.val (Real.toNNReal 1⁻¹ * u)).1, 1 * (v.2.val (Real.toNNReal 1⁻¹ * u)).2] = _
      simp
    rw [e] at h1
    have h3 : ∀ i, |(![(v.2.val u).1, (v.2.val u).2] : Fin 2 → ℝ) i| ≤ M := fun i =>
      (PiLp.norm_apply_le (WithLp.toLp 2 ![(v.2.val u).1, (v.2.val u).2]) i).trans h1
    exact ⟨(h3 0).trans (le_max_left _ _), (h3 1).trans (le_max_left _ _)⟩
  · rw [hv.2.2.2.2.2.1 u (by rw [← ENNReal.coe_toNNReal hv.2.1.ne]; exact_mod_cast h.le)]
    simp

/-- The two clocks. -/
theorem clock_ratio {k : ℕ → ℕ} {P : ℕ → ℝ} {L : ℝ} (hP : Tendsto P atTop atTop)
    (hk : ∀ᶠ j in atTop, 2 ≤ k j) (hL : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 L)) :
    Tendsto (fun j => F05.peelingTime (k j) / F05.peelingTime (P j)) atTop (𝓝 L) := by
  have hlog : Tendsto (fun j => Real.log (P j)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have e : ∀ᶠ j in atTop, F05.peelingTime (k j) / F05.peelingTime (P j) =
      ((k j : ℝ) / P j) * (Real.log (P j) / Real.log (k j)) := by
    filter_upwards [hk, hP.eventually_gt_atTop 1] with j h1 h2
    have h3 : (1 : ℝ) < k j := by exact_mod_cast h1
    have h4 := Real.log_pos h2
    have h5 := Real.log_pos h3
    have h6 : (0 : ℝ) < P j := by linarith
    unfold F05.peelingTime
    field_simp
  refine Tendsto.congr' (e.mono fun _ h => h.symm) ?_
  have hL0 : 0 ≤ L := ge_of_tendsto hL (by
    filter_upwards [hP.eventually_gt_atTop 0] with j h; positivity)
  rcases hL0.eq_or_lt with rfl | hL0
  · have h1 : Tendsto (fun j => 2 * ((k j : ℝ) / P j) + Real.log (P j) / Real.sqrt (P j) * (1 / Real.log 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j => Real.log (P j) / Real.sqrt (P j)) atTop (𝓝 0) := by
        have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero.comp hP
        refine this.congr fun j => ?_
        simp [Real.sqrt_eq_rpow]
      simpa using (hL.const_mul 2).add (h2.mul_const (1 / Real.log 2))
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hk, hP.eventually_gt_atTop 1] with j h1 h2
      have h3 : (1 : ℝ) < k j := by exact_mod_cast h1
      have := Real.log_pos h2; have := Real.log_pos h3
      have : (0 : ℝ) < P j := by linarith
      positivity
    · filter_upwards [hk, hP.eventually_gt_atTop 1] with j h1 h2
      have h3 : (2 : ℝ) ≤ k j := by exact_mod_cast h1
      have h4 := Real.log_pos h2
      have h5 := Real.log_pos (by linarith : (1 : ℝ) < k j)
      have h6 : (0 : ℝ) < P j := by linarith
      have h7 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hs := Real.sqrt_pos.2 h6
      rcases le_total (k j : ℝ) (Real.sqrt (P j)) with h8 | h8
      · have a1 : (k j : ℝ) / P j ≤ 1 / Real.sqrt (P j) := by
          rw [div_le_div_iff₀ h6 hs]
          nlinarith [Real.mul_self_sqrt h6.le]
        have a2 : Real.log (P j) / Real.log (k j) ≤ Real.log (P j) / Real.log 2 :=
          div_le_div_of_nonneg_left h4.le h7 (Real.log_le_log (by norm_num) h3)
        calc _ ≤ 1 / Real.sqrt (P j) * (Real.log (P j) / Real.log 2) := mul_le_mul a1 a2 (by positivity) (by positivity)
          _ = Real.log (P j) / Real.sqrt (P j) * (1 / Real.log 2) := by ring
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · have a2 : Real.log (P j) / Real.log (k j) ≤ 2 := by
          rw [div_le_iff₀ h5]
          have := Real.log_le_log hs h8
          rw [Real.log_sqrt h6.le] at this
          linarith
        calc _ ≤ (k j : ℝ) / P j * 2 := mul_le_mul_of_nonneg_left a2 (by positivity)
          _ = 2 * ((k j : ℝ) / P j) := by ring
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 : Tendsto (fun j => Real.log ((k j : ℝ) / P j) / Real.log (P j)) atTop (𝓝 0) :=
      ((Real.continuousAt_log hL0.ne').tendsto.comp hL).div_atTop hlog
    have h2 : Tendsto (fun j => (1 + Real.log ((k j : ℝ) / P j) / Real.log (P j))⁻¹) atTop (𝓝 1) := by
      simpa using (h1.const_add 1).inv₀ (by norm_num)
    have h3 := hL.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hk, hP.eventually_gt_atTop 1] with j a1 a2
    have a3 : (1 : ℝ) < k j := by exact_mod_cast a1
    have a4 := Real.log_pos a2
    have a6 : (0 : ℝ) < P j := by linarith
    rw [Real.log_div (by linarith) a6.ne']
    congr 1
    rw [sub_div, div_self a4.ne', add_sub_cancel, inv_div]

end CriticalFK.P661
