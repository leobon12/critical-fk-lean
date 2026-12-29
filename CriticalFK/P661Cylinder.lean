import CriticalFK.P661Repair
import CriticalFK.P444

/-! P661: evaluation and stopping of paths at a time where the limit does not jump are continuous in J1. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S12

theorem tendsto_eval {w : ℕ → SidePath} {x : SidePath} (hw : Tendsto w atTop (𝓝 x)) {h : ℝ≥0}
    (hc : ContinuousAt (fun t => x t) h) : Tendsto (fun j => w j h) atTop (𝓝 (x h)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 hc (η / 2) (half_pos hη)
  let ε := min (min (η / 4) (ρ / 2)) 1
  have hε : 0 < ε := by positivity
  have e1 : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hw ε hε (h + 1)] with j ⟨l, h2, h3⟩
  have h4 := abs_le.1 (h2 (l.symm h))
  rw [l.apply_symm_apply] at h4
  have h5 : l.symm h ≤ h + 1 := by
    have : ε ≤ 1 := min_le_right _ _
    rw [← NNReal.coe_le_coe]; push_cast; linarith [h4.1]
  have h6 := h3 _ h5
  rw [l.apply_symm_apply] at h6
  have h7 : dist (x (l.symm h)) (x h) < η / 2 := h1 (by
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith [h4.1, h4.2])
  calc dist (w j h) (x h) ≤ _ := dist_triangle _ (x (l.symm h)) _
    _ < η := by linarith

theorem tendsto_cylinder {w : ℕ → SidePath} {x : SidePath} (hw : Tendsto w atTop (𝓝 x)) {h : ℝ≥0}
    (hc : ContinuousAt (fun t => x t) h) : Tendsto (fun j => cylinderPath (w j) h) atTop (𝓝 (cylinderPath x h)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro η hη T
  rcases eq_or_ne h 0 with rfl | hh
  · filter_upwards [(Metric.tendsto_nhds.1 (tendsto_eval hw hc)) η hη] with j hj
    refine ⟨OrderIso.refl _, fun t => by simp [hη.le], fun t _ => ?_⟩
    simp only [P444.cylinderPath_eval, zero_mul]
    exact hj.le
  have hh : 0 < h := pos_iff_ne_zero.2 hh
  have hh' : (0 : ℝ) < h := hh
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 hc (η / 4) (by positivity)
  let ε : ℝ := min (min (η / 4) (ρ / 4)) (min (min 1 (h / 4)) (η * h))
  have hε : 0 < ε := by positivity
  have e1 : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e4 : ε ≤ h / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e5 : ε ≤ η * h := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hw ε hε (h + 1)] with j ⟨l, h2, h3⟩
  let g : ℝ≥0 := h - Real.toNNReal (2 * ε)
  have hg : (g : ℝ) = h - 2 * ε := by
    rw [NNReal.coe_sub, Real.coe_toNNReal _ (by positivity)]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  let s : ℝ≥0 ≃o ℝ≥0 := OrderIso.mulLeft₀ h hh
  have hs : ∀ u, s u = h * u := fun _ => rfl
  have hsi : ∀ u, h * s.symm u = u := fun u => (hs _).symm.trans (s.apply_symm_apply u)
  let m : ℝ≥0 ≃o ℝ≥0 := (s.trans l).trans s.symm
  have hm : ∀ u, h * m u = l (h * u) := fun u => hsi _
  let U : ℝ≥0 := s.symm g
  have hU : h * U = g := hsi g
  have hmU : ∀ u, |(m u : ℝ) - u| ≤ η := fun u => by
    have a1 := h2 (h * u)
    rw [← hm u] at a1
    push_cast at a1
    rw [← mul_sub, abs_mul, abs_of_pos hh'] at a1
    exact le_of_mul_le_mul_left (a1.trans (e5.trans_eq (mul_comm _ _))) hh'
  -- values of the finite path close to the time `h`
  have near : ∀ r : ℝ≥0, l g ≤ r → r ≤ h → dist (w j r) (x h) ≤ η / 2 := fun r r1 r2 => by
    have a1 : g ≤ l.symm r := by rw [← l.le_iff_le, l.apply_symm_apply]; exact r1
    have a2 := abs_le.1 (h2 (l.symm r))
    rw [l.apply_symm_apply] at a2
    have a3 : (r : ℝ) ≤ h := r2
    have a4 : (g : ℝ) ≤ l.symm r := a1
    have a5 := h3 (l.symm r) (by rw [← NNReal.coe_le_coe]; push_cast; linarith [a2.1])
    rw [l.apply_symm_apply] at a5
    have a6 : dist (x (l.symm r)) (x h) < η / 4 := h1 (by
      rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith [a2.1, a2.2])
    calc dist (w j r) (x h) ≤ _ := dist_triangle _ (x (l.symm r)) _
      _ ≤ η / 2 := by linarith
  have near' : ∀ r : ℝ≥0, g ≤ r → r ≤ h → dist (x r) (x h) ≤ η / 4 := fun r r1 r2 => by
    have a3 : (r : ℝ) ≤ h := r2
    have a4 : (g : ℝ) ≤ r := r1
    exact (h1 (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)).le
  have lg : l g ≤ h := by
    have := (abs_le.1 (h2 g)).2
    rw [← NNReal.coe_le_coe]; linarith
  have gh : g ≤ h := by rw [← NNReal.coe_le_coe]; linarith
  refine ⟨GMCTilings.truncIso m U, GMCTilings.abs_truncIso_sub_le fun u _ => hmU u, fun u _ => ?_⟩
  simp only [P444.cylinderPath_eval, GMCTilings.truncIso_apply]
  rcases le_total u U with hu | hu
  · rw [GMCTilings.truncFun_of_le _ hu]
    have b1 : h * u ≤ g := hU ▸ mul_le_mul_of_nonneg_left hu zero_le
    have b2 : l (h * u) ≤ h := (l.monotone b1).trans lg
    have b3 : m u ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hh
      rw [hm, mul_one]; exact b2
    have b4 : u ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact b1.trans gh) hh
    rw [min_eq_left b3, min_eq_left b4, hm]
    exact (h3 _ (b1.trans (gh.trans le_self_add))).trans (e1.trans (by linarith))
  · rw [GMCTilings.truncFun_of_ge _ hu]
    have c1 : g ≤ h * min u 1 := by
      rw [mul_min_of_nonneg _ _ zero_le, mul_one]
      exact le_min (hU ▸ mul_le_mul_of_nonneg_left hu zero_le) gh
    have c2 : l g ≤ h * min (m U + (u - U)) 1 := by
      rw [mul_min_of_nonneg _ _ zero_le, mul_one]
      refine le_min ?_ lg
      rw [mul_add, hm, hU]; exact le_self_add
    have c3 : ∀ r : ℝ≥0, h * min r 1 ≤ h := fun r => by
      simpa using mul_le_mul_of_nonneg_left (min_le_right r 1) (zero_le (a := h))
    have d1 := near _ c2 (c3 _)
    have d2 := near' _ c1 (c3 _)
    rw [dist_comm] at d2
    calc _ ≤ _ := dist_triangle _ (x h) _
      _ ≤ η := by linarith

end CriticalFK.P661
