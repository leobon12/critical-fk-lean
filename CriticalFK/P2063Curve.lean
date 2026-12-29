import CriticalFK.P2063Defs
import CriticalFK.P1491Follow
import CriticalFK.P1711Main
import CriticalFK.P1701Loops
import CriticalFK.P661Path

/-! P2063, the limit side: the rim of the limit disk and the aperture of a jump are simple closed curves in the chart; times and sizes. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 S48 P1491

section Whole
variable {X : StepData} {ψ : ℂ → ST1.Sphere}

theorem label_mem (h : RegularDisk X.disk) (t : ℝ) : X.disk.label t ∈ closedBall (0:ℂ) 1 := by
  have hr : X.disk.1.2 ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using h.1
  have h3 : ‖X.disk.label t‖ = 1 := P91.label_mem _ hr t
  exact mem_closedBall_zero_iff.2 h3.le

theorem whole_curve (h : RegularDisk X.disk) (hc : ContinuousOn ψ (closedBall 0 1)) (hi : InjOn ψ (closedBall 0 1)) :
    ContinuousOn (fun t => ψ (X.disk.label t)) (Icc 0 1) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ψ (X.disk.label s) = ψ (X.disk.label t) → |s - t| = 0 ∨ |s - t| = 1) ∧
    ψ (X.disk.label 0) = ψ (X.disk.label 1) := by
  have hr : X.disk.1.2 ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using h.1
  refine ⟨hc.comp (P91.label_cont one_pos h.2.1 hr).continuousOn fun t _ => label_mem h t, fun a ha b hb he => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := P114.label_eq_int one_pos h.2.1 hr (hi (label_mem h a) (label_mem h b) he)
    have h3 : |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [hm] at h3 ⊢
    have h4 : |m| ≤ 1 := by exact_mod_cast h3
    have h5 : |m| = 0 ∨ |m| = 1 := by have := abs_nonneg m; omega
    rcases h5 with h5 | h5
    · left; exact_mod_cast h5
    · right; exact_mod_cast h5
  · have := P91.label_add_one X.disk.length X.disk.1.2 0
    rw [zero_add] at this
    exact congrArg ψ this.symm

/-- **The aperture of a jump.** -/
theorem kid_curve {n : ℕ} {c : S05.PinchDisk S05.D} (hJ : S07.JordanJump c) (hS : X.map n '' sphere 0 1 = c.image '' Icc 0 c.perimeter)
    (hm : MapsTo (X.map n) (closedBall 0 1) (closedBall 0 1)) (hc : ContinuousOn ψ (closedBall 0 1)) (hi : InjOn ψ (closedBall 0 1)) :
    ContinuousOn (turnCurve ψ c) (Icc 0 1) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, turnCurve ψ c s = turnCurve ψ c t → |s - t| = 0 ∨ |s - t| = 1) ∧ turnCurve ψ c 0 = turnCurve ψ c 1 := by
  have h0 := hJ.1
  have hin : ∀ a ∈ Icc 0 c.perimeter, c.image a ∈ closedBall (0:ℂ) 1 := fun a ha => by
    obtain ⟨u, hu, he⟩ : c.image a ∈ X.map n '' sphere 0 1 := hS ▸ mem_image_of_mem _ ha
    rw [← he]; exact hm (sphere_subset_closedBall hu)
  have hmem : ∀ t ∈ Icc (0:ℝ) 1, (if forward c then t else 1 - t) ∈ Icc (0:ℝ) 1 := fun t ht => by
    split_ifs
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpar : ∀ t ∈ Icc (0:ℝ) 1, (if forward c then t else 1 - t) * c.perimeter ∈ Icc 0 c.perimeter := fun t ht =>
    ⟨mul_nonneg (hmem t ht).1 h0.le, by nlinarith [(hmem t ht).2]⟩
  refine ⟨?_, fun a ha b hb he => ?_, ?_⟩
  · have h1 : ContinuousOn (fun t : ℝ => (if forward c then t else 1 - t) * c.perimeter) (Icc 0 1) := by
      split_ifs <;> fun_prop
    exact hc.comp (hJ.2.1.comp h1 hpar) fun t ht => hin _ (hpar t ht)
  · have h3 := hi (hin _ (hpar a ha)) (hin _ (hpar b hb)) he
    have red1 : ∀ r ∈ Icc (0:ℝ) 1, ∃ r' ∈ Ico (0:ℝ) 1, c.image (r' * c.perimeter) = c.image (r * c.perimeter) ∧ (r' = r ∨ r' = 0 ∧ r = 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with h4 | h4
      · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [h4, zero_mul, one_mul, hJ.2.2.1], .inr ⟨rfl, h4⟩⟩
      · exact ⟨r, ⟨hr.1, h4⟩, rfl, .inl rfl⟩
    have key : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, c.image (p * c.perimeter) = c.image (q * c.perimeter) → |p - q| = 0 ∨ |p - q| = 1 := by
      intro p hp q hq hpq
      obtain ⟨p', hp', e1, c1⟩ := red1 p hp
      obtain ⟨q', hq', e2, c2⟩ := red1 q hq
      have h5 := hJ.2.2.2 (show p' * c.perimeter ∈ Ico 0 c.perimeter from ⟨mul_nonneg hp'.1 h0.le, by nlinarith [hp'.2]⟩)
        (show q' * c.perimeter ∈ Ico 0 c.perimeter from ⟨mul_nonneg hq'.1 h0.le, by nlinarith [hq'.2]⟩) (by rw [e1, e2, hpq])
      have h6 : p' = q' := mul_right_cancel₀ h0.ne' h5
      rcases c1 with rfl | ⟨rfl, rfl⟩ <;> rcases c2 with rfl | ⟨h7, rfl⟩
      · left; rw [h6]; simp
      · right; rw [h6, h7]; norm_num
      · right; rw [← h6]; norm_num
      · left; norm_num
    have h4 := key _ (hmem a ha) _ (hmem b hb) h3
    split_ifs at h4
    · exact h4
    · rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg] at h4; exact h4
  · unfold turnCurve
    split_ifs <;> simp [hJ.2.2.1]
end Whole

/-- The clock `ρ` in the unit of the perimeter. -/
theorem time_lim {k : ℕ → ℕ} {ρ : ℕ → ℝ} {L : ℝ} (hρ : Tendsto ρ atTop atTop) (hk : ∀ᶠ j in atTop, 2 ≤ k j)
    (hL : Tendsto (fun j => (k j : ℝ) / unitPerimeter (ρ j)) atTop (𝓝 L)) : Tendsto (fun j => F05.peelingTime (k j) / ρ j) atTop (𝓝 L) := by
  have h1 := P661.clock_ratio (P1491.unit_tendsto hρ) hk hL
  have h2 : Tendsto (fun j => F05.peelingTime (unitPerimeter (ρ j)) / ρ j) atTop (𝓝 1) := by
    have hl : Tendsto (fun j => Real.log (ρ j)) atTop atTop := Real.tendsto_log_atTop.comp hρ
    have h3 : Tendsto (fun j => (Real.log (2 / Real.pi ^ 2) + Real.log (Real.log (ρ j))) / Real.log (ρ j)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => (Real.log (2 / Real.pi ^ 2) + Real.log x) / x) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := Real.log (2 / Real.pi ^ 2))).div_atTop tendsto_id
        have h5 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        simpa [add_div] using this.add h5
      exact h4.comp hl
    have h5 : Tendsto (fun j => 1 / (1 + (Real.log (2 / Real.pi ^ 2) + Real.log (Real.log (ρ j))) / Real.log (ρ j))) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1:ℝ))).add h3).inv₀ (by norm_num)
      simpa only [one_div, add_zero, inv_one] using this
    refine h5.congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 1, hl.eventually_gt_atTop 1] with j h6 h7
    have h8 : (0:ℝ) < ρ j := by linarith
    have h9 : 0 < Real.log (ρ j) := by linarith
    have hpi := Real.pi_pos
    have e : Real.log (unitPerimeter (ρ j)) = Real.log (ρ j) + (Real.log (2 / Real.pi ^ 2) + Real.log (Real.log (ρ j))) := by
      unfold unitPerimeter
      rw [Real.log_mul (by positivity) h9.ne', Real.log_mul (by positivity) h8.ne']; ring
    unfold F05.peelingTime
    rw [e]
    by_cases h0 : Real.log (ρ j) + (Real.log (2 / Real.pi ^ 2) + Real.log (Real.log (ρ j))) = 0
    · rw [h0, one_add_div h9.ne', h0]; simp
    · unfold unitPerimeter
      rw [one_add_div h9.ne']
      field_simp
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [(P1491.unit_tendsto hρ).eventually_gt_atTop 1] with j hj
  have h4 : 0 < F05.peelingTime (unitPerimeter (ρ j)) := by
    unfold F05.peelingTime; have := Real.log_pos hj; have := Real.pi_pos; positivity
  field_simp
end CriticalFK.P2063
#print axioms CriticalFK.P2063.time_lim
#print axioms CriticalFK.P2063.kid_curve
