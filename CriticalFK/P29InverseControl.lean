import CriticalFK.P29RadialControl
import CriticalFK.P29ImageBalls

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Inversion exchanges the two constants in the radial condition, with
a strict enlargement of the radius ratio. -/
theorem radialControl_inverse (f : OpenPartialHomeomorph ℂ ℂ) {A H B : ℝ}
    (hA : 1 ≤ A) (hH : 0 < H) (hB : 1 ≤ B) (hHB : H < B)
    (h : RadialControl f f.source A H) :
    RadialControl f.symm f.target B A := by
  intro y hy
  let x := f.symm y
  have hx : x ∈ f.source := f.symm.map_source hy
  have hxy : f x = y := f.right_inv hy
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨δ, hδ, hd⟩ := h x hx
  obtain ⟨b, hb, hbs⟩ := Metric.isOpen_iff.mp f.open_source x hx
  let η := min δ (b / 2)
  have hη : 0 < η := lt_min hδ (half_pos hb)
  have hηb : η < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have hs : ball x (η / A) ⊆ f.source :=
    (ball_subset_ball ((div_le_self hη.le hA).trans hηb.le)).trans hbs
  have hopen : IsOpen (f '' ball x (η / A)) := f.isOpen_image_of_subset_source isOpen_ball hs
  have hyim : y ∈ f '' ball x (η / A) := ⟨x, mem_ball_self (div_pos hη hA0), hxy⟩
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hopen y hyim
  have small : ∀ w : ℂ, ‖w‖ ≤ ε / 2 →
      y + w ∈ f.target ∧ f.symm (y + w) ∈ ball x (η / A) := by
    intro w hw
    obtain ⟨z, hz, heq⟩ := he (show y + w ∈ ball y ε by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using
        hw.trans_lt (half_lt_self hε))
    refine ⟨heq ▸ f.map_source (hs hz), ?_⟩
    rw [← heq, f.left_inv (hs hz)]
    exact hz
  refine ⟨ε / 2, half_pos hε, fun u v hv hvε huv => ?_⟩
  have huε : ‖u‖ ≤ ε / 2 := huv.trans ((div_le_self (norm_nonneg v) hB).trans hvε)
  obtain ⟨hvt, hvball⟩ := small v hvε
  obtain ⟨hut, _⟩ := small u huε
  let z := f.symm (y + v)
  have hzs : z ∈ f.source := f.symm.map_source hvt
  have hzmap : f z = y + v := f.right_inv hvt
  have hz0 : 0 < dist z x := by
    apply dist_pos.mpr
    intro heq
    have hh : v = 0 := by
      have := congrArg f heq
      rw [hzmap, hxy] at this
      exact add_left_cancel (this.trans (add_zero y).symm)
    simpa only [hh, norm_zero, lt_self_iff_false] using hv
  let R := A * dist z x
  have hR : 0 < R := mul_pos hA0 hz0
  have hRη : R < η := by
    simpa only [R, z, mul_comm] using (lt_div_iff₀ hA0).mp (mem_ball.mp hvball)
  have hRs : closedBall x R ⊆ f.source :=
    (closedBall_subset_ball (hRη.trans hηb)).trans hbs
  have hboundary : ∀ w ∈ sphere x R, ‖v‖ / H ≤ dist (f w) (f x) := by
    intro w hw
    have hwR : ‖w - x‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hw
    have hzR : ‖z - x‖ ≤ ‖w - x‖ / A := by
      rw [hwR]
      dsimp only [R]
      rw [dist_eq_norm, mul_div_cancel_left₀ _ hA0.ne']
    have hh := hd (z - x) (w - x) (by rwa [hwR])
      (by rw [hwR]; exact hRη.le.trans (min_le_left _ _)) hzR
    rw [add_sub_cancel, add_sub_cancel, hzmap, hxy, dist_eq_norm,
      add_sub_cancel_left] at hh
    rw [div_le_iff₀ hH]
    simpa only [hxy, mul_comm] using hh
  have huinner : y + u ∈ ball (f x) (‖v‖ / H) := by
    rw [mem_ball, hxy, dist_eq_norm, add_sub_cancel_left]
    exact huv.trans_lt ((div_lt_div_iff_of_pos_left hv hB0 hH).mpr hHB)
  obtain ⟨w, hw, hweq⟩ := ball_subset_image_ball_of_boundary_bound f hR hRs hboundary huinner
  have hwinv : f.symm (y + u) = w := by rw [← hweq, f.left_inv (hRs (ball_subset_closedBall hw))]
  rw [hwinv]
  exact (mem_ball.mp hw).le

theorem inverse_radialControl_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    RadialControl f.symm f.target (4 * ((K : ℝ) + 1)) 4 := by
  apply radialControl_inverse f (A := 4) (H := (K : ℝ) + 1)
    (by norm_num) (by positivity) (by nlinarith [K.coe_nonneg])
    (by nlinarith [K.coe_nonneg])
  exact radialControl_of_quarter_bound f K h

end CriticalFK.P29
