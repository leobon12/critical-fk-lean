import CriticalFK.P1854Facts
import CriticalFK.P491Aperture
import CriticalFK.P468Circle
import CriticalFK.P475Window
import CriticalFK.P1943Step

/-! P1974: **the chart `P650.cht` of a piece is injective on the closed disk.** On the circle by the labels and the simple boundary of the piece; the root of the
disk of the piece lies on the circle because the boundary of the piece does not meet its inside (`root_circle`); a point inside and one on the circle
have different images because the images of open sets are open (`inj_closed`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1974
open P1854 P650
open S04 (boundaryLabel boundaryCircle CircleLength lengthTurn)

theorem ball_pts : points dWin = Metric.ball (0 : ℂ) 1 := P189.points_disk

/-- Injective on the circle, conformal inside, continuous: injective on the closed disk. -/
theorem inj_closed {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1)) (hs : InjOn f (Metric.sphere 0 1)) :
    InjOn f (Metric.closedBall 0 1) := by
  have hi : InjOn f (Metric.ball 0 1) := ball_pts ▸ hf.inj
  have key : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1, f x ≠ f y := by
    intro x hx y hy e
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have hr : 0 < (1 - ‖x‖) / 2 := by linarith
    have hU : Metric.ball x ((1 - ‖x‖) / 2) ⊆ Metric.ball 0 1 := fun u hu => by
      have h1 : ‖u - x‖ < (1 - ‖x‖) / 2 := mem_ball_iff_norm.1 hu
      have h2 := norm_le_norm_add_norm_sub' u x
      exact mem_ball_zero_iff.2 (by linarith)
    have hO : IsOpen (f '' Metric.ball x ((1 - ‖x‖) / 2)) := P475.conf_open hf Metric.isOpen_ball (by rw [ball_pts]; exact hU)
    have hN : f '' Metric.ball x ((1 - ‖x‖) / 2) ∈ 𝓝 (f y) := hO.mem_nhds ⟨x, Metric.mem_ball_self hr, e⟩
    have hyc : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hy
    have hT : Tendsto f (𝓝[Metric.ball 0 1] y) (𝓝 (f y)) := (hc y hyc).mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
    have hne : (𝓝[Metric.ball (0 : ℂ) 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_ball _ one_ne_zero]; exact hyc)
    have h1 : ∀ᶠ z in 𝓝[Metric.ball 0 1] y, z ∈ Metric.ball y ((1 - ‖x‖) / 2) := nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr)
    obtain ⟨z, ⟨⟨u, hu, hz⟩, h2⟩, h3⟩ := (((hT.eventually hN).and h1).and self_mem_nhdsWithin).exists
    obtain rfl : u = z := hi (hU hu) h3 hz
    have h4 : ‖u - x‖ < (1 - ‖x‖) / 2 := mem_ball_iff_norm.1 hu
    have h5 : ‖u - y‖ < (1 - ‖x‖) / 2 := mem_ball_iff_norm.1 h2
    have h6 := norm_le_norm_add_norm_sub' u x
    have h7 := norm_le_norm_add_norm_sub u y
    linarith
  intro x hx y hy e
  have hsplit : ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) 1 → z ∈ Metric.ball (0 : ℂ) 1 ∨ z ∈ Metric.sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [← Metric.ball_union_sphere] at hz; exact hz
  rcases hsplit hx with h1 | h1 <;> rcases hsplit hy with h2 | h2
  · exact hi h1 h2 e
  · exact absurd e (key x h1 y h2)
  · exact absurd e.symm (key y h2 x h1)
  · exact hs h1 h2 e

theorem label_norm (ν : Measure ℂ) (x : ℂ) (t : ℝ) : ‖boundaryLabel ν x t‖ = ‖x‖ := by
  unfold S04.boundaryLabel S04.circleFrom
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every point of the circle has a label in [0,1), in both directions. -/
theorem exists_label {ν : Measure ℂ} (H : CircleLength ν 1) {x y : ℂ} (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) (b : Bool) :
    ∃ t ∈ Ico (0 : ℝ) 1, boundaryLabel ν x (if b then t else -t) = y := by
  have h := P468.label_coord one_pos H hx hy
  cases b with
  | true =>
    refine ⟨Int.fract (lengthTurn ν x y), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [ite_eq_left rfl, P91.label_fract]; exact h
  | false =>
    refine ⟨Int.fract (-lengthTurn ν x y), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [ite_eq_right Bool.false_ne_true, ← P91.label_fract]
    have e : -Int.fract (-lengthTurn ν x y) = lengthTurn ν x y + (⌊-lengthTurn ν x y⌋ : ℤ) := by unfold Int.fract; ring
    rw [e, Int.fract_add_intCast, P91.label_fract]; exact h

variable {w : Smp} {n : ℕ} {c : S05.PinchDisk S05.D}

/-- The piece is the disk of its jump. -/
theorem exists_isJ (h : StepFacts w) (hc : pc w n = some c) : ∃ a, P491.IsJ (br w) c a := by
  have hc' := hc
  unfold pc at hc'
  rcases hj : S07.jumpEnumeration (path w) n with _ | j
  · rw [hj] at hc'; cases hc'
  · rw [hj] at hc'
    change S07.jumpComponent (br w) j.1 j.2 = some c at hc'
    obtain ⟨k, hk, ht, hs⟩ := P1943.component_spec hc'
    obtain ⟨a, e1, e2, e3, e4, e5⟩ := P228.jump_child h.step.2.2.2.2.2.2.1 hk
    exact ⟨a, e1, e5, e2, e3, e4, (h.step.2.2.2.2.2.1 k c hk).1⟩

/-- **The root of the disk of a piece lies on the circle.** -/
theorem root_circle (h : StepFacts w) (hc : pc w n = some c) : (dsk w n).2 ∈ boundaryCircle := by
  obtain ⟨a, hJ⟩ := exists_isJ h hc
  have hP := h.step.2.2.2.2.2.2.2.2.2.1 n c hc
  have hper : 0 < c.perimeter := hP.1
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, (step w).map n (boundaryLabel ((dsk w n).1.2.2 : Measure ℂ) (dsk w n).2 (if S48.forward c then t else -t)) =
    c.image (t * c.perimeter) := hP.2.2.2.1
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  show ‖(dsk w n).2‖ = 1
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · -- outside of the closed disk the map is 0, but the boundary of the piece is not one point
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1, c.image (t * c.perimeter) = 0 := fun t ht => by
      rw [← hl t ht]
      show S48.ext _ _ = 0
      unfold S48.ext
      refine dite_eq_right fun hm => ?_
      have := mem_closedBall_zero_iff.1 hm
      rw [label_norm] at this
      exact absurd this (not_le.2 hlt)
    have h1 := hJ.jordan.2.2.2 (show 0 * c.perimeter ∈ Ico 0 c.perimeter from ⟨by rw [zero_mul], by rw [zero_mul]; exact hper⟩)
      (show 1 / 2 * c.perimeter ∈ Ico 0 c.perimeter from ⟨by positivity, by linarith⟩) ((h0 0 ⟨le_rfl, zero_le_one⟩).trans (h0 _ h12).symm)
    nlinarith
  · -- inside: a point of the boundary of the piece is an occurrence, it does not lie in the piece
    have hb : S09.LabelInput (br w) := h.step.2.2.1
    have h1 := P491.aperture_point hb hJ h12
    obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hJ.jump
    have e : c.image ((if c.positive then (1 / 2 : ℝ) else 1 - 1 / 2) * c.perimeter) = c.image (1 / 2 * c.perimeter) := by
      congr 2; split_ifs <;> norm_num
    have hcr : 0 ≤ P491.crd (br w) a c.time (1 / 2) ∧ P491.crd (br w) a c.time (1 / 2) ≤ S07.contourEnd (S07.branchPath (br w)) a := by
      unfold P491.crd; constructor <;> linarith
    rw [e, ← hl _ h12, S09.branchPoint, dite_eq_left hcr] at h1
    refine h.step.2.2.2.2.2.2.2.2.2.2.2.1 n (by rw [step_piece, hc]; rfl) ⟨(a, P491.crd (br w) a c.time (1 / 2)), hcr⟩ ⟨_, ?_, h1.symm⟩
    rw [mem_ball_zero_iff, label_norm]; exact hlt

/-- **Injective on the closed disk.** -/
theorem cht_inj (h : StepFacts w) (hc : pc w n = some c) : InjOn (cht w n) (Metric.closedBall 0 1) := by
  obtain ⟨hF, hK⟩ := h.fits n c hc
  obtain ⟨a, hJ⟩ := exists_isJ h hc
  refine inj_closed hF.conf hF.cont fun y hy y' hy' e => ?_
  have hx := root_circle h hc
  have hs : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) 1 → z ∈ boundaryCircle := fun {z} hz => by
    show ‖z‖ = 1
    exact mem_sphere_zero_iff_norm.1 hz
  obtain ⟨t, ht, rfl⟩ := exists_label (y := y) hK.len hx (hs hy) (S48.forward c)
  obtain ⟨t', ht', rfl⟩ := exists_label (y := y') hK.len hx (hs hy') (S48.forward c)
  rw [hF.label t ⟨ht.1, ht.2.le⟩, hF.label t' ⟨ht'.1, ht'.2.le⟩] at e
  have hm : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → s * c.perimeter ∈ Ico 0 c.perimeter := fun {s} hs =>
    ⟨mul_nonneg hs.1 hF.per.le, by nlinarith [hs.2, hF.per]⟩
  have := hJ.jordan.2.2.2 (hm ht) (hm ht') e
  rw [mul_right_cancel₀ hF.per.ne' this]

end CriticalFK.P1974
