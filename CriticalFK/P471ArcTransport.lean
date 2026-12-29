import CriticalFK.P471Arcs

/-! Boundary mass between nearby targets, in a chart of the remaining disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P471
open S04 P91 P114

theorem collar_arc_image {φ : ℂ → ℂ} {O : Set ℂ} {a b : ℂ}
    (h : Rel φ O a b) {y : ℝ} (hle : ∀ z ≤ y, pp a z ∈ O) :
    φ '' arc b (inv φ a b y) = arc a y ∧
      ∀ x ∈ arc b (inv φ a b y), φ x ∈ O := by
  obtain ⟨ε, hε, hnear⟩ := open_near h.opn (hle y le_rfl)
  let J : Set ℝ := Iio (y + ε)
  have hJ : ∀ z ∈ J, pp a z ∈ O := fun z hz => by
    rcases le_or_gt z y with k | k
    · exact hle z k
    · refine hnear z ?_
      rw [abs_of_pos (sub_pos.2 k)]
      linarith [show z < y + ε from hz]
  have hy : y ∈ J := by show y < y + ε; linarith
  have hmono := h.inv_mono isOpen_Iio (convex_Iio _) hJ
  have himg : inv φ a b '' Iio y = Iio (inv φ a b y) := by
    refine image_low (h.inv_cont hJ) hmono
      (fun z hz w hw => mem_Iio.2 ((mem_Iic.1 hw).trans_lt (mem_Iio.1 hz)))
      (fun l z hz => ?_) hy
    obtain ⟨M, hM, hMN⟩ := h.inv_away l (inv φ a b z)
    obtain ⟨z', h1, h2⟩ := pp_low a hM z
    have h3 : z' ∈ J := mem_Iio.2 (h1.trans_lt (mem_Iio.1 hz))
    exact ⟨z', h1, not_le.1 fun k =>
      hMN z' (hJ z' h3) h2 ⟨k, hmono.monotoneOn h3 hz h1⟩⟩
  have he : φ '' arc b (inv φ a b y) = arc a y := by
    rw [arc_eq h.nb, arc_eq h.na, image_insert_eq, h.tgt,
      ← himg, image_image, image_image]
    congr 1
    exact image_congr fun z hz => h.inv_spec (hle z hz.le)
  refine ⟨he, fun x hx => ?_⟩
  have hx' : φ x ∈ arc a y := he ▸ mem_image_of_mem φ hx
  rw [arc_eq h.na] at hx'
  rcases hx' with hx' | ⟨z, hz, hx'⟩
  · rw [hx']; exact h.mem
  · rw [← hx']; exact hle z hz.le

theorem collar_label_arc {φ : ℂ → ℂ} {O : Set ℂ} {a b c : ℂ}
    {νA νB : Measure ℂ} {L q : ℝ} (h : Rel φ O a b)
    (hL : 0 < L) (HA : CircleLength νA L)
    (htr : Transports φ O νA νB) (hq : 0 < q) (hqL : q < L)
    (hO : ∀ r ∈ Icc 0 q, lab νA a L true r ∈ O)
    (hc : ‖c‖ = 1) (hfc : φ c = boundaryLabel νA a (q / L)) :
    νB (initialArc b (turn b c)) = ENNReal.ofReal q ∧
      ∀ x ∈ initialArc b (turn b c), φ x ∈ O := by
  have : IsFiniteMeasure νA := P91.CircleLength.finite HA
  obtain ⟨y, ey, my⟩ := exists_low hL HA h.na hq hqL
  have hle : ∀ z ≤ y, pp a z ∈ O := fun z hz => by
    let r := (νA (arc a z)).toReal
    have er : νA (arc a z) = ENNReal.ofReal r :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hr : 0 < r := ENNReal.toReal_pos
      (zero_le.trans_lt (arc_lt hL HA h.na (sub_one_lt z))).ne'
      (measure_ne_top _ _)
    have hrq : r ≤ q := by
      apply ENNReal.toReal_le_of_le_ofReal hq.le
      rw [← my]
      exact measure_mono (arc_mono _ (not_lt.1 fun k =>
        not_lt.2 hz ((turn_lt h.na).1 k)))
    have he := label_low h.na HA.2.1 hr (hrq.trans_lt hqL) er
      (fun w hw => by rw [← er]; exact arc_lt hL HA h.na hw)
    rw [← he]
    simpa [lab] using hO r ⟨hr.le, hrq⟩
  have ec : c = pp b (inv φ a b y) := by
    apply h.inj hc (pp_norm h.nb _)
    · rw [hfc, ey]; exact hle y le_rfl
    · rw [hfc, ey, h.inv_spec (hle y le_rfl)]
  rw [ec]
  obtain ⟨himg, hsub⟩ := collar_arc_image h hle
  refine ⟨?_, hsub⟩
  change νB (arc b (inv φ a b y)) = _
  calc
    νB (arc b (inv φ a b y)) = νA (φ '' arc b (inv φ a b y)) :=
      htr (arc b (inv φ a b y)) (measurableSet_arc _ _)
        (fun x hx => ⟨hx.1, hsub x hx⟩)
    _ = ENNReal.ofReal q := by rw [himg, my]

#print axioms collar_label_arc
end CriticalFK.P471
