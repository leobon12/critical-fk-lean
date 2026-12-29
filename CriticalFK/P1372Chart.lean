import CriticalFK.P1209Chart

/-! P1372: any plane window in the chart `w ↦ 1/w + a`, measurably. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical
namespace CriticalFK.P1372
open S10 P801 P1183 P1209

theorem bk_cont (a : ℂ) : ContinuousOn (bk a) (points hole) := fun _ hw =>
  ((continuousAt_inv₀ (mem_hole.1 hw)).add_const a).continuousWithinAt

/-- The window `O` in the chart with pole `a`, without the origin. -/
def ch (a : ℂ) (O : Window) : Window :=
  ⟨points hole ∩ bk a ⁻¹' points O, (bk_cont a).isOpen_inter_preimage hole.isOpen O.isOpen⟩

theorem mem_ch {a : ℂ} {O : Window} {w : ℂ} : w ∈ points (ch a O) ↔ w ≠ 0 ∧ bk a w ∈ points O :=
  and_congr mem_hole Iff.rfl

theorem ch_le_hole (a : ℂ) (O : Window) : ch a O ≤ hole := fun _ h => h.1

theorem match_ch (a : ℂ) (O : Window) : Match a O (ch a O) := fun _ hw =>
  ⟨fun h => (mem_ch.1 h).2, fun h => mem_ch.2 ⟨hw, h⟩⟩

theorem ch_mono (a : ℂ) {O O' : Window} (h : O ≤ O') : ch a O ≤ ch a O' := fun _ hw =>
  mem_ch.2 ⟨(mem_ch.1 hw).1, h (mem_ch.1 hw).2⟩

theorem ch_side (a : ℂ) {O : Window} {W : S10.Wall} (hW : W.Valid) {s : Side}
    (h : O ≤ sideWindow W s) : ch a O ≤ sid a W s := fun _ hw =>
  (match_sid a hW s _ (mem_ch.1 hw).1).2 (h (mem_ch.1 hw).2)

theorem measurable_ch (a : ℂ) : Measurable (ch a) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨Q, hQ, rfl⟩
  by_cases h0 : (0 : ℂ) ∈ Q
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun O => ⟨0, h0, fun h => (mem_ch.1 h).1 rfl⟩
  · have ho : IsOpen (points (off a) ∩ (fun z : ℂ => (z - a)⁻¹) ⁻¹' Q) := by
      refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) (off a).isOpen hQ
      exact ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 hz)).continuousWithinAt
    suffices e : ch a ⁻¹' {V : Window | (Q \ points V).Nonempty} = {V : Window |
        ((points (off a) ∩ (fun z : ℂ => (z - a)⁻¹) ⁻¹' Q) \ points V).Nonempty} by
      rw [e]
      exact MeasurableSpace.measurableSet_generateFrom ⟨_, ho, rfl⟩
    ext O
    constructor
    · rintro ⟨w, hw, hwO⟩
      have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
      refine ⟨bk a w, ⟨bk_ne a hw0, ?_⟩, fun h => hwO (mem_ch.2 ⟨hw0, h⟩)⟩
      show (bk a w - a)⁻¹ ∈ Q
      rwa [bk, add_sub_cancel_right, inv_inv]
    · rintro ⟨z, ⟨-, hz⟩, hzO⟩
      exact ⟨(z - a)⁻¹, hz, fun h => hzO (by simpa [bk_inv] using (mem_ch.1 h).2)⟩

end CriticalFK.P1372
