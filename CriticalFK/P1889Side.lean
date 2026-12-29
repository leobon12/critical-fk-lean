import CriticalFK.P1827Colour
import CriticalFK.K13Tests
import CriticalFK.P783Sides
import CriticalFK.I01DefsSharedInput

/-! P1889, part 4: the name of the blue side in the chart `marks` is a Borel function of the marked sphere (`bit`, `blue_side`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 P705 K13

/-- The central loop in the chart `marks`. -/
def loopOf (s : S09.SphereMarked) : ST3.Loop := s.2.1.map (frame s.1)

/-- The first mark lies on the side `true` in the chart exactly if it is blue. -/
def Agrees (s : S09.SphereMarked) (b : Bool) : Prop := frame s.1 (s.1.2 0) ∈ S08.sideDomain (loopOf s) b ↔ I01.markBlue s

/-- The name of the blue side in the chart `marks`. -/
def bit (s : S09.SphereMarked) : Bool := decide (Agrees s true)

/-- What is used of the central loop. -/
structure GoodLoop (s : S09.SphereMarked) : Prop where
  simple : s.2.1.IsSimple
  plane : (OnePoint.infty : ST3.Sphere) ∉ s.2.1.trace
  off : s.1.2 0 ∉ s.2.1.trace
  simple' : (loopOf s).IsSimple
  plane' : (OnePoint.infty : ST3.Sphere) ∉ (loopOf s).trace
  off' : frame s.1 (s.1.2 0) ∉ (loopOf s).trace
  back : (frame s.1).symm OnePoint.infty ∉ s.2.1.trace

theorem goodLoop_of {s : S09.SphereMarked} (hG : GoodMarked s) : GoodLoop s := by
  obtain ⟨⟨hd, hg⟩, ⟨i, hi⟩, -⟩ := hG
  obtain ⟨a1, a2, a3, a4⟩ := hg i
  rw [hi] at a1 a2 a3 a4
  have h2 : frame s.1 (s.1.2 2) = OnePoint.infty := by
    rw [← (ST2.normalizingMap_spec hd).2 2]; exact (ST2.normalizingMap s.1.2).symm_apply_apply _
  have h3 : (frame s.1).symm OnePoint.infty = s.1.2 2 := by rw [← h2, (frame s.1).symm_apply_apply]
  refine ⟨a1, a2, a3, P38.loop_map_simple _ a1, ?_, ?_, h3 ▸ a4⟩
  · rw [loopOf, P38.loop_map_trace, ← h2, (frame s.1).injective.mem_set_image]; exact a4
  · rw [loopOf, P38.loop_map_trace, (frame s.1).injective.mem_set_image]; exact a3

/-- The name is unique. -/
theorem agrees_iff {s : S09.SphereMarked} (h : GoodLoop s) (b : Bool) : Agrees s b ↔ bit s = b := by
  obtain ⟨t, ht⟩ := P539.side_exists h.simple' h.plane' h.off'
  have key (c : Bool) : Agrees s c ↔ (t = c ↔ I01.markBlue s) := iff_congr (P539.side_unique h.simple' h.plane' ht) Iff.rfl
  unfold bit
  rw [key b, key true]
  by_cases hm : I01.markBlue s <;> cases t <;> cases b <;> simp [hm]

/-- **The blue side in the chart.** -/
theorem blue_side {s : S09.SphereMarked} (h : GoodLoop s) :
    frame s.1 '' S08.sideDomain s.2.1 s.2.2 = S08.sideDomain (loopOf s) (bit s) := by
  obtain ⟨b, hb⟩ := P539.side_exists h.simple h.plane h.back
  obtain ⟨h1, h2⟩ := P783.moved_sides h.simple h.plane (frame s.1) hb
  obtain ⟨c, hc⟩ : ∃ c, S08.sideDomain (loopOf s) c = frame s.1 '' S08.sideDomain s.2.1 s.2.2 := by
    by_cases e : s.2.2 = b
    · exact ⟨true, by rw [e]; exact h1⟩
    · exact ⟨false, by rw [show s.2.2 = !b by cases hs : s.2.2 <;> cases b <;> simp_all]; exact h2⟩
  have : Agrees s c := by
    unfold Agrees
    rw [hc, (frame s.1).injective.mem_set_image]; rfl
  rw [(agrees_iff h c).1 this, hc]

theorem bit_measurable : Measurable bit := by
  have hp : Measurable fun s : S09.SphereMarked => frame s.1 (s.1.2 0) := P589.Colours.gaugePoint_measurable .marks
  have hL : Measurable loopOf := P589.Colours.gaugeLoop_measurable .marks
  have h1 : MeasurableSet {s : S09.SphereMarked | frame s.1 (s.1.2 0) ∈ S08.sideDomain (loopOf s) true} := by
    have := P589.Colours.component_measurable hL (measurable_const (a := (OnePoint.infty : ST3.Sphere))) hp
    exact this
  refine measurable_to_bool ?_
  have h2 := h1.iff P589.Colours.markBlue_measurable
  convert h2 using 1
  ext s
  exact decide_eq_true_iff (p := Agrees s true)

/-- State and loops in the chart `marks`, central loop with the name of its blue side, and height. -/
def shadow (v : Input) : MarkedTarget := (framed v.2.1.1.1,((loopOf v.2.1.1,bit v.2.1.1),v.2.1.2))

theorem shadow_measurable : Measurable shadow := by
  have h1 : Measurable fun v : Input => v.2.1.1 := by fun_prop
  have h2 : Measurable fun v : Input => v.2.1.2 := by fun_prop
  have h3 : Measurable fun v : Input => framed v.2.1.1.1 := (P589.gaugeTarget_measurable .marks).comp (measurable_fst.comp h1)
  have h4 : Measurable loopOf := P589.Colours.gaugeLoop_measurable .marks
  exact h3.prodMk (((h4.comp h1).prodMk (bit_measurable.comp h1)).prodMk h2)

end CriticalFK.P1889
