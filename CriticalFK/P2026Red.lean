import CriticalFK.P1889Read
import CriticalFK.P1889Root
import CriticalFK.P1855Sides
import CriticalFK.P557Kernels

/-! P2026, part 6: **the third mark is on the red side exactly if the domain of the blue root is bounded** (`red_iff`). The third mark is ∞ in the chart `marks`, and a side of a loop
contains ∞ exactly if its plane part is not bounded (`P1855.pole_side`). The bit of the marked sphere is false for every surface (`bit_ae`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2026
open I01 S10 P705 K13 P1889

theorem frame_third {s : S09.SphereSample} (hd : ST2.DistinctMarks s.2) : frame s (s.2 2) = OnePoint.infty := by
  rw [← (ST2.normalizingMap_spec hd).2 2]; exact (ST2.normalizingMap s.2).symm_apply_apply _

/-- **Red.** -/
theorem red_iff {r : P1832.Tour} (h : GoodDraw r) (hb : r.1.2.1.1.2.2 = false) {n : ℕ} (hn : IsRoot r.2.1 true n) :
    r.1.2 ∈ thirdRed ↔ Bornology.IsBounded (points (caller r.2.1 n).node.domain) := by
  obtain ⟨w,hw,hP⟩ := h.painted
  have hG := h.marked
  have gl := goodLoop_of hG
  have hd : ST2.DistinctMarks r.1.2.1.1.1.2 := hG.1.1
  obtain ⟨W,h1,h2,h3⟩ := h.shown.central
  have hN := hP.good.nice
  rw [hw] at hN
  have hW : Occurs (walls false r.2.1.1.1) W := ⟨_,(P223.comparison_parity hN.valid h1 h2).1⟩
  have hv := ((hN.valid false).1 W hW).1
  have hL : W.loop = loopOf r.1.2.1.1 := P192.simple_eq_of_trace hv.1 gl.simple' (h3.trans (P38.loop_map_trace _ _).symm)
  obtain ⟨t,ht⟩ := P1827.wall_side hv gl.simple gl.plane hL r.1.2.1.1.2.2
  have e : (caller r.2.1 n).node.domain = sideWindow W t := by
    rw [root_window hw hP hG h.shown.central hn, ← ht]; rfl
  have h4 : r.1.2.1.1.1.2 2 ∉ r.1.2.1.1.2.1.trace := by
    have := gl.back
    rwa [← frame_third hd, (frame r.1.2.1.1.1).symm_apply_apply] at this
  obtain ⟨b,hb'⟩ := P539.side_exists gl.simple gl.plane h4
  have k1 := P539.side_unique gl.simple gl.plane (c := true) hb'
  have k2 := P539.side_unique gl.simple gl.plane (c := false) hb'
  have k3 := P1855.pole_side hv (hN.noPole false W hW) t
  rw [ht, hb] at k3
  have k4 : pole ∈ frame r.1.2.1.1.1 '' S08.sideDomain r.1.2.1.1.2.1 false ↔ r.1.2.1.1.1.2 2 ∈ S08.sideDomain r.1.2.1.1.2.1 false := by
    rw [show pole = frame r.1.2.1.1.1 (r.1.2.1.1.1.2 2) from (frame_third hd).symm]
    exact (frame r.1.2.1.1.1).injective.mem_set_image
  rw [e]
  change r.1.2.1.1.1.2 2 ∈ S08.sideDomain r.1.2.1.1.2.1 true ↔ _
  rw [k4, k2] at k3
  rw [k1]
  cases b <;> simp at k3 ⊢ <;> exact k3

/-- The bit is false. -/
theorem bit_ae {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ v ∂inputLaw x, v.2.1.1.2.2 = false := by
  have h1 : ∀ᵐ p ∂(inputLaw x).map sphered, p.1.2.2 = false := by
    refine (surface_class hx).1.ae_le ?_
    have hF : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
    cases κ with
    | free => exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hF)
    | unit n =>
      have m : Measurable fun s : S09.SphereMarked => (s,(0:ℝ)) := measurable_id.prodMk measurable_const
      exact (ae_map_iff m.aemeasurable (p := fun p : S09.SphereMarked × ℝ => p.1.2.2 = false) (measurable_fst.snd.snd (measurableSet_singleton false))).2 (ae_restrict_mem hF)
  exact ae_of_ae_map sphered_measurable.aemeasurable h1

end CriticalFK.P2026
#print axioms CriticalFK.P2026.red_iff
#print axioms CriticalFK.P2026.bit_ae
