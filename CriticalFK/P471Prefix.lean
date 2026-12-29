import CriticalFK.P471ApproachGeometry
import Mathlib.Topology.Order.IntermediateValue

/-! Deterministic consequences of agreement before separation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471

/-- A continuous increasing change of time covers the whole stopped interval. -/
theorem prefix_image {φ : ℝ≥0 → ℝ≥0} {s t : ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0) (hs : φ s = t) : φ '' Icc 0 s = Icc 0 t := by
  simpa only [h0, hs] using hc.image_Icc_of_monotoneOn (show 0 ≤ s from zero_le) hm.monotoneOn

theorem sameUntil_trace {x y y' : ℂ} {g g' : S05.Geometry} {s t : ℝ≥0}
    (h : S44.SameUntil x y y' g g' s t) :
    S05.parentTrace (S07.geometricMarks x y) g '' Icc 0 s =
      S05.parentTrace (S07.geometricMarks x y') g' '' Icc 0 t := by
  obtain ⟨φ, hc, hm, h0, hs, he⟩ := h
  rw [← prefix_image hc hm h0 hs, ← image_comp]
  exact image_congr fun r hr => (he r hr.2).1.symm

/-- If the other target still has a collar, the two remaining domains coincide. -/
theorem sameUntil_domain {x y y' : ℂ} {g g' : S05.Geometry} {s t : ℝ≥0}
    (hxy : S44.GoodMarks x y) (hxy' : S44.GoodMarks x y')
    (hg : P103.Tame g) (hg' : P103.Tame g')
    (h : S44.SameUntil x y y' g g' s t)
    (hcol : S05.targetCollar (S05.targetComponent (S07.geometricMarks x y) g s) y') :
    S05.targetComponent (S07.geometricMarks x y) g s =
      S05.targetComponent (S07.geometricMarks x y') g' t := by
  have he : S05.complementAt (S07.geometricMarks x y) g s =
      S05.complementAt (S07.geometricMarks x y') g' t := by
    unfold S05.complementAt
    rw [sameUntil_trace h]
  apply P103.target_unique (d := S07.geometricMarks x y') (g := g') (s := t)
  · exact ⟨he ▸ (P112.target_spec (d := S07.geometricMarks x y) hxy hg s).1, hcol⟩
  · exact P112.target_spec (d := S07.geometricMarks x y') hxy' hg' t

/-- The same time change matches all preceding remaining domains. -/
theorem sameUntil_domains {x y y' : ℂ} {g g' : S05.Geometry} {s t : ℝ≥0}
    (hxy : S44.GoodMarks x y) (hxy' : S44.GoodMarks x y')
    (hg : P103.Tame g) (hg' : P103.Tame g')
    (h : S44.SameUntil x y y' g g' s t)
    (hcol : S05.targetCollar (S05.targetComponent (S07.geometricMarks x y) g s) y') :
    ∃ φ : ℝ≥0 → ℝ≥0, ContinuousOn φ (Icc 0 s) ∧ StrictMonoOn φ (Icc 0 s) ∧
      φ 0 = 0 ∧ φ s = t ∧ ∀ r ≤ s,
        S05.targetComponent (S07.geometricMarks x y) g r =
          S05.targetComponent (S07.geometricMarks x y') g' (φ r) := by
  obtain ⟨φ, hc, hm, h0, hs, he⟩ := h
  refine ⟨φ, hc, hm, h0, hs, fun r hr => ?_⟩
  have hsub : Icc (0 : ℝ≥0) r ⊆ Icc 0 s := Icc_subset_Icc_right hr
  apply sameUntil_domain hxy hxy' hg hg'
    ⟨φ, hc.mono hsub, hm.mono hsub, h0, rfl, fun u hu => he u (hu.trans hr)⟩
  obtain ⟨ε, hε, hcol⟩ := hcol
  exact ⟨ε, hε, fun q hq => P103.target_antitone (S07.geometricMarks x y) g hr (hcol q hq)⟩

#print axioms sameUntil_domain
end CriticalFK.P471
