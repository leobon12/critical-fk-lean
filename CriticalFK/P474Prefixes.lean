import CriticalFK.P474Targets
import CriticalFK.S44StatementsField
import Mathlib.Topology.Order.IntermediateValue

/-! Geometric consequences of an increasing change of capacity time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem prefix_image {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0) {r : ℝ≥0} (hr : r ≤ s) :
    φ '' Icc 0 r = Icc 0 (φ r) := by
  simpa only [h0] using
    (hc.mono (Icc_subset_Icc_right hr)).image_Icc_of_monotoneOn
      (show 0 ≤ r from zero_le) (hm.monotoneOn.mono (Icc_subset_Icc_right hr))

theorem trace_prefix {d e : S05.MarkedD} {g h : S05.Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (he : ∀ r ≤ s, S05.parentTrace e h (φ r) = S05.parentTrace d g r)
    {r : ℝ≥0} (hr : r ≤ s) :
    S05.parentTrace e h '' Icc 0 (φ r) = S05.parentTrace d g '' Icc 0 r := by
  rw [← prefix_image hc hm h0 hr, image_image]
  apply image_congr
  intro t ht
  exact he t (ht.2.trans hr)

theorem complement_prefix {d e : S05.MarkedD} {g h : S05.Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (he : ∀ r ≤ s, S05.parentTrace e h (φ r) = S05.parentTrace d g r)
    {r : ℝ≥0} (hr : r ≤ s) :
    S05.complementAt e h (φ r) = S05.complementAt d g r := by
  unfold S05.complementAt
  rw [trace_prefix hc hm h0 he hr]

theorem targetCollar_mono {U V : Set ℂ} {y : ℂ} (h : U ⊆ V)
    (hy : S05.targetCollar U y) : S05.targetCollar V y := by
  rcases hy with ⟨ε, hε, hy⟩
  exact ⟨ε, hε, fun r hr => h (hy r hr)⟩

theorem target_of_complement_eq {d e : S05.MarkedD} {g h : S05.Geometry}
    {s t : ℝ≥0} (hd : P112.Marks d) (hg : P103.Tame g)
    (he : P112.Marks e) (hh : P103.Tame h)
    (hC : S05.complementAt d g s = S05.complementAt e h t)
    (hy : S05.targetCollar (S05.targetComponent d g s) e.2) :
    S05.targetComponent d g s = S05.targetComponent e h t := by
  apply P103.target_unique (d := e) (g := h) (s := t)
    (hV := P112.target_spec he hh t)
  exact ⟨hC ▸ (P112.target_spec hd hg s).1, hy⟩

theorem targets_prefix {d e : S05.MarkedD} {g h : S05.Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g)
    (he : P112.Marks e) (hh : P103.Tame h)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (htr : ∀ r ≤ s, S05.parentTrace e h (φ r) = S05.parentTrace d g r)
    (hy : S05.targetCollar (S05.targetComponent d g s) e.2)
    {r : ℝ≥0} (hr : r ≤ s) :
    S05.targetComponent d g r = S05.targetComponent e h (φ r) := by
  exact target_of_complement_eq hd hg he hh
    (complement_prefix hc hm h0 htr hr).symm
    (targetCollar_mono (P103.target_antitone d g hr) hy)

theorem sameUntil_prefixes {x y y' : ℂ} {g h : S05.Geometry} {s t : ℝ≥0}
    (hd : P112.Marks (geometricMarks x y)) (hg : P103.Tame g)
    (he : P112.Marks (geometricMarks x y')) (hh : P103.Tame h)
    (hs : S44.SameUntil x y y' g h s t)
    (hy : S05.targetCollar (S05.targetComponent (geometricMarks x y) g s) y') :
    ∃ φ : ℝ≥0 → ℝ≥0, φ s = t ∧ ∀ r ≤ s,
      S05.complementAt (geometricMarks x y) g r =
        S05.complementAt (geometricMarks x y') h (φ r) ∧
      S05.targetComponent (geometricMarks x y) g r =
        S05.targetComponent (geometricMarks x y') h (φ r) := by
  obtain ⟨φ, hc, hm, h0, ht, hp⟩ := hs
  refine ⟨φ, ht, fun r hr => ⟨?_, ?_⟩⟩
  · exact (complement_prefix hc hm h0 (fun a ha => (hp a ha).1) hr).symm
  · exact targets_prefix hd hg he hh hc hm h0 (fun a ha => (hp a ha).1) hy hr

end CriticalFK.P474
