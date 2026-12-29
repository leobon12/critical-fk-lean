import CriticalFK.P614Image
import CriticalFK.S49DefsCut
import CriticalFK.P170Loops
import IGBlueprint.Lib.N27_4ClearTransfer

/-! Transport of loop regularity through the actual occurrence bijections
and measurable readers. These lemmas retain the geometric regularity
obligation on the source loops. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P614
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-- A loop contained in the open half-plane has no boundary exceptions
when it is carried into a deeper conformal chart. -/
theorem regular_loop_image {f : SphereMap} (hf : P25.Gd f)
    {L : ST3.Loop} (hL : Regular (S49.flat L.trace)) (hin : L.trace ⊆ half) :
    Regular (S49.flat (f '' L.trace)) := by
  apply regular_sphere_image hf hL (P170.trace_isClosed L)
    (hin.trans subset_closure)
  simpa only [sdiff_eq_empty.mpr hin] using countable_empty

/-- `LoopsBy` transports every source occurrence, including repeated loops.
The target assertion is restricted to exactly the specified region. -/
theorem loopsBy_regular {f : SphereMap} (hf : P25.Gd f)
    {A U : Set Sph} {Γ Δ : LoopCollection}
    (h : S49.LoopsBy f A U Γ Δ)
    (hin : ∀ i : Occurrence Δ, (occurrenceLoop i).trace ⊆ half)
    (hreg : ∀ i : Occurrence Δ, Regular (S49.flat (occurrenceLoop i).trace)) :
    ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ U →
      Regular (S49.flat (occurrenceLoop i).trace) := by
  obtain ⟨b, hb⟩ := h
  intro i hi
  obtain ⟨j, hj⟩ := b.surjective ⟨i, hi⟩
  have he := (hb j).2.2
  rw [hj] at he
  rw [he]
  exact regular_loop_image hf (hreg j) (hin j)

/-- The readout equivalence identifies regularity of all occurrences with
regularity of all active cell boundaries; no geometric conclusion is lost. -/
theorem nestedReadout_regular_iff {U : Window} {c : ℝ} {h : Fld U}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout U c h Γ) :
    (∀ i : Occurrence Γ, Regular (S49.flat (occurrenceLoop i).trace)) ↔
      ∀ s : {s : List ℕ // s ≠ [] ∧ S43.ActiveNode U c h s},
        Regular (S49.flat (frontier (onSphere (S43.nodeState U c h s.val).1))) := by
  obtain ⟨e, he⟩ := hr
  constructor
  · intro hreg s
    rw [← (he s).2]
    exact hreg (e s)
  · intro hreg i
    obtain ⟨s, rfl⟩ := e.surjective i
    rw [(he s).2]
    exact hreg s

/-- Push an almost-sure regularity assertion along an almost everywhere
measurable reader. This does not assume that `Regular` is Borel. -/
theorem ae_regular_map {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → LoopCollection}
    (hF : AEMeasurable F μ)
    (hreg : ∀ᵐ ω ∂μ, ∀ i : Occurrence (F ω),
      Regular (S49.flat (occurrenceLoop i).trace)) :
    ∀ᵐ Γ ∂μ.map F, ∀ i : Occurrence Γ,
      Regular (S49.flat (occurrenceLoop i).trace) := by
  letI := ST3.collection_polish
  exact Lib.AeFactor.ae_map_of_aemeasurable hF hreg

end CriticalFK.P614
