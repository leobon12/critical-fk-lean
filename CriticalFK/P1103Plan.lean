import CriticalFK.P1103LoopGluing

/-! Independent steps in the reconstruction of the exact signed limit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1103
open S10 P1023

/-- Identify the unmarked local lists through their signed counting measures.
The measurable decoder is P13.recoverCollection after mapping Wall.loop.
Use P203.ae_signedDiskSystem_enumerates (P203SignedCollection) and
P38.s43_nestingReader_law_independent_height (P38HeightReadout) for disk marginals.
Push TV convergence through this decoder; the canonical couplings identify
the same unsigned limit via P203JointVariation. Count restriction gives compatibility. -/
def Gap1 : Prop := S43.U6_1a →
  ∀ ν : ProbabilityMeasure ST3.LoopCollection, P801.CanonicalLocalCoupling ν →
    ∀ (p : Bool) (ρ : LocalLaws), LocalLimits p ρ →
    ∀ P : Measure LocalSamples, LocalRealization p ρ P →
      LocalLoopLaws ν P ∧ ∀ᵐ x ∂P, CompatibleLoops (localLoops x)

/-- Enumerate pairs (disk, slot), retaining the slot only when its raw wall
does not occur in an earlier disk. This test is measurable and keeps the
actual signed mark. Equality of counting measures gives exact occurrence
matching. A supplied collection with the same local unmarked restrictions
provides global diameter finiteness; transfer the remaining validity clauses
from a disk containing both walls. Use P203SignedCounting, P203Walls, and
P203WallMeasurable. -/
def Gap2 : Prop :=
  ∃ T : LocalSamples → WallSystem, Measurable T ∧
    ∀ (p : Bool) (x : LocalSamples) (Γ : ST3.LoopCollection),
      ValidLocalWalls p x → CompatibleWalls x → P38.PlaneSupported Γ →
      (∀ n, diskPart n Γ = localLoops x n) →
      ValidSystem p (T x) ∧
      (∀ W, Occurs (T x) W → pole ∉ W.loop.trace) ∧
      (∀ n : ℕ, P203.localWallCounting (S43.disk ((n : ℝ) + 1)) (T x) =
        P203.wallCounting (x n).2) ∧ unmarked (T x) = Γ

theorem Gap4_of_plan (h1 : Gap1) (h2 : Gap2) : P1023.Gap4 := by
  intro hF ν _ hc hp p ρ hρ P hP
  let := hP.probability
  obtain ⟨f, hf, _, hfl⟩ := realized_fields hF hρ hP
  obtain ⟨hlaw, hcompat⟩ := h1 hF ν hc p ρ hρ P hP
  obtain ⟨G, _, hG, hGl⟩ := glue_local_loops ν P hp hlaw hcompat
  obtain ⟨T, hT, hread⟩ := h2
  have ht : ∀ᵐ x ∂P, ValidSystem p (T x) ∧
      (∀ W, Occurs (T x) W → pole ∉ W.loop.trace) ∧
      (∀ n : ℕ, P203.localWallCounting (S43.disk ((n : ℝ) + 1)) (T x) =
        P203.wallCounting (x n).2) ∧ unmarked (T x) = G x := by
    filter_upwards [hP.valid, hP.compatible, hGl] with x hv hc hg
    exact hread p x (G x) hv (fun n m hnm => (hc n m hnm).2) hg.1 hg.2
  refine ⟨fun x => (f x, T x), hf.prodMk hT, ?_, ?_⟩
  · filter_upwards [ht, hfl] with x hx hfx
    refine ⟨hx.1, hx.2.1, fun n => ?_⟩
    exact Prod.ext (hfx n) (hx.2.2.1 n)
  · exact (Measure.map_congr (ht.mono fun x hx => hx.2.2.2)).trans hG

#print axioms Gap4_of_plan

end CriticalFK.P1103
