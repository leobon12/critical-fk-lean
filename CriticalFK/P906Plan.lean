import CriticalFK.P622Plan

/-! P906: three-step outline for preservation of decoration occurrences. -/
set_option autoImplicit false
noncomputable section
open Set IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P906
open S49 ST3 P622

/-- The old core collections use the specified charts, by uniqueness. -/
def ChartLoops : Prop := ∀ (v : ValidInput) (c : ClosedCharts v),
  LoopsThrough c.b (ring 0) (pt '' inside v.r.1.2) v.r.1.1.2 v.r.core.2 ∧
  LoopsThrough c.c (ring 0) (pt '' outside deletedPlane v.r.1.2)
    v.r.1.1.2 v.r.rim.core.2

/-- Removing the two avoided marks does not alter the selected occurrences. -/
def SidePredicates : Prop := ∀ (v : ValidInput)
  (b : Occurrence v.Γ ≃ Occurrence v.r.1.1.2),
  (∀ i, (occurrenceLoop (b i)).trace = v.M '' (occurrenceLoop i).trace) →
  ∀ i, ((occurrenceLoop i).trace ⊆ S08.sideDomain v.L false ↔
    (occurrenceLoop (b i)).trace ⊆ pt '' inside v.r.1.2) ∧
    ((occurrenceLoop i).trace ⊆ S08.sideDomain v.L true ↔
    (occurrenceLoop (b i)).trace ⊆ pt '' outside deletedPlane v.r.1.2)

/-- Compose the two loop readouts and the occurrence equivalence of the sphere. -/
def Composition : Prop := ∀ (Γ Γ' Δ I : LoopCollection) (f g : ℂ → ℂ)
  (U V : Set Sph) (e : S08.SphereClosureMap) (M : Sph ≃ₜ Sph)
  (b : Occurrence Γ' ≃ Occurrence Γ),
  (∀ i, (occurrenceLoop (b i)).trace = M '' (occurrenceLoop i).trace) →
  (∀ i, (occurrenceLoop i).trace ⊆ V ↔ (occurrenceLoop (b i)).trace ⊆ U) →
  LoopsThrough f IGBlueprint.D univ Δ I → LoopsThrough g (ring 0) U Γ I →
  (∀ w ∈ ring 0, S08.closureExtension e (f w) = M.symm (pt (g w))) →
  S08.InteriorDecoration Γ' Δ V e

theorem Gap5_plan (hl : ChartLoops) (hs : SidePredicates) (hc : Composition) : Gap5 := by
  intro v c s
  obtain ⟨b, hb⟩ := v.seen.1
  cases s
  · exact hc _ _ _ _ _ _ _ _ _ _ b hb (fun i => (hs v b hb i).1)
      c.first.loops (hl v c).1 c.firstValues
  · exact hc _ _ _ _ _ _ _ _ _ _ b hb (fun i => (hs v b hb i).2)
      c.second.loops (hl v c).2 c.secondValues

end CriticalFK.P906
