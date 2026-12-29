import CriticalFK.S10DefsCLE
import CriticalFK.P38SimpleLoop

/-! Uniqueness for the corrected simple-boundary selector. The local names below
are abbreviations of that interface, not replacement definitions. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem collection_eq_of_occurrence_equiv {Γ Δ : LoopCollection}
    (e : Occurrence Γ ≃ Occurrence Δ)
    (he : ∀ i, occurrenceLoop (e i) = occurrenceLoop i) : Γ = Δ := by
  have hm : Γ.multiplicity = Δ.multiplicity := by
    funext a
    exact P12.multiplicity_eq_of_occ_equiv (Equiv.refl NonconstantLoop) e
      (fun i => Subtype.ext (he i)) a
  cases Γ
  cases Δ
  cases hm
  rfl

abbrev JordanLayerLoops := S10.LayerLoops

abbrev jordanLayerLoops := S10.layerLoops

theorem jordanLayerLoops_unique {U : Window} {A : S10.Layer}
    {Γ Δ : LoopCollection} (hΓ : JordanLayerLoops U A Γ) (hΔ : JordanLayerLoops U A Δ) :
    Γ = Δ := by
  obtain ⟨e, he⟩ := hΓ
  obtain ⟨f, hf⟩ := hΔ
  apply collection_eq_of_occurrence_equiv (e.symm.trans f)
  intro i
  have h := simple_loop_eq_of_trace (hf (e.symm i)).1 (he (e.symm i)).1
    ((hf (e.symm i)).2.trans (he (e.symm i)).2.symm)
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using h

theorem existsUnique_jordanLayerLoops {U : Window} {A : S10.Layer}
    (h : ∃ Γ, JordanLayerLoops U A Γ) : ∃! Γ, JordanLayerLoops U A Γ := by
  obtain ⟨Γ, hΓ⟩ := h
  exact ⟨Γ, hΓ, fun Δ hΔ => jordanLayerLoops_unique hΔ hΓ⟩

theorem jordanLayerLoops_spec {U : Window} {A : S10.Layer}
    (h : ∃ Γ, JordanLayerLoops U A Γ) : JordanLayerLoops U A (jordanLayerLoops U A) :=
  Classical.epsilon_spec h

theorem jordanLayerLoops_eq {U : Window} {A : S10.Layer}
    {Γ : LoopCollection} (hΓ : JordanLayerLoops U A Γ) : jordanLayerLoops U A = Γ :=
  jordanLayerLoops_unique (jordanLayerLoops_spec ⟨Γ, hΓ⟩) hΓ

theorem jordanLayerLoops_simple {U : Window} {A : S10.Layer}
    {Γ : LoopCollection} (hΓ : JordanLayerLoops U A Γ) :
    ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple := by
  obtain ⟨e, he⟩ := hΓ
  intro i
  simpa only [e.apply_symm_apply] using (he (e.symm i)).1

theorem jordanLayerLoops_to_layerLoops {U : Window} {A : S10.Layer}
    {Γ : LoopCollection} (hΓ : JordanLayerLoops U A Γ) : S10.LayerLoops U A Γ := hΓ

#print axioms collection_eq_of_occurrence_equiv
#print axioms jordanLayerLoops_unique
#print axioms jordanLayerLoops_simple

end CriticalFK.P38
