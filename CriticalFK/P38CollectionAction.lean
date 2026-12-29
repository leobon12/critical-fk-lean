import CriticalFK.P38Mobius
import CriticalFK.P38LawAssembly

/-! The sphere action on collections is a genuine action, and invariance
under affine maps and inversion suffices for every Möbius transformation. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem loop_map_refl (a : Loop) : a.map (Homeomorph.refl Sphere) = a := by
  obtain ⟨η, rfl⟩ := Quot.exists_rep a
  change (loopOf η).map _ = loopOf η
  rw [loop_map_wellDefined]
  rfl

theorem loop_map_trans (f g : Sphere ≃ₜ Sphere) (a : Loop) :
    a.map (f.trans g) = (a.map f).map g := by
  obtain ⟨η, rfl⟩ := Quot.exists_rep a
  change (loopOf η).map _ = ((loopOf η).map _).map _
  rw [loop_map_wellDefined, loop_map_wellDefined, loop_map_wellDefined]
  rfl

theorem mapCollection_refl (Γ : LoopCollection) :
    mapCollection (Homeomorph.refl Sphere) Γ = Γ := by
  apply (imageCollection_exists_unique _ Γ).unique (mapCollection_spec _ Γ)
  exact ⟨Equiv.refl _, fun i => (loop_map_refl (occurrenceLoop i)).symm⟩

theorem mapCollection_trans (f g : Sphere ≃ₜ Sphere) (Γ : LoopCollection) :
    mapCollection (f.trans g) Γ = mapCollection g (mapCollection f Γ) := by
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  obtain ⟨d, hd⟩ := mapCollection_spec g (mapCollection f Γ)
  apply (imageCollection_exists_unique _ Γ).unique (mapCollection_spec _ Γ)
  refine ⟨e.trans d, ?_⟩
  intro i
  change occurrenceLoop (d (e i)) = _
  rw [hd, he, loop_map_trans]

theorem loop_map_trace (f : Sphere ≃ₜ Sphere) (a : Loop) :
    (a.map f).trace = f '' a.trace := by
  obtain ⟨η, rfl⟩ := Quot.exists_rep a
  change ((loopOf η).map f).trace = f '' (loopOf η).trace
  rw [loop_map_wellDefined, trace_loopOf, trace_loopOf]
  exact Set.range_comp f η

theorem loop_map_simple (f : Sphere ≃ₜ Sphere) {a : Loop} (ha : a.IsSimple) :
    (a.map f).IsSimple := by
  obtain ⟨η, rfl, hη⟩ := ha
  refine ⟨(⟨f, f.continuous⟩ : C(Sphere, Sphere)).comp η, ?_, f.injective.comp hη⟩
  exact (loop_map_wellDefined f η).symm

theorem mapCollection_simple_disjoint (f : Sphere ≃ₜ Sphere) {Γ : LoopCollection}
    (hΓ : Γ.IsSimpleDisjoint) : (mapCollection f Γ).IsSimpleDisjoint := by
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  have hh (j : Occurrence (mapCollection f Γ)) :
      occurrenceLoop j = (occurrenceLoop (e.symm j)).map f := by
    simpa only [e.apply_symm_apply] using he (e.symm j)
  constructor
  · intro j
    rw [hh]
    exact loop_map_simple f (hΓ.1 _)
  · intro i j hij
    rw [hh i, hh j, loop_map_trace, loop_map_trace]
    exact (Set.disjoint_image_iff f.injective).mpr
      (hΓ.2 _ _ (fun h => hij (e.symm.injective h)))

theorem law_invariant_trans (ν : ProbabilityMeasure LoopCollection)
    (f g : Sphere ≃ₜ Sphere)
    (hf : ν.map (mapCollection f) = ν) (hg : ν.map (mapCollection g) = ν) :
    ν.map (mapCollection (f.trans g)) = ν := by
  apply Subtype.ext
  change (ν : Measure LoopCollection).map (mapCollection (f.trans g)) = _
  have he : mapCollection (f.trans g) = mapCollection g ∘ mapCollection f :=
    funext (mapCollection_trans f g)
  rw [he, ← Measure.map_map (mapCollection_continuous g).measurable
    (mapCollection_continuous f).measurable]
  have hf' := congrArg (fun P : ProbabilityMeasure LoopCollection =>
    (P : Measure LoopCollection)) hf
  have hg' := congrArg (fun P : ProbabilityMeasure LoopCollection =>
    (P : Measure LoopCollection)) hg
  exact (congrArg (Measure.map (mapCollection g)) hf').trans hg'

theorem law_mobius_invariant_of_generators (ν : ProbabilityMeasure LoopCollection)
    (haff : ∀ (a b : ℂ) (ha : a ≠ 0), ν.map (mapCollection (affineSphere a b ha)) = ν)
    (hinv : ν.map (mapCollection IGBlueprint.Lib.SphereTopology.invertHomeo) = ν)
    (M : Mobius) : ν.map (mapCollection (mobiusHomeomorph M)) = ν := by
  rcases mobiusHomeomorph_form M with ⟨a, b, ha, he⟩ | ⟨a, b, c, ha, he⟩
  · rw [he]
    exact haff a b ha
  · rw [he]
    apply law_invariant_trans
    · exact law_invariant_trans ν _ _ (haff 1 c one_ne_zero) hinv
    · exact haff a b ha

#print axioms mapCollection_trans
#print axioms mapCollection_simple_disjoint
#print axioms law_mobius_invariant_of_generators

end CriticalFK.P38
