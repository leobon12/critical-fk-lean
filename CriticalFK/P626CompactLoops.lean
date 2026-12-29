import CriticalFK.P626Loops
import CriticalFK.P38JordanBoundary
import IGBlueprint.Lib.N9_4CutLocal
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Pullback of a locally finite collection through a compact embedding. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3

theorem simple_pullback {K A : Set Sphere} {F : Sphere → Sphere}
    (hK : IsCompact K) (hc : ContinuousOn F K) (hi : InjOn F K)
    (hA : A ⊆ K) {L : Loop} (hs : L.IsSimple) (hL : L.trace ⊆ F '' A) :
    ∃ L' : Loop, L'.IsSimple ∧ L'.trace ⊆ A ∧
      L'.trace = Function.invFunOn F K '' L.trace ∧ F '' L'.trace = L.trace := by
  let g := Function.invFunOn F K
  have hg : ContinuousOn g (F '' K) :=
    Lib.N9_4.continuousOn_invFunOn_image hK.isClosed hc hi
  obtain ⟨η, rfl, hη⟩ := hs
  have hr (t : LoopCircle) : η t ∈ F '' A := hL (by rw [trace_loopOf]; exact mem_range_self t)
  have hm : MapsTo η univ (F '' K) := fun t _ => image_mono hA (hr t)
  let η' : ParametrizedLoop := ⟨fun t => g (η t),
    continuousOn_univ.1 (hg.comp η.continuous.continuousOn hm)⟩
  have hleft (y : Sphere) (hy : y ∈ F '' K) : F (g y) = y :=
    Function.invFunOn_eq hy
  have hinj : Function.Injective η' := by
    intro s t he
    apply hη
    have hh := congrArg F he
    exact (hleft _ (hm (mem_univ s))).symm.trans
      (hh.trans (hleft _ (hm (mem_univ t))))
  have htrace : (loopOf η').trace = g '' (loopOf η).trace := by
    rw [trace_loopOf, trace_loopOf, ← range_comp]
    rfl
  refine ⟨loopOf η', ⟨η', rfl, hinj⟩, ?_, htrace, ?_⟩
  · rw [htrace]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hL hy
    simpa only [g, hi.leftInvOn_invFunOn (hA hx)] using hx
  · rw [htrace, image_image]
    exact image_congr (fun y hy => hleft y (image_mono hA (hL hy))) |>.trans (image_id _)

/-- Compact injectivity supplies the uniform inverse modulus needed to
retain local finiteness. No ambient extension of the chart is required. -/
theorem loopsBy_compact {K A : Set Sphere} {F : Sphere → Sphere}
    (hK : IsCompact K) (hc : ContinuousOn F K) (hi : InjOn F K)
    (hA : A ⊆ K) {Γ : LoopCollection}
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ Δ, LoopsBy F A (F '' A) Γ Δ := by
  let I := {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ F '' A}
  have hp (i : I) := simple_pullback hK hc hi hA (hs i.1) i.2
  let l : I → NonconstantLoop := fun i =>
    ⟨(hp i).choose, P38.simple_loop_positive_diameter (hp i).choose_spec.1⟩
  have hl (i : I) : (l i).val.IsSimple ∧ (l i).val.trace ⊆ A ∧
      (l i).val.trace = Function.invFunOn F K '' (occurrenceLoop i.1).trace ∧
      F '' (l i).val.trace = (occurrenceLoop i.1).trace := (hp i).choose_spec
  have hfinite : P38.LocallyFiniteLoops l := by
    intro ε hε
    let g := Function.invFunOn F K
    have hg : ContinuousOn g (F '' K) :=
      Lib.N9_4.continuousOn_invFunOn_image hK.isClosed hc hi
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
      ((hK.image_of_continuousOn hc).uniformContinuousOn_of_continuous hg)
      ε hε
    have hb : ∀ i : I, Bornology.IsBounded (occurrenceLoop i.1).trace :=
      fun i => isCompact_univ.isBounded.subset (subset_univ _)
    have hsmall (i : I) (hd : (occurrenceLoop i.1).diameter ≤ δ / 2) :
        (l i).val.diameter ≤ ε := by
      rw [Loop.diameter, (hl i).2.2.1]
      apply Metric.diam_le_of_forall_dist_le hε.le
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hδg x (image_mono hA (i.2 hx)) y (image_mono hA (i.2 hy))
        (((Metric.dist_le_diam_of_mem (hb i) hx hy).trans hd).trans_lt
          (half_lt_self hδ))).le
    apply ((finite_large_occurrences Γ (δ / 2) (half_pos hδ)).preimage
      (f := fun i : I => i.1) Subtype.val_injective.injOn).subset
    intro i hi'
    exact lt_of_not_ge (fun hd => (hsmall i hd).not_gt hi')
  let Δ := P38.indexedCollection l hfinite
  let e := P38.indexedOccurrenceEquiv l hfinite
  refine ⟨Δ, e.symm, fun j => ?_⟩
  have he : occurrenceLoop j = (l (e.symm j)).val := by
    have hh := P38.indexedOccurrenceEquiv_loop l hfinite (e.symm j)
    change occurrenceLoop (e (e.symm j)) = _ at hh
    exact (congrArg occurrenceLoop (e.apply_symm_apply j)).symm.trans hh
  rw [he]
  exact ⟨(hl _).1, (hl _).2.1, (hl _).2.2.2.symm⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.loopsBy_compact
