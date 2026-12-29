import CriticalFK.P38IndexedCollection
import IGBlueprint.Lib.N46_1Band
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Jordan boundaries as the simple unrooted loops used by ST3. This is a
deterministic conversion of P25's geometric conclusion. Finiteness of large
boundaries remains a separate premise when assembling a layer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem parametrizedLoop_of_jordan_curve {C : Set Sphere}
    (hC : IGBlueprint.Lib.N46_1.IsLoop C) :
    ∃ η : ParametrizedLoop, Function.Injective η ∧ Set.range η = C := by
  obtain ⟨f, hfc, hfi, hfC⟩ := hC
  let e : LoopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let η : ParametrizedLoop :=
    ⟨fun t => f (e t), (hfc.domRestrict : Continuous (fun z : Circle => f z)).comp
      e.continuous⟩
  refine ⟨η, ?_, ?_⟩
  · intro s t h
    exact e.injective (Circle.coe_injective (hfi (e s).property (e t).property h))
  · change Set.range (fun t => f (e t)) = C
    rw [← hfC]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e t, (e t).property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.symm ⟨w, hw⟩, congrArg (fun x : Circle => f x) (e.apply_symm_apply _)⟩

theorem simple_loop_positive_diameter {a : Loop} (ha : a.IsSimple) :
    0 < a.diameter := by
  obtain ⟨η, rfl, hη⟩ := ha
  rw [Loop.diameter, trace_loopOf]
  apply Metric.diam_pos
  · let e : LoopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let s := e.symm (1 : Circle)
    let t := e.symm (-1 : Circle)
    have hst : s ≠ t := by
      intro h
      have he := congrArg (fun x => ((e x : Circle) : ℂ)) h
      change ((e (e.symm 1) : Circle) : ℂ) = (e (e.symm (-1)) : Circle) at he
      simp only [e.apply_symm_apply] at he
      norm_num at he
    exact ⟨η s, mem_range_self s, η t, mem_range_self t,
      fun h => hst (hη h)⟩
  · exact (isCompact_range η.continuous).isBounded

theorem jordan_boundary_exists_unique {U : Set Sphere} (hU : JordanDisk U) :
    ∃! a : NonconstantLoop, a.val.IsSimple ∧ a.val.trace = frontier U := by
  obtain ⟨η, hη, he⟩ := parametrizedLoop_of_jordan_curve
    (IGBlueprint.Lib.N46_1.disk_rim U hU).2
  have hs : (loopOf η).IsSimple := ⟨η, rfl, hη⟩
  refine ⟨⟨loopOf η, simple_loop_positive_diameter hs⟩,
    ⟨hs, (trace_loopOf η).trans he⟩, ?_⟩
  intro a ha
  apply Subtype.ext
  exact simple_loop_eq_of_trace ha.1 hs (ha.2.trans ((trace_loopOf η).trans he).symm)

def jordanBoundary (U : Set Sphere) (hU : JordanDisk U) : NonconstantLoop :=
  (jordan_boundary_exists_unique hU).exists.choose

theorem jordanBoundary_spec (U : Set Sphere) (hU : JordanDisk U) :
    (jordanBoundary U hU).val.IsSimple ∧
      (jordanBoundary U hU).val.trace = frontier U :=
  (jordan_boundary_exists_unique hU).exists.choose_spec

theorem jordanBoundary_diameter (U : Set Sphere) (hU : JordanDisk U) :
    (jordanBoundary U hU).val.diameter = Metric.diam (frontier U) := by
  rw [Loop.diameter, (jordanBoundary_spec U hU).2]

theorem jordanLayerLoops_exists {U : Window} {A : S10.Layer}
    (hj : ∀ n, S10.CellIndex U A n → JordanDisk (onSphere (S10.cell U A n)))
    (hf : ∀ ε > 0, {n : {n : ℕ // S10.CellIndex U A n} |
      ε < Metric.diam (frontier (onSphere (S10.cell U A n)))}.Finite) :
    ∃! Γ, JordanLayerLoops U A Γ := by
  let l (n : {n : ℕ // S10.CellIndex U A n}) :=
    jordanBoundary (onSphere (S10.cell U A n)) (hj n n.property)
  have hl : LocallyFiniteLoops l := by
    intro ε hε
    simpa only [l, jordanBoundary_diameter] using hf ε hε
  apply existsUnique_jordanLayerLoops
  refine ⟨indexedCollection l hl, indexedOccurrenceEquiv l hl, ?_⟩
  intro n
  rw [indexedOccurrenceEquiv_loop]
  exact jordanBoundary_spec _ _

theorem jordanLayerLoops_disjoint {U : Window} {A : S10.Layer}
    {Γ : LoopCollection} (hΓ : JordanLayerLoops U A Γ)
    (hd : ∀ n m, S10.CellIndex U A n → S10.CellIndex U A m → n ≠ m →
      Disjoint (frontier (onSphere (S10.cell U A n)))
        (frontier (onSphere (S10.cell U A m)))) : Γ.IsSimpleDisjoint := by
  refine ⟨jordanLayerLoops_simple hΓ, ?_⟩
  obtain ⟨e, he⟩ := hΓ
  intro i j hij
  have ht (k : Occurrence Γ) := (he (e.symm k)).2
  simp only [e.apply_symm_apply] at ht
  rw [ht i, ht j]
  apply hd _ _ (e.symm i).property (e.symm j).property
  intro hn
  exact hij (e.symm.injective (Subtype.ext hn))

#print axioms jordan_boundary_exists_unique
#print axioms jordanLayerLoops_exists
#print axioms jordanLayerLoops_disjoint

end CriticalFK.P38
