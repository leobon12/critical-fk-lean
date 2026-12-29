import CriticalFK.P491FlagLoops
import CriticalFK.P70SegmentFibers
import CriticalFK.P84Area

/-! An isomorphism of the two interface neighbours transports the entire trace. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open ST1 S03 P70 P84

abbrev LoopFlags {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2) :=
  {t : Flag n // comp M t = i}

def loopLink {n : ℕ+} {M : Decorated n} {i : Interface M.1.val M.2}
    (t : LoopFlags M i) : LoopFlags M i :=
  ⟨across M.1.val 1 t.val, (link_component M t.val).trans t.property⟩

def loopSeam {n : ℕ+} {M : Decorated n} {i : Interface M.1.val M.2}
    (t : LoopFlags M i) : LoopFlags M i :=
  ⟨seam M t.val, (seam_component M t.val).trans t.property⟩

structure InterfaceIso {m n : ℕ+} (M : Decorated m) (N : Decorated n)
    (i : Interface M.1.val M.2) (j : Interface N.1.val N.2) where
  flags : LoopFlags M i ≃ LoopFlags N j
  link : ∀ t, flags (loopLink t) = loopLink (flags t)
  seam : ∀ t, flags (loopSeam t) = loopSeam (flags t)

abbrev LoopTrace {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2) :=
  {z : FlagSphere M.1.val // z ∈ interfaceTrace M.1.val M.2 i}

def traceSegment {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2)
    (x : LoopFlags M i × unitInterval) : LoopTrace M i :=
  ⟨flagInclusion M.1.val x.1.val (segmentPoint M.2 x.1.val x.2),
    x.1.val, x.1.property, x.2, rfl⟩

lemma traceSegment_surjective {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2) :
    Function.Surjective (traceSegment M i) := by
  rintro ⟨z, t, ht, s, rfl⟩
  exact ⟨(⟨t, ht⟩, s), rfl⟩

lemma traceSegment_continuous {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2) :
    Continuous (traceSegment M i) := by
  apply Continuous.subtype_mk
  exact continuous_quotient_mk'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (by
      apply continuous_prod_of_discrete_left.mpr
      intro t
      exact segmentPoint_continuous M.2 t.val))

lemma compact_factor {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y]
    {q : X → Y} (hq : Continuous q) (hs : Function.Surjective q)
    {f : X → Z} (hf : Continuous f) (h : ∀ x y, q x = q y → f x = f y) :
    ∃ g : Y → Z, Continuous g ∧ g ∘ q = f := by
  let g : Y → Z := fun y => f (hs y).choose
  have hg : g ∘ q = f := funext fun x => h _ x (hs (q x)).choose_spec
  refine ⟨g, ?_, hg⟩
  apply (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
  rw [hg]; exact hf

namespace InterfaceIso
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n}
  {i : Interface M.1.val M.2} {j : Interface N.1.val N.2} (e : InterfaceIso M N i j)

def symm : InterfaceIso N M j i where
  flags := e.flags.symm
  link t := e.flags.injective (by rw [Equiv.apply_symm_apply, e.link, Equiv.apply_symm_apply])
  seam t := e.flags.injective (by rw [Equiv.apply_symm_apply, e.seam, Equiv.apply_symm_apply])

lemma trace_fiber (x y : LoopFlags M i × unitInterval)
    (h : traceSegment M i x = traceSegment M i y) :
    traceSegment N j (e.flags x.1, x.2) = traceSegment N j (e.flags y.1, y.2) := by
  obtain ⟨hs, ht⟩ := (segment_fibers M _ _ _ _).mp (congrArg Subtype.val h)
  apply Subtype.ext
  apply (segment_fibers N _ _ _ _).mpr
  refine ⟨hs, ?_⟩
  rcases ht with ht | ⟨hz, ht⟩ | ⟨ho, ht⟩
  · exact Or.inl (congrArg Subtype.val (congrArg e.flags (Subtype.ext ht)))
  · refine Or.inr (Or.inl ⟨hz, ?_⟩)
    have he : loopLink x.1 = y.1 := Subtype.ext ht
    exact congrArg Subtype.val ((e.link x.1).symm.trans (congrArg e.flags he))
  · refine Or.inr (Or.inr ⟨ho, ?_⟩)
    have he : loopSeam x.1 = y.1 := Subtype.ext ht
    exact congrArg Subtype.val ((e.seam x.1).symm.trans (congrArg e.flags he))

lemma trace_transport : ∃ g : LoopTrace M i → LoopTrace N j,
    Continuous g ∧ ∀ x, g (traceSegment M i x) = traceSegment N j (e.flags x.1, x.2) := by
  haveI := flagSphere_t2 M.1.val
  have hc : Continuous (fun x : LoopFlags M i × unitInterval => (e.flags x.1, x.2)) :=
    (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd
  obtain ⟨g, hg, he⟩ := compact_factor (traceSegment_continuous M i)
    (traceSegment_surjective M i) ((traceSegment_continuous N j).comp hc) e.trace_fiber
  exact ⟨g, hg, fun x => congrFun he x⟩

def traceMap : LoopTrace M i → LoopTrace N j := e.trace_transport.choose

lemma traceMap_continuous : Continuous e.traceMap := e.trace_transport.choose_spec.1

lemma traceMap_segment (x : LoopFlags M i × unitInterval) :
    e.traceMap (traceSegment M i x) = traceSegment N j (e.flags x.1, x.2) :=
  e.trace_transport.choose_spec.2 x

lemma traceMap_inverse : Function.LeftInverse e.symm.traceMap e.traceMap := by
  intro x
  obtain ⟨y, rfl⟩ := traceSegment_surjective M i x
  rw [traceMap_segment, traceMap_segment]
  simp only [symm, Equiv.symm_apply_apply]

def traceHomeomorph : LoopTrace M i ≃ₜ LoopTrace N j where
  toFun := e.traceMap
  invFun := e.symm.traceMap
  left_inv := e.traceMap_inverse
  right_inv := by
    intro x
    obtain ⟨y, rfl⟩ := traceSegment_surjective N j x
    rw [traceMap_segment, traceMap_segment]
    simp only [symm, Equiv.apply_symm_apply]
  continuous_toFun := e.traceMap_continuous
  continuous_invFun := e.symm.traceMap_continuous

end InterfaceIso
end CriticalFK.P491
