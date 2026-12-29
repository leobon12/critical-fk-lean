import CriticalFK.P70InterfaceLabels
import CriticalFK.P70CircleQuotient

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70
open ST1 S03

def InterfaceLabel.traceMap {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2}
    (l : InterfaceLabel M L) (a : Fin l.size × unitInterval) : interfaceTrace M.1.val M.2 L :=
  ⟨orientedSegment M (l.flag a.1) a.2,
    l.flag a.1, l.component a.1, orientedParameter (l.flag a.1) a.2, rfl⟩

theorem InterfaceLabel.traceMap_continuous {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2}
    (l : InterfaceLabel M L) : Continuous l.traceMap := by
  apply Continuous.subtype_mk
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun s : unitInterval => Quotient.mk _
    (l.flag i, segmentPoint M.2 (l.flag i) (orientedParameter (l.flag i) s)))
  apply continuous_quotient_mk'.comp
  apply Continuous.prodMk continuous_const
  apply (segmentPoint_continuous M.2 (l.flag i)).comp
  unfold orientedParameter
  split
  · exact continuous_id
  · exact unitInterval.continuous_symm

theorem InterfaceLabel.traceMap_surjective {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2}
    (l : InterfaceLabel M L) : Function.Surjective l.traceMap := by
  intro z
  obtain ⟨t, ht, s, hs⟩ := z.property
  obtain ⟨i, hi⟩ := l.surjective t ht
  refine ⟨(i, orientedParameter t s), Subtype.ext ?_⟩
  change orientedSegment M (l.flag i) (orientedParameter t s) = z.val
  rw [hi]
  unfold orientedSegment
  rw [orientedParameter_involutive]
  exact hs.symm

theorem InterfaceLabel.traceMap_fibers {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2}
    (l : InterfaceLabel M L) (a b : Fin l.size × unitInterval) :
    l.traceMap a = l.traceMap b ↔ circleCoordinate a.1 a.2 = circleCoordinate b.1 b.2 := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, r⟩
  rw [Subtype.ext_iff]
  change orientedSegment M (l.flag i) s = orientedSegment M (l.flag j) r ↔ _
  constructor
  · intro h
    rcases (orientedSegment_fibers M (l.flag i) (l.flag j) s r).mp h with
      ⟨hf, hs⟩ | ⟨hs, hr, hf⟩ | ⟨hs, hr, hf⟩
    · have hij := l.injective hf
      rw [hij, hs]
    · have hij : finiteSucc i = j := l.injective ((l.next i).trans hf)
      rw [hs, hr, ← hij]
      exact circleCoordinate_end i
    · have hij : finiteSucc j = i := l.injective ((l.next j).trans hf)
      rw [hs, hr, ← hij]
      exact (circleCoordinate_end j).symm
  · intro h
    rcases circleCoordinate_fibers l.positive i j s r h with
      ⟨hij, hs⟩ | ⟨hs, hr, hij⟩ | ⟨hs, hr, hij⟩
    · rw [hij, hs]
    · rw [hs, hr, hij, l.next]
      exact orientedSegment_end M (l.flag i)
    · rw [hs, hr, hij, l.next]
      exact (orientedSegment_end M (l.flag j)).symm

def interfaceCircle {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) :
    LoopCircle ≃ₜ interfaceTrace M.1.val M.2 L := by
  letI : T2Space (FlagSphere M.1.val) := flagSphere_t2 M.1.val
  let l := interfaceLabel M L
  exact circleQuotientHomeo l.positive l.traceMap l.traceMap_continuous
    l.traceMap_surjective l.traceMap_fibers

#print axioms interfaceCircle
end CriticalFK.P70
