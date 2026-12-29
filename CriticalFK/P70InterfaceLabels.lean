import CriticalFK.P70OrientedSegments
import CriticalFK.P70CircleCoordinates

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

structure InterfaceLabel {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) where
  size : ℕ
  positive : 0 < size
  flag : Fin size → ST1.Flag n
  component : ∀ i, (interfaceGraph M.1.val M.2).connectedComponentMk (flag i) = L
  injective : Function.Injective flag
  surjective : ∀ t, (interfaceGraph M.1.val M.2).connectedComponentMk t = L → ∃ i, flag i = t
  next : ∀ i, flag (finiteSucc i) = interfaceNext M (flag i)

def interfaceGraphIso {n : ℕ+} (M : Decorated n) :
    permGraph (interfacePerm M) ≃g interfaceGraph M.1.val M.2 where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro t u; change _ ↔ (permGraph (interfacePerm M)).Adj t u; rw [interfacePerm_graph]; rfl

def interfaceLabel {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : InterfaceLabel M L := by
  let e := (interfaceGraphIso M).connectedComponentEquiv
  let c := e.symm L
  let p := interfacePerm M
  let f := cycleLabel p c
  have hmk : ∀ t, e ((permGraph p).connectedComponentMk t) =
      (interfaceGraph M.1.val M.2).connectedComponentMk t := fun _ => rfl
  refine { size := (cycleSet p c).card
           positive := Finset.card_pos.mpr (cycleSet_nonempty p c)
           flag := fun i => (f i).val
           component := ?_
           injective := ?_
           surjective := ?_
           next := ?_ }
  · intro i
    have hi := (Finset.mem_filter.mp (f i).property).2
    rw [← hmk, hi]
    exact e.apply_symm_apply L
  · intro i j h
    exact f.injective (Subtype.ext h)
  · intro t ht
    have hc : (permGraph p).connectedComponentMk t = c := by
      apply e.injective
      rw [hmk, ht]
      exact (e.apply_symm_apply L).symm
    let a : {t // t ∈ cycleSet p c} := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    exact ⟨f.symm a, congrArg Subtype.val (f.apply_symm_apply a)⟩
  · intro i
    exact cycleLabel_succ p c i

#print axioms interfaceLabel
end CriticalFK.P70
