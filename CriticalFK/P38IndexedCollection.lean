import CriticalFK.P38LayerSelector
import CriticalFK.P38Tree

/-! Assemble a locally finite indexed family into ST3's multiset of loops.
The index-to-occurrence equivalence preserves repeated copies. No cardinal
of an infinite fiber is used as a multiplicity. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Classical

namespace CriticalFK.P38
open ST3

def LocallyFiniteLoops {ι : Type*} (l : ι → NonconstantLoop) : Prop :=
  ∀ ε > 0, {i | ε < (l i).val.diameter}.Finite

theorem finite_loop_fiber {ι : Type*} {l : ι → NonconstantLoop}
    (hl : LocallyFiniteLoops l) (a : NonconstantLoop) : {i | l i = a}.Finite := by
  apply (hl (a.val.diameter / 2) (by linarith [a.property])).subset
  intro i hi
  change a.val.diameter / 2 < (l i).val.diameter
  rw [hi]
  linarith [a.property]

def indexedCollection {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) : LoopCollection where
  multiplicity a := Nat.card {i // l i = a}
  locallyFinite ε hε := by
    apply ((hl ε hε).image l).subset
    intro a ha
    obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.mp ha.2).1
    exact ⟨i, by change ε < (l i).val.diameter; rw [hi]; exact ha.1, hi⟩

def loopFiberEquiv {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) (a : NonconstantLoop) :
    {i // l i = a} ≃ Fin ((indexedCollection l hl).multiplicity a) := by
  letI : Fintype {i // l i = a} := (finite_loop_fiber hl a).fintype
  exact Fintype.equivFinOfCardEq Fintype.card_eq_nat_card

def sigmaOccurrenceEquiv (Γ : LoopCollection) :
    ((a : NonconstantLoop) × Fin (Γ.multiplicity a)) ≃ Occurrence Γ where
  toFun p := ⟨(p.1, p.2.val), p.2.isLt⟩
  invFun i := ⟨i.val.1, ⟨i.val.2, i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def indexedOccurrenceEquiv {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) : ι ≃ Occurrence (indexedCollection l hl) :=
  (Equiv.sigmaFiberEquiv l).symm.trans
    ((Equiv.sigmaCongrRight (loopFiberEquiv l hl)).trans
      (sigmaOccurrenceEquiv (indexedCollection l hl)))

@[simp] theorem indexedOccurrenceEquiv_loop {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) (i : ι) :
    occurrenceLoop (indexedOccurrenceEquiv l hl i) = (l i).val := rfl

theorem indexedCollection_unique {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) {Γ : LoopCollection}
    (e : ι ≃ Occurrence Γ) (he : ∀ i, occurrenceLoop (e i) = (l i).val) :
    Γ = indexedCollection l hl := by
  apply collection_eq_of_occurrence_equiv (e.symm.trans (indexedOccurrenceEquiv l hl))
  intro i
  change occurrenceLoop (indexedOccurrenceEquiv l hl (e.symm i)) = occurrenceLoop i
  rw [indexedOccurrenceEquiv_loop, ← he, e.apply_symm_apply]

theorem indexedCollection_simple_disjoint {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l)
    (hs : ∀ i, (l i).val.IsSimple)
    (hd : Pairwise (fun i j => Disjoint (l i).val.trace (l j).val.trace)) :
    (indexedCollection l hl).IsSimpleDisjoint := by
  let e := indexedOccurrenceEquiv l hl
  have he (j : Occurrence (indexedCollection l hl)) :
      occurrenceLoop j = (l (e.symm j)).val := by
    have hh := indexedOccurrenceEquiv_loop l hl (e.symm j)
    change occurrenceLoop (e (e.symm j)) = _ at hh
    simpa only [e.apply_symm_apply] using hh
  constructor
  · intro j
    rw [he]
    exact hs _
  · intro i j hij
    rw [he i, he j]
    exact hd (fun h => hij (e.symm.injective h))

/-- Deterministic assembly of all generations, with an exact occurrence
description. The three geometric inputs are per-level finiteness, monotonicity
along ancestors, and shrinking on every infinite branch. -/
theorem nested_collection_exists_unique {α : ℕ → Type*}
    (π : {i j : ℕ} → i ≤ j → α j → α i)
    (π_refl : ∀ i (a : α i), π le_rfl a = a)
    (π_trans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (a : α k),
      π hij (π hjk a) = π (hij.trans hjk) a)
    (l : (n : ℕ) → α n → NonconstantLoop)
    (w : (n : ℕ) → α n → ℝ)
    (hbound : ∀ n a, (l n a).val.diameter ≤ w n a)
    (hmono : ∀ i j (hij : i ≤ j) (a : α j), w j a ≤ w i (π hij a))
    (hfinite : ∀ n ε, 0 < ε → {a : α n | ε ≤ w n a}.Finite)
    (hbranch : ∀ f : (n : ℕ) → α n,
      (∀ i j (hij : i ≤ j), π hij (f j) = f i) →
      Tendsto (fun n => w n (f n)) atTop (𝓝 0)) :
    ∃! Γ : LoopCollection, ∃ e : ((n : ℕ) × α n) ≃ Occurrence Γ,
      ∀ a, occurrenceLoop (e a) = (l a.1 a.2).val := by
  let L : ((n : ℕ) × α n) → NonconstantLoop := fun a => l a.1 a.2
  have hL : LocallyFiniteLoops L := by
    intro ε hε
    apply (finite_large_nodes π π_refl π_trans w hmono hfinite hbranch hε).subset
    intro a ha
    exact (show ε < (l a.1 a.2).val.diameter from ha).le.trans (hbound a.1 a.2)
  refine ⟨indexedCollection L hL, ⟨indexedOccurrenceEquiv L hL, fun _ => rfl⟩, ?_⟩
  rintro Γ ⟨e, he⟩
  exact indexedCollection_unique L hL e he

#print axioms indexedOccurrenceEquiv_loop
#print axioms indexedCollection_unique
#print axioms nested_collection_exists_unique

end CriticalFK.P38
