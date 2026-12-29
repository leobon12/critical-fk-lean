import CriticalFK.P659Coordinates
import CriticalFK.P656Boundary
import Mathlib.Logic.Equiv.Fintype

/-! Transport of the positive-perimeter birth keys. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P659
open I01 S03

def sortedImage (φ : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map φ).mergeSort (· ≤ ·)

theorem sortedImage_injective {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    {a b : List ℕ} (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (h : sortedImage φ a = sortedImage φ b) : a = b := by
  have hp : (a.map φ).Perm (b.map φ) := by
    apply (List.mergeSort_perm (a.map φ) (· ≤ ·)).symm.trans
    change (sortedImage φ a).Perm (b.map φ)
    rw [h]
    exact List.mergeSort_perm _ _
  exact ((List.map_perm_map_iff hφ).mp hp).eq_of_pairwise' ha hb

theorem sortedImage_perm (φ : ℕ → ℕ) {a b : List ℕ} (h : a.Perm b) :
    sortedImage φ a = sortedImage φ b := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) _)
    (List.pairwise_mergeSort' (· ≤ ·) _)
  exact (List.mergeSort_perm _ _).trans ((h.map φ).trans (List.mergeSort_perm _ _).symm)

def turnColor (blue : Bool) (c : ℕ) : ℕ := if blue then c else 1-c

theorem turnColor_injective (blue : Bool) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : turnColor blue a = turnColor blue b) : a = b := by
  cases blue <;> simp only [turnColor, Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- Only sorted, nonempty boundaries of the disk are transported. -/
def birthMap (φ : ℕ → ℕ) (blue : Bool) (inside : Set ℕ) : List ℕ → Option (List ℕ)
  | c :: a :: l => if c ≤ 1 ∧ a = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·) ∧
      ∀ i ∈ l, i ∈ inside then some (turnColor blue c :: 0 :: sortedImage φ l) else none
  | _ => none

theorem birthMap_some {φ : ℕ → ℕ} {blue : Bool} {inside : Set ℕ}
    {a v : List ℕ} (h : birthMap φ blue inside a = some v) :
    ∃ c l, a = c :: 0 :: l ∧ c ≤ 1 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·) ∧
      (∀ i ∈ l, i ∈ inside) ∧ v = turnColor blue c :: 0 :: sortedImage φ l := by
  cases a with
  | nil => simp [birthMap] at h
  | cons c a =>
    cases a with
    | nil => simp [birthMap] at h
    | cons t l =>
      simp only [birthMap] at h
      split at h
      · rename_i hc
        rcases hc with ⟨hc, rfl, hl, hs, hi⟩
        exact ⟨c,l,rfl,hc,hl,hs,hi,(Option.some.inj h).symm⟩
      · contradiction

theorem birthMap_injective {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    (blue : Bool) (inside : Set ℕ) {a b v : List ℕ}
    (ha : birthMap φ blue inside a = some v) (hb : birthMap φ blue inside b = some v) : a = b := by
  obtain ⟨c,l,rfl,hc,hl,hs,hi,hv⟩ := birthMap_some ha
  obtain ⟨c',l',rfl,hc',hl',hs',hi',hv'⟩ := birthMap_some hb
  have he := List.cons.inj (hv.symm.trans hv')
  have hcol := turnColor_injective blue hc hc' he.1
  have hlist := sortedImage_injective hφ hs hs' (List.cons.inj he.2).2
  rw [hcol,hlist]

theorem birthMap_separate {φ ψ : ℕ → ℕ} {blue red : Bool} {inside outside : Set ℕ}
    (hsep : ∀ a ∈ inside, ∀ b ∈ outside, φ a ≠ ψ b) {a b v : List ℕ}
    (ha : birthMap φ blue inside a = some v) (hb : birthMap ψ red outside b = some v) : False := by
  obtain ⟨c,l,rfl,hc,hl,hs,hi,hv⟩ := birthMap_some ha
  obtain ⟨c',l',rfl,hc',hl',hs',hi',hv'⟩ := birthMap_some hb
  have he : sortedImage φ l = sortedImage ψ l' := (List.cons.inj (List.cons.inj (hv.symm.trans hv')).2).2
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil l hl
  have hm : φ t ∈ sortedImage φ l := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [he] at hm
  obtain ⟨s,hs,heq⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hm)
  exact hsep t (hi t ht) s (hi' s hs) heq.symm

theorem occurrence_permutation {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {D : S08.Filling} (f : DiskDart D.2 → TutteSide M) (g : DiskDart D.2 → TutteSide N)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ φ : Equiv.Perm ℕ, ∀ a, φ (sideNumber (f a)) = sideNumber (g a) :=
  Equiv.Perm.exists_extending_pair _ _ (P656.sideNumber_injective.comp hf)
    (P656.sideNumber_injective.comp hg)

theorem boundary_transport {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    (D : EmbeddedDisk M) (E : EmbeddedDisk N) (h : D.filling = E.filling)
    (φ : ℕ → ℕ) (he : ∀ a, sideNumber (E.dart (h ▸ a)) = φ (sideNumber (D.dart a))) :
    E.boundary = D.boundary.map φ := by
  rcases D with ⟨D,f,t,b⟩
  rcases E with ⟨E,g,u,c⟩
  dsimp only at h he
  subst E
  simp only [EmbeddedDisk.boundary]
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i hi
  cases hd : boundaryDart D.2 i <;> simp [hd,he]

theorem birthMap_key {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    (D : EmbeddedDisk M) (E : EmbeddedDisk N) (φ : ℕ → ℕ) (blue : Bool) (inside : Set ℕ)
    (hp : 0 < D.filling.1) (hq : 0 < E.filling.1)
    (hb : E.boundary = D.boundary.map φ)
    (hc : (if E.blue then 1 else 0) = turnColor blue (if D.blue then 1 else 0))
    (hi : ∀ i ∈ D.boundary, i ∈ inside) : birthMap φ blue inside D.key = some E.key := by
  have hs : (D.boundary.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) _
  have hn : D.boundary.mergeSort (· ≤ ·) ≠ [] := by
    intro he
    have hlen := (List.mergeSort_perm D.boundary (· ≤ ·)).length_eq
    rw [he,List.length_nil,P656.boundary_length] at hlen
    omega
  have hh : ∀ i ∈ D.boundary.mergeSort (· ≤ ·), i ∈ inside :=
    fun i h => hi i ((List.mergeSort_perm _ _).mem_iff.mp h)
  simp only [EmbeddedDisk.key,Nat.ne_of_gt hp,Nat.ne_of_gt hq,ite_false,birthMap]
  rw [ite_eq_left ⟨by split <;> omega,True.intro,hn,hs,hh⟩,← hc,hb]
  congr 3
  exact sortedImage_perm φ (List.mergeSort_perm _ _)

end CriticalFK.P659

#print axioms CriticalFK.P659.birthMap_key
#print axioms CriticalFK.P659.birthMap_injective
#print axioms CriticalFK.P659.birthMap_separate
