import CriticalFK.S12DefsObservations
import CriticalFK.I01DefsRetention

/-! P596. Countably many families of separated buffers serve all finite families of
disjoint compact sets which leave a point free. The chart of a random gauge can thus be
chosen from the almost sure statements for deterministic buffers. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P596
open I01

/-- A compact set and an open set around it: a finite union of basic sets between them. -/
theorem basic_between {X : Type*} [TopologicalSpace X] {𝓑 : Set (Set X)}
    (h𝓑 : TopologicalSpace.IsTopologicalBasis 𝓑) {H O : Set X} (hH : IsCompact H) (hO : IsOpen O) (h : H ⊆ O) :
    ∃ A : Finset 𝓑, H ⊆ (⋃ B ∈ A, (B : Set X)) ∧ (⋃ B ∈ A, (B : Set X)) ⊆ O := by
  obtain ⟨t, ht⟩ := hH.elim_finite_subcover (fun B : {B : 𝓑 // (B : Set X) ⊆ O} => (B.1 : Set X))
    (fun B => h𝓑.isOpen B.1.2) fun x hx => by
      obtain ⟨B, hB, hxB, hBO⟩ := h𝓑.exists_subset_of_mem_open (h hx) hO
      exact mem_iUnion.2 ⟨⟨⟨B,hB⟩,hBO⟩,hxB⟩
  refine ⟨t.image Subtype.val, fun x hx => ?_, ?_⟩
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨B.1, Finset.mem_image_of_mem _ hB, hxB⟩
  · refine iUnion₂_subset fun B hB => ?_
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.1 hB
    exact B'.2

section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem common_margin {ι : Type*} [Finite ι] {H : ι → Set X} (hH : ∀ i, IsCompact (H i))
    (hd : Pairwise fun i l => Disjoint (H i) (H l)) :
    ∃ δ : ℝ, 0 < δ ∧ Pairwise fun i l =>
      Disjoint (Metric.cthickening δ (H i)) (Metric.cthickening δ (H l)) := by
  have h : ∀ q : ι × ι, ∀ᶠ δ : ℝ in 𝓝[>] 0, q.1 ≠ q.2 →
      Disjoint (Metric.cthickening δ (H q.1)) (Metric.cthickening δ (H q.2)) := by
    intro q
    by_cases hq : q.1 = q.2
    · exact .of_forall fun _ h => (h hq).elim
    · obtain ⟨δ, hδ, h⟩ := (hd hq).exists_cthickenings (hH q.1) (hH q.2).isClosed
      filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε _
      exact h.mono (Metric.cthickening_mono hε.2 _) (Metric.cthickening_mono hε.2 _)
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun i l hil => h1 (i,l) hil⟩

variable (X) in
/-- Finite unions of basic sets, one for each patch and one (index `none`) for a free place. -/
def BufferIndex (n : ℕ) : Type _ :=
  {A : Option (Fin n) → Finset (TopologicalSpace.countableBasis X) //
    (Pairwise fun i l => Disjoint (closure (⋃ B ∈ A i, (B : Set X))) (closure (⋃ B ∈ A l, (B : Set X)))) ∧
      (⋃ B ∈ A none, (B : Set X)).Nonempty}

instance (n : ℕ) : Countable (BufferIndex X n) := by
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  unfold BufferIndex; infer_instance

namespace BufferIndex
variable {n : ℕ} (A : BufferIndex X n)

def core (i : Option (Fin n)) : Set X := ⋃ B ∈ A.1 i, (B : Set X)

theorem core_open (i : Option (Fin n)) : IsOpen (A.core i) :=
  isOpen_biUnion fun B _ => (TopologicalSpace.isBasis_countableBasis X).isOpen B.2

theorem margin : ∃ δ : ℝ, 0 < δ ∧ Pairwise fun i l =>
    Disjoint (Metric.cthickening δ (closure (A.core i))) (Metric.cthickening δ (closure (A.core l))) :=
  common_margin (fun _ => isClosed_closure.isCompact) A.2.1

/-- The buffers of the patches; the free place is not listed. -/
def buffers : S12.PrivateBuffers n X where
  inner _ := ∅
  protection i := closure (A.core (some i))
  buffer i := Metric.thickening A.margin.choose (closure (A.core (some i)))

theorem separated : A.buffers.Separated := by
  have h := A.margin.choose_spec
  refine ⟨fun i => ⟨isCompact_empty, isClosed_closure.isCompact, Metric.isOpen_thickening,
    empty_subset _, Metric.self_subset_thickening h.1 _⟩, fun i l hil => ?_⟩
  exact (h.2 (fun e => hil (Option.some.inj e))).mono (Metric.thickening_subset_cthickening _ _)
    (Metric.thickening_subset_cthickening _ _)

theorem room : (interior ((⋃ i, A.buffers.protection i)ᶜ)).Nonempty := by
  refine A.2.2.mono (interior_maximal ?_ (A.core_open none))
  intro x hx hn
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  exact disjoint_left.1 (A.2.1 (i := none) (j := some i) (by simp)) (subset_closure hx) hi

end BufferIndex

/-- Every finite family of disjoint compact sets which misses a point lies inside of one
of the countably many families of protected sets. -/
theorem exists_buffers {n : ℕ} {H : Fin n → Set X} (hH : ∀ i, IsCompact (H i))
    (hd : Pairwise fun i l => Disjoint (H i) (H l)) {q : X} (hq : ∀ i, q ∉ H i) :
    ∃ A : BufferIndex X n, ∀ i, H i ⊆ interior (A.buffers.protection i) := by
  let G : Option (Fin n) → Set X := fun i => i.elim {q} H
  have hG : ∀ i, IsCompact (G i) := by rintro (_ | i); exacts [isCompact_singleton, hH i]
  have hGd : Pairwise fun i l => Disjoint (G i) (G l) := by
    rintro (_ | i) (_ | l) h
    · exact (h rfl).elim
    · exact disjoint_singleton_left.2 (hq l)
    · exact disjoint_singleton_right.2 (hq i)
    · exact hd fun e => h (congrArg some e)
  obtain ⟨δ, hδ, h⟩ := common_margin hG hGd
  choose A hA hA' using fun i => basic_between (TopologicalSpace.isBasis_countableBasis X) (hG i)
    Metric.isOpen_thickening (Metric.self_subset_thickening hδ (G i))
  have hc : ∀ i, closure (⋃ B ∈ A i, (B : Set X)) ⊆ Metric.cthickening δ (G i) := fun i =>
    closure_minimal ((hA' i).trans (Metric.thickening_subset_cthickening _ _)) Metric.isClosed_cthickening
  let I : BufferIndex X n := ⟨A, fun i l hil => (h hil).mono (hc i) (hc l), ⟨q, hA none rfl⟩⟩
  exact ⟨I, fun i => (hA (some i)).trans (interior_maximal subset_closure (I.core_open _))⟩

end

#print axioms exists_buffers

end CriticalFK.P596
