import CriticalFK.P536Keys
import CriticalFK.I01DefsChartCompiler

/-! P536: Borel events for a sequence of sets of the sphere which is only known through the
events "the i-th set meets the compact set C": patch assignment, completeness, cover, upper limits. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P536
open I01 P564

variable {Y : Type} [MeasurableSpace Y]

def Hits (A : ℕ → Y → Set ST1.Sphere) : Prop :=
  ∀ i C, IsCompact C → MeasurableSet {y | (A i y ∩ C).Nonempty}

theorem Hits.union {A A' : ℕ → Y → Set ST1.Sphere} (h : Hits A) (h' : Hits A') :
    Hits fun i y => A i y ∪ A' i y := by
  intro i C hC
  convert (h i C hC).union (h' i C hC) using 1
  ext y
  simp only [mem_ofPred_eq, mem_union, union_inter_distrib_right, union_nonempty]

theorem Hits.subset_open {A : ℕ → Y → Set ST1.Sphere} (h : Hits A) (i : ℕ) {U : Set ST1.Sphere}
    (hU : IsOpen U) : MeasurableSet {y | A i y ⊆ U} := by
  convert (h i Uᶜ hU.isClosed_compl.isCompact).compl using 1
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, inter_compl_nonempty_iff, not_not]

theorem closure_meets (S C : Set ST1.Sphere) (hC : IsCompact C) :
    (closure S ∩ C).Nonempty ↔
      ∀ n : ℕ, (S ∩ Metric.cthickening (1 / ((n:ℝ)+1)) C).Nonempty := by
  constructor
  · rintro ⟨x,hx,hxC⟩ n
    obtain ⟨s,hs,hd⟩ := Metric.mem_closure_iff.1 hx (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨s,hs,Metric.mem_cthickening_of_dist_le s x _ C hxC (by rw [dist_comm]; exact hd.le)⟩
  · intro h
    by_contra hn
    have hd : Disjoint C (closure S) := by
      rw [Set.disjoint_iff_inter_eq_empty, inter_comm]
      exact not_nonempty_iff_eq_empty.1 hn
    obtain ⟨δ,hδ,hdis⟩ := hd.exists_thickenings hC isClosed_closure
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨s,hs,hsC⟩ := h n
    exact Set.disjoint_left.1 hdis (Metric.cthickening_subset_thickening' hδ hn C hsC)
      (Metric.self_subset_thickening hδ _ (subset_closure hs))

theorem upper_meets (A : ℕ → Set ST1.Sphere) {C : Set ST1.Sphere} (hC : IsCompact C) :
    (spatialUpperLimit A ∩ C).Nonempty ↔ ∀ k n : ℕ, ∃ j ≥ k,
      (A j ∩ Metric.cthickening (1 / ((n:ℝ)+1)) C).Nonempty := by
  have h1 : (spatialUpperLimit A ∩ C).Nonempty ↔
      ∀ k : ℕ, (closure (⋃ j ≥ k, A j) ∩ C).Nonempty := by
    constructor
    · rintro ⟨x,hx,hxC⟩ k
      exact ⟨x,mem_iInter.1 hx k,hxC⟩
    · intro h
      have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun k => closure (⋃ j ≥ k, A j) ∩ C)
        (fun k => inter_subset_inter_left _ (closure_mono
          (biUnion_subset_biUnion_left fun j (hj : j ≥ k+1) => (Nat.le_of_succ_le hj : j ≥ k))))
        h (hC.inter_left isClosed_closure) (fun k => isClosed_closure.inter hC.isClosed)
      obtain ⟨x,hx⟩ := this
      exact ⟨x,mem_iInter.2 fun k => (mem_iInter.1 hx k).1,(mem_iInter.1 hx 0).2⟩
  rw [h1]
  refine forall_congr' fun k => (closure_meets _ _ hC).trans (forall_congr' fun n => ?_)
  constructor
  · rintro ⟨x,hx,hxC⟩
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.1 hx
    exact ⟨j,hj,x,hx,hxC⟩
  · rintro ⟨j,hj,x,hx,hxC⟩
    exact ⟨x,mem_iUnion₂.2 ⟨j,hj,hx⟩,hxC⟩

theorem Hits.upper {A : ℕ → ℕ → Y → Set ST1.Sphere} (h : ∀ j, Hits (A j)) :
    Hits fun i y => spatialUpperLimit fun j => A j i y := by
  intro i C hC
  simp only [upper_meets _ hC, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j => ?_
  by_cases hj : j ≥ k
  · simpa only [hj, true_and] using h j i _ Metric.isClosed_cthickening.isCompact
  · simp [hj]

theorem upper_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) :=
  isClosed_iInter fun _ => isClosed_closure

theorem upper_empty : spatialUpperLimit (fun _ => ∅) = ∅ := by
  simp only [spatialUpperLimit, iUnion_empty, closure_empty]
  exact iInter_const _

variable {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated)
include hb

theorem patch_measurable {A : ℕ → Y → Set ST1.Sphere} (h : Hits A) (i : ℕ) :
    Measurable fun y => patchAssignment b (A i y) :=
  find_measurable (List.finRange B) (fun a y => (A i y ∩ b.protection a).Nonempty)
    fun a => measurableSet_setOfPred.1 (h i _ (hb.1 a).2.1)

theorem complete_measurable {A : ℕ → Y → Set ST1.Sphere} (h : Hits A)
    (r : Y → S12.Retention B ST1.Sphere)
    (hr : ∀ y i, (r y).pieces i ∪ (r y).star i = A i y)
    (ha : ∀ y i, (r y).assignment i = patchAssignment b (A i y)) :
    MeasurableSet {y | (r y).Complete b} := by
  simp only [S12.Retention.Complete, hr, ha]
  have hp (i : ℕ) (a : Fin B) : MeasurableSet {y | patchAssignment b (A i y) = some a} :=
    patch_measurable b hb h i (measurableSet_singleton (some a))
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
      (h i _ (hb.1 a).2.1).imp (hp i a)
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
      (hp i a).imp (h.subset_open i (hb.1 a).2.2.1)

theorem cover_measurable {A : ℕ → Y → Set ST1.Sphere} (h : Hits A)
    (hc : ∀ i y, IsClosed (A i y)) (N : ℕ) (hN : ∀ i y, N ≤ i → A i y = ∅)
    (r : Y → S12.Retention B ST1.Sphere)
    (hr : ∀ y i, (r y).pieces i ∪ (r y).star i = A i y)
    (ha : ∀ y i, (r y).assignment i = patchAssignment b (A i y)) (a : Fin B) :
    MeasurableSet {y | b.protection a ⊆ retentionRegion (r y) a} := by
  obtain ⟨T,hT,hTc,hTd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (b.protection a)).exists_countable_dense_subset
  have hR (y : Y) : retentionRegion (r y) a =
      ⋃ i ∈ Finset.range N, ⋃ (_ : patchAssignment b (A i y) = some a), A i y := by
    ext q
    simp only [retentionRegion, hr, ha, mem_iUnion, Finset.mem_range, exists_prop]
    refine exists_congr fun i => ⟨fun hq => ⟨?_,hq⟩, fun hq => hq.2⟩
    by_contra hi
    rw [hN i y (not_lt.1 hi)] at hq
    exact hq.2
  have hcl (y : Y) : IsClosed (retentionRegion (r y) a) := by
    rw [hR]
    exact isClosed_biUnion_finset fun i _ => isClosed_iUnion_of_finite fun _ => hc i y
  have he : {y | b.protection a ⊆ retentionRegion (r y) a} =
      ⋂ q ∈ T, ⋃ i : ℕ, {y | patchAssignment b (A i y) = some a} ∩ {y | (A i y ∩ {q}).Nonempty} := by
    ext y
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq, inter_singleton_nonempty]
    have : b.protection a ⊆ retentionRegion (r y) a ↔ T ⊆ retentionRegion (r y) a :=
      ⟨hT.trans, fun ht => hTd.trans (closure_minimal ht (hcl y))⟩
    rw [this]
    refine forall₂_congr fun q _ => ?_
    simp only [retentionRegion, hr, ha, mem_iUnion, exists_prop]
  rw [he]
  exact MeasurableSet.biInter hTc fun q _ => MeasurableSet.iUnion fun i =>
    (patch_measurable b hb h i (measurableSet_singleton (some a))).inter
      (h i _ isCompact_singleton)

end CriticalFK.P536
