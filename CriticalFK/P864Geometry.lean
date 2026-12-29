import CriticalFK.P864Support
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P864
open I01

theorem spatial_union {A D : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere}
    (hA : SpatialSetLimit A K) (hD : SpatialSetLimit D K) :
    SpatialSetLimit (fun j => A j ∪ D j) K := by
  intro ε hε
  filter_upwards [hA ε hε, hD ε hε] with j hj hd
  constructor
  · intro x hx
    rcases hx with hx | hx
    · exact hj.1 x hx
    · exact hd.1 x hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hj.2 y hy
    exact ⟨x, Or.inl hx, hxy⟩

/-- A compact-hit test is continuous at a closed limiting set if every
nonempty hit can also be witnessed in the interior of the compact set. -/
theorem hit_eventually {A : ℕ → Set ST1.Sphere} {K H : Set ST1.Sphere}
    (hA : SpatialSetLimit A K) (hK : IsClosed K) (hH : IsCompact H)
    (hreg : (K ∩ H).Nonempty → (K ∩ interior H).Nonempty) :
    ∀ᶠ j in atTop, ((A j ∩ H).Nonempty ↔ (K ∩ H).Nonempty) := by
  by_cases hh : (K ∩ H).Nonempty
  · obtain ⟨y, hyK, hyH⟩ := hreg hh
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior y hyH
    filter_upwards [hA ε hε] with j hj
    obtain ⟨x, hx, hxy⟩ := hj.2 y hyK
    have hxH : x ∈ H := interior_subset (hb hxy)
    exact ⟨fun _ => hh, fun _ => ⟨x, hx, hxH⟩⟩
  · have hd : Disjoint H K := Set.disjoint_left.mpr fun x hxH hxK =>
      hh ⟨x, hxK, hxH⟩
    obtain ⟨ε, hε, he⟩ := hd.exists_thickenings hH hK
    filter_upwards [hA ε hε] with j hj
    have hn : ¬ (A j ∩ H).Nonempty := by
      rintro ⟨x, hx, hxH⟩
      obtain ⟨y, hy, hxy⟩ := hj.1 x hx
      exact Set.disjoint_left.mp he
        (Metric.self_subset_thickening hε H hxH)
        (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩)
    exact iff_of_false hn hh

theorem upper_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) :=
  isClosed_iInter fun _ => isClosed_closure

/-- All finite ownership predicates can be intersected before applying
`find?`; tie breaking is therefore preserved as well. -/
theorem assignment_eventually {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere}
    (hA : SpatialSetLimit A K) (hK : IsClosed K)
    (hreg : ∀ a : Fin B, (K ∩ b.protection a).Nonempty →
      (K ∩ interior (b.protection a)).Nonempty) :
    ∀ᶠ j in atTop, patchAssignment b (A j) = patchAssignment b K := by
  have ht : ∀ a : Fin B, ∀ᶠ j in atTop,
      ((A j ∩ b.protection a).Nonempty ↔ (K ∩ b.protection a).Nonempty) :=
    fun a => hit_eventually hA hK (hb.1 a).2.1 (hreg a)
  filter_upwards [Filter.eventually_all.mpr ht] with j hj
  unfold patchAssignment
  congr 1
  funext a
  simp only [hj a]

/-- The non-tangency condition supplies precisely the geometric group
stability that spatial convergence alone does not give. -/
theorem ownershipStable_of : OwnershipStable := by
  intro Ω _ p hp hm B b hb
  filter_upwards [ae_all_iff.mpr hm] with ω hlim hreg h
  filter_upwards [hlim h, hreg h] with m hm hrm
  intro ha
  let K : ℕ → Set ST1.Sphere := fun i =>
    spatialUpperLimit (fun j => retainedCell p j ω h m i)
  let g := (List.finRange B).map fun a =>
    (List.range (mosaicRequests h).length).filter (fun i => patchAssignment b (K i) = some a)
  have hi : ∀ i : Fin (mosaicRequests h).length, ∀ᶠ j in atTop,
      (finiteRetention p b j ω h m).assignment i = patchAssignment b (K i) := by
    intro i
    have hL := hm ha i i.isLt
    exact assignment_eventually b hb (spatial_union hL.1 hL.2.1)
      (upper_closed _) (hrm ha i i.isLt)
  refine ⟨g, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hi] with j hj
  unfold retentionGroups
  apply List.map_congr_left
  intro a ha'
  apply List.filter_congr
  intro i hi'
  have hit : i < (mosaicRequests h).length := List.mem_range.mp hi'
  rw [hj ⟨i, hit⟩]

theorem groupsLocalized_of : GroupsLocalized := localized_of_ownership ownershipStable_of

theorem RegularGap1_plan (hk : KeysStable) (ht : BoundariesStable) : RegularGap1 :=
  regular_of_gap1 (Gap1_of_parts hk ht groupsLocalized_of)

#print axioms hit_eventually
#print axioms ownershipStable_of
#print axioms groupsLocalized_of
#print axioms RegularGap1_plan
end CriticalFK.P864
