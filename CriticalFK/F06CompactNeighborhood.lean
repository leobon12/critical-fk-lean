import CriticalFK.F06Lifts
import Mathlib.Topology.Connected.LocallyConnected

/-! # Compact connected neighborhoods of families of lifts -/

namespace CriticalFK.F06

open Set Metric Topology Filter

/-- A compact family of points joined to one point inside an open set has a compact
connected neighborhood inside that set. The neighborhood contains the whole compact
family in its interior. -/
theorem compact_connected_neighborhood {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {p : X} (hp : p ∈ U) (hj : ∀ x ∈ K, JoinedIn U p x) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ p ∈ C ∧
      K ⊆ interior C ∧ C ⊆ U := by
  classical
  have key : ∀ x ∈ K, ∃ E : Set X, E ∈ 𝓝 x ∧ IsCompact E ∧
      IsPreconnected E ∧ p ∈ E ∧ E ⊆ U := by
    intro x hx
    have hpx := hj x hx
    obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hpx.target_mem)
    let V := connectedComponentIn (ball x r) x
    have hxV : x ∈ V := mem_connectedComponentIn (mem_ball_self hr)
    have hVo : IsOpen V := isOpen_ball.connectedComponentIn
    have hVU : closure V ⊆ U :=
      (closure_minimal ((connectedComponentIn_subset _ _).trans ball_subset_closedBall)
        isClosed_closedBall).trans hb
    refine ⟨range hpx.somePath ∪ closure V,
      mem_of_superset (hVo.mem_nhds hxV) (subset_closure.trans subset_union_right),
      (isCompact_range hpx.somePath.continuous).union isClosed_closure.isCompact, ?_,
      Or.inl ⟨0, hpx.somePath.source⟩,
      union_subset (range_subset_iff.2 hpx.somePath_mem) hVU⟩
    exact (isPreconnected_range hpx.somePath.continuous).union x
      ⟨1, hpx.somePath.target⟩ (subset_closure hxV) isPreconnected_connectedComponentIn.closure
  choose! E hEn hEc hEp hpE hEU using key
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => interior (E x))
    (fun x hx => interior_mem_nhds.2 (hEn x hx))
  let C := {p} ∪ ⋃ x ∈ t, E x
  have hEC : ∀ x ∈ t, E x ⊆ C := fun x hx =>
    (subset_biUnion_of_mem (u := E) hx).trans subset_union_right
  have hpC : p ∈ C := Or.inl rfl
  refine ⟨C, isCompact_singleton.union
    (t.isCompact_biUnion fun x hx => hEc x (htK x hx)), ⟨⟨p, hpC⟩, ?_⟩, hpC, ?_,
    union_subset (singleton_subset_iff.2 hp) (iUnion₂_subset fun x hx => hEU x (htK x hx))⟩
  · refine isPreconnected_of_forall p fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨{p}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact ⟨E x, hEC x hx, hpE x (htK x hx), hyx, hEp x (htK x hx)⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact interior_mono (hEC y hy) hxy

end CriticalFK.F06
