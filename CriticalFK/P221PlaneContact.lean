import CriticalFK.P221PlaneComp
import CriticalFK.P221RawContact

/-! Contacts with full cells, without requiring a bounded planar side. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

def PlaneKids (N : HalfNode) : Prop :=
  ∀ j, CellIndex N.domain (HL N) j → PlaneTwo (ch N j) ∧
    ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i →
      (ch (ch N j) i).mean = N.mean → PlaneTwo (ch (ch N j) i)

theorem plane_fullCell_touch_half {N : HalfNode}
    (hc : Comp2 N) (hkids : PlaneKids N)
    {i : ℕ} (hi : CellIndex N.domain (FF N) i) {z : ℂ}
    (hz : z ∈ frontier (points (cell N.domain (FF N) i)))
    (hzL : z ∈ (HL N).trace)
    (hr : ∀ j k, CellIndex N.domain (HL N) j →
      CellIndex (ch N j).domain (HL (ch N j)) k →
      (ch (ch N j) k).mean = N.mean → Rim (ch (ch N j) k)) :
    ∃ j k, CellIndex N.domain (HL N) j ∧
      CellIndex (ch N j).domain (HL (ch N j)) k ∧
      cell N.domain (FF N) i = (ch (ch N j) k).domain := by
  obtain ⟨j, k, hj, hk, hsub⟩ := plane_locate hc hi
  by_cases hm : (ch (ch N j) k).mean = N.mean
  · obtain ⟨l, hl, he⟩ := plane_in_ret hc hkids hj hk hm hi hsub
    have hz' : z ∈ closure (points (cell (ch (ch N j) k).domain
        (FF (ch (ch N j) k)) l)) := he ▸ frontier_subset_closure hz
    exact False.elim ((P214.cell_subset N.domain (HL N) j
      (P202.cell_le' _ _ _ (hr j k hj hk hm l hl hz'))).2 hzL)
  · exact ⟨j, k, hj, hk, plane_in_term hc hkids hj hk hm hi hsub⟩

def RawPlaneGeometry (R : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
    PlaneTwo (sweepNode R.domain R.mean R.field a) ∧
    Comp2 (sweepNode R.domain R.mean R.field a) ∧
    Rim (sweepNode R.domain R.mean R.field a)

theorem RawPlaneGeometry.kids {R : HalfNode} (hR : RawPlaneGeometry R)
    (a : List ℕ) : PlaneKids (sweepNode R.domain R.mean R.field a) := by
  intro j hj
  have hne : (points (sweepNode R.domain R.mean R.field (a ++ [j])).domain).Nonempty := by
    rw [P214.sweepNode_append_singleton]
    exact ⟨_, cell_nonempty hj⟩
  have h1 := (hR (a ++ [j]) hne).1
  rw [P214.sweepNode_append_singleton] at h1
  refine ⟨⟨h1.A, h1.F⟩, fun i hi _ => ?_⟩
  have hne' : (points (sweepNode R.domain R.mean R.field (a ++ [j] ++ [i])).domain).Nonempty := by
    rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton]
    exact ⟨_, cell_nonempty hi⟩
  have h2 := (hR (a ++ [j] ++ [i]) hne').1
  rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at h2
  exact ⟨h2.A, h2.F⟩

theorem raw_fullCell_drawn_next_all_sides (R : HalfNode) (hR : RawPlaneGeometry R)
    {a : List ℕ} (hne : (points (sweepNode R.domain R.mean R.field a).domain).Nonempty)
    {V : S10.Wall} (hV : V.Valid) (hp : pole ∉ V.loop.trace) {t : Side} {m : ℕ}
    (hm : CellIndex (sweepNode R.domain R.mean R.field a).domain
      (FF (sweepNode R.domain R.mean R.field a)) m)
    (he : cell (sweepNode R.domain R.mean R.field a).domain
      (FF (sweepNode R.domain R.mean R.field a)) m = sideWindow V t) {z : ℂ}
    (hzV : pt z ∈ V.loop.trace)
    (hzH : z ∈ (HL (sweepNode R.domain R.mean R.field a)).trace) :
    V.loop.trace ⊆ pt '' rawDrawing R.domain R.mean R.field (a.length + 2) := by
  let N := sweepNode R.domain R.mean R.field a
  have ht : V.loop.trace = pt '' frontier (points (cell N.domain (FF N) m)) := by
    rw [he]
    exact side_trace_eq_planar_frontier hV hp t
  have hzE : z ∈ frontier (points (cell N.domain (FF N) m)) := by
    rw [ht] at hzV
    exact pt_mem.mp hzV
  obtain ⟨j, k, hj, hk, heq⟩ := plane_fullCell_touch_half (hR a hne).2.1
    (hR.kids a) hm hzE hzH (fun j k _ hk _ => by
      have hne' : (points (sweepNode R.domain R.mean R.field (a ++ [j] ++ [k])).domain).Nonempty := by
        rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton]
        exact ⟨_, cell_nonempty hk⟩
      have hnk := (hR (a ++ [j] ++ [k]) hne').2.2
      rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hnk
      exact hnk)
  have hnej : (points (sweepNode R.domain R.mean R.field (a ++ [j])).domain).Nonempty := by
    rw [P214.sweepNode_append_singleton]
    exact ⟨_, cell_nonempty hj⟩
  have hnj := (hR (a ++ [j]) hnej).1
  have hd := halfLayer_subset_rawDrawing R.domain R.mean R.field (a ++ [j]) hnej
  simp only [List.length_append, List.length_singleton] at hd
  rw [P214.sweepNode_append_singleton] at hnj hd
  rw [ht, heq]
  exact image_mono ((frontier_cell hnj.A.frontier k).trans hd)

theorem raw_contact_drawn_all_sides {J : AuxiliaryField} (hvalid : ∀ p, ValidSystem p (walls p J))
    (hp : ∀ p V, Occurs (walls p J) V → pole ∉ V.loop.trace)
    (R : HalfNode) (hR : RawPlaneGeometry R)
    (hFC : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty → ∀ p,
      PlanarFullCells (walls p J) (sweepNode R.domain R.mean R.field a) ∨
        P215.KindCover (walls p J) (sweepNode R.domain R.mean R.field a))
    {a : List ℕ} {p : Bool} {V : S10.Wall} (hV : Occurs (walls p J) V) {z : ℂ}
    (hz : z ∈ points (sweepNode R.domain R.mean R.field a).domain)
    (hzH : z ∈ (HL (sweepNode R.domain R.mean R.field a)).trace)
    (hzV : pt z ∈ V.loop.trace) :
    V.loop.trace ⊆ pt '' rawDrawing R.domain R.mean R.field (a.length + 2) := by
  rcases hFC a ⟨z, hz⟩ p with hf | hc
  · obtain ⟨t, m, hm, he⟩ := hf V hV z hz (plane_half_sub_full (hR a ⟨z, hz⟩).2.1 hzH) hzV
    exact raw_fullCell_drawn_next_all_sides R hR ⟨z, hz⟩
      (P202.valid_of (hvalid p) hV) (hp p V hV) hm he hzV hzH
  · obtain ⟨X, hX, hsub, hzX⟩ := hc z hz hzH
    have he : V.loop = X.loop := by
      by_contra hne
      exact disjoint_left.mp (P202.disj_of (hvalid p) hV hX hne) hzV hzX
    rw [he]
    exact hsub.trans (image_mono ((halfLayer_subset_rawDrawing R.domain R.mean R.field a
      ⟨z, hz⟩).trans (rawDrawing_mono _ _ _ (by omega))))

end CriticalFK.P221
