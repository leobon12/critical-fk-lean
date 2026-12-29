import CriticalFK.P1139Layer
import CriticalFK.P1139Transfer
import CriticalFK.P38BoundaryAlignment
import CriticalFK.P38CellReadout
import CriticalFK.P1082Trees
import CriticalFK.P220Nest

/-! P1139: one disk sample. The bounded sides of the walls are the node domains, their carpets are
null, and the heights of parent and child agree across the loop of the child. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P209 P38 P203

/-- The facts about the walls inside a ball which pass to the sphere: one lift for all of them. -/
def LocalFacts (n : ℕ) (J : LocalAuxiliaryField (fieldBall n)) (S : WallSystem) : Prop :=
  ∃ h : Fld (fieldBall n), IsRealLift J h ∧ ∃ κ : Wall → ℤ,
    (∀ W ∈ locW n S, ∀ t, pole ∉ W.side t → volume (pt ⁻¹' (W.side t \ hol S W t)) = 0 ∧
      BoundaryHeight (sideWindow W t) (W.datum t + (κ W : ℝ) * commonPeriod)
        (restrictField (sideWindow W t) h)) ∧
    ∀ P ∈ locW n S, ∀ W ∈ locW n S, ∀ t u, pole ∉ P.side t → pole ∉ W.side u → DirectChild S P t W →
      W.datum u.opp + (κ W : ℝ) * commonPeriod = P.datum t + (κ P : ℝ) * commonPeriod

/-- The almost sure facts of one disk sample. -/
structure Good (p : Bool) (U : Window) (c : ℝ) (k : Fld U) : Prop where
  valid : ValidSystem p (signedDiskSystem U c k)
  noPole : ∀ W, Occurs (signedDiskSystem U c k) W → pole ∉ W.loop.trace
  clos : ChildClosureInside U c k
  sib : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
    Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1)) (frontier (onSphere (nodeState U c k (j :: s)).1))
  jor : ∀ s : ActiveIndex U c k, (nestingLoopReader U c k s).trace = frontier (onSphere (nodeState U c k s).1)
  geo : NestingGeometry U c k
  bh : ∀ s, ActiveNode U c k s → BoundaryHeight (nodeState U c k s).1 (nodeState U c k s).2
    (restrictField (nodeState U c k s).1 k)
  reg : ∀ s, ActiveNode U c k s → RootRegular (nodeState U c k s).1 (nodeState U c k s).2
    (restrictField (nodeState U c k s).1 k)
  lat : ∀ i s, ActiveNode U c k (i :: s) → ∃ m e : ℤ, (e = 1 ∨ e = -1) ∧
    (nodeState U c k s).2 = integerHeight m ∧
    (nodeState U c k (i :: s)).2 = integerHeight m + (2 * (e : ℝ)) * heightGap

/-- An open connected set is the component of the complement of its frontier. -/
theorem comp_frontier {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsOpen D) (hc : IsPreconnected D)
    {x : X} (hx : x ∈ D) : connectedComponentIn (frontier D)ᶜ x = D := by
  have hdis := disjoint_frontier_iff_isOpen.2 hD
  have hsub : D ⊆ (frontier D)ᶜ := fun y hy hf => hdis.le_bot ⟨hf, hy⟩
  refine Subset.antisymm (fun y hy => ?_) (hc.subset_connectedComponentIn hx hsub)
  by_contra hyD
  obtain ⟨z, hz, hzf⟩ := Lib.N21_3.inter_frontier_nonempty_of_isPreconnected
    isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsub hx)) hx hy hyD
  exact connectedComponentIn_subset _ _ hz hzf

namespace Good
variable {p : Bool} {U : Window} {c : ℝ} {k : Fld U} (G : Good p U c k)
include G

def tree : SeparatedDomainTree Sph := nestingDomainTree U c k G.clos G.sib

omit G in
theorem occ {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    Occurs (signedDiskSystem U c k) (nodeWall U c k s) := (occurs_signedDiskSystem U c k _).2 ⟨s, hs, ha, rfl⟩

theorem trace {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    (nodeWall U c k s).loop.trace = frontier (onSphere (nodeState U c k s).1) := by
  rw [nodeWall_loop U c k s hs]; exact G.jor ⟨s, hs, ha⟩

theorem side_eq {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) : (nodeWall U c k s).side t = onSphere (nodeState U c k s).1 := by
  have hW := Good.occ hs ha
  have hv := valid_of G.valid hW
  cases s with
  | nil => exact (hs rfl).elim
  | cons i s =>
    have hcell : points (nodeState U c k (i :: s)).1 = rawCell _ _ i := P202.points_cell ha.2
    have hx : rationalPoint i ∈ points (nodeState U c k (i :: s)).1 := by
      rw [hcell]; exact mem_connectedComponentIn ha.2.1
    have hc : IsPreconnected (onSphere (nodeState U c k (i :: s)).1) := by
      refine IsPreconnected.image ?_ _ hcoe.continuous.continuousOn
      rw [hcell]; exact isPreconnected_connectedComponentIn
    have hxs : pt (rationalPoint i) ∈ onSphere (nodeState U c k (i :: s)).1 := mem_image_of_mem _ hx
    have h1 := comp_frontier (P202.isOpen_onSphere _) hc hxs
    rw [← G.trace hs ha] at h1
    have hxt : pt (rationalPoint i) ∉ (nodeWall U c k (i :: s)).loop.trace := by
      rw [G.trace hs ha]
      exact fun h => (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere _)).le_bot ⟨h, hxs⟩
    have h2 := sides hv t
    have hxu : pt (rationalPoint i) ∈ (nodeWall U c k (i :: s)).side t ∪ (nodeWall U c k (i :: s)).side t.opp := by
      rw [h2.union]; exact hxt
    rcases hxu with h | h
    · rw [← h2.compA h, h1]
    · exfalso
      have h3 := h2.symm.compA h
      rw [h1] at h3
      have h4 := (pole_side hv (G.noPole _ hW) t).resolve_left ht
      rw [← h3] at h4
      obtain ⟨w, -, hw⟩ := h4
      exact OnePoint.coe_ne_infty w hw

theorem window_eq {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) : sideWindow (nodeWall U c k s) t = (nodeState U c k s).1 := by
  refine TopologicalSpace.Opens.ext ?_
  change points _ = points _
  rw [points_sideWindow (valid_of G.valid (Good.occ hs ha)), G.side_eq hs ha ht]
  exact preimage_image_eq _ OnePoint.coe_injective

theorem heights {i : ℕ} {s : List ℕ} (ha : ActiveNode U c k (i :: s)) :
    ∃ j : ℤ, ∀ t, pole ∉ (nodeWall U c k (i :: s)).side t →
      (nodeState U c k (i :: s)).2 = (nodeWall U c k (i :: s)).datum t + (j : ℝ) * commonPeriod ∧
      (nodeState U c k s).2 = (nodeWall U c k (i :: s)).datum t.opp + (j : ℝ) * commonPeriod := by
  have hs : i :: s ≠ [] := List.cons_ne_nil _ _
  obtain ⟨m, e, he, h1, h2⟩ := G.lat i s ha
  have hW := Good.occ hs ha
  have hv := valid_of G.valid hW
  have hl : (nodeWall U c k (i :: s)).level = (m + e) % 4 := by
    change midpointResidue _ _ = _
    rw [h1, h2, midpointResidue_step]
  have hlR : (((nodeWall U c k (i :: s)).level : ℤ) : ℝ) = (m : ℝ) + e - 4 * (((m + e) / 4 : ℤ) : ℝ) := by
    rw [hl, Int.emod_def]; push_cast; ring
  have hg := heightGap_pos
  have hleft : (nodeWall U c k (i :: s)).leftPoint ∈ (nodeWall U c k (i :: s)).side .left :=
    mem_connectedComponentIn hv.2
  have hlp : (nodeWall U c k (i :: s)).leftPoint =
      if (nodeState U c k s).2 < (nodeState U c k (i :: s)).2 then pole else pt (rationalPoint i) := rfl
  refine ⟨(m + e) / 4, fun t ht => ?_⟩
  rcases he with rfl | rfl
  · rw [ite_eq_left (by rw [h1, h2]; push_cast; linarith)] at hlp
    rw [hlp] at hleft
    cases t with
    | left => exact (ht hleft).elim
    | right =>
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign, Side.opp, commonPeriod] at h1 h2 ⊢
      rw [h1, h2, hlR]; push_cast
      constructor <;> ring
  · rw [ite_eq_right (by rw [h1, h2]; push_cast; linarith)] at hlp
    rw [hlp] at hleft
    cases t with
    | right =>
      exfalso
      have h3 := G.side_eq hs ha ht
      have h4 : pt (rationalPoint i) ∈ (nodeWall U c k (i :: s)).side .right := by
        rw [h3]
        refine mem_image_of_mem _ ?_
        rw [show points (nodeState U c k (i :: s)).1 = rawCell _ _ i from P202.points_cell ha.2]
        exact mem_connectedComponentIn ha.2.1
      exact (sides hv .left).disj.le_bot ⟨hleft, h4⟩
    | left =>
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign, Side.opp, commonPeriod] at h1 h2 ⊢
      rw [h1, h2, hlR]; push_cast
      constructor <;> ring

theorem exists_inner {W : Wall} (hW : Occurs (signedDiskSystem U c k) W) : ∃ t, pole ∉ W.side t := by
  have hv := valid_of G.valid hW
  rcases pole_side hv (G.noPole _ hW) .left with h | h
  · exact ⟨.right, fun h' => (sides hv .left).disj.le_bot ⟨h, h'⟩⟩
  · exact ⟨.left, fun h' => (sides hv .left).disj.le_bot ⟨h', h⟩⟩

/-- The carpet of the bounded side of a node lies in its layer. -/
theorem carpet_null {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) :
    volume (pt ⁻¹' ((nodeWall U c k s).side t \ hol (signedDiskSystem U c k) (nodeWall U c k s) t)) = 0 := by
  refine measure_mono_null (fun z hz => ?_) (G.reg s ha).2.2.1
  have hz1 := hz.1
  rw [G.side_eq hs ha ht] at hz1
  obtain ⟨w, hw, hwz⟩ := hz1
  have := pt_inj hwz
  subst this
  refine ⟨?_, hw⟩
  by_contra hzt
  obtain ⟨i, hi⟩ := P202.exists_cell ⟨hw, hzt⟩
  have hai : ActiveNode U c k (i :: s) := ⟨ha, P202.index_of_mem hi⟩
  have hsi : i :: s ≠ [] := List.cons_ne_nil _ _
  obtain ⟨v, hvp⟩ := G.exists_inner (Good.occ hsi hai)
  refine hz.2 ⟨nodeWall U c k (i :: s), v, ⟨Good.occ hsi hai, fun he => ?_, ?_⟩, ?_⟩
  · have := nodeWall_loop_injective G.geo G.jor (a₁ := ⟨i :: s, hsi, hai⟩) (a₂ := ⟨s, hs, ha⟩) he
    exact absurd (congrArg Subtype.val this) (by simp)
  · rw [G.side_eq hsi hai hvp, G.side_eq hs ha ht]
    exact subset_closure.trans (G.clos s i hai)
  · rw [G.side_eq hsi hai hvp]; exact mem_image_of_mem _ hi

/-- Direct children of a node wall on the bounded side are the walls of the children of the node. -/
theorem child_node {s r : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) (hr : r ≠ []) (hb : ActiveNode U c k r)
    {t : Side} (ht : pole ∉ (nodeWall U c k s).side t)
    (h : DirectChild (signedDiskSystem U c k) (nodeWall U c k s) t (nodeWall U c k r)) : ∃ i, r = i :: s := by
  have h1 := h.2.1
  rw [G.side_eq hs ha ht, G.trace hr hb] at h1
  have hne : (frontier (onSphere (nodeState U c k r).1)).Nonempty := by
    rw [← G.trace hr hb]; exact (trace_connected (valid_of G.valid (Good.occ hr hb))).nonempty
  obtain ⟨x, hx⟩ := hne
  have hno : x ∉ onSphere (nodeState U c k r).1 := fun h' =>
    (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere _)).le_bot ⟨hx, h'⟩
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ (P202.isOpen_onSphere _) (h1 hx)
  rcases P1082.overlap_suffix G.tree (a := s) (b := r) ha hb hz1 hz2 with ⟨q, hq⟩ | ⟨q, hq⟩
  · rcases List.eq_nil_or_concat' q with rfl | ⟨l, i, rfl⟩
    · simp only [List.nil_append] at hq; subst hq; exact (hno (h1 hx)).elim
    · rcases eq_or_ne l [] with rfl | hl
      · exact ⟨i, by simpa using hq.symm⟩
      · exfalso
        have hq' : l ++ (i :: s) = r := by simpa using hq
        have hai : ActiveNode U c k (i :: s) := G.tree.active_suffix l (i :: s) (by rw [hq']; exact hb)
        have hsi : i :: s ≠ [] := List.cons_ne_nil _ _
        obtain ⟨v, hvp⟩ := G.exists_inner (Good.occ hsi hai)
        have hcl : closure (onSphere (nodeState U c k r).1) ⊆ onSphere (nodeState U c k (i :: s)).1 := by
          have := G.tree.closure_proper_suffix hl (i :: s) (by rw [hq']; exact hb)
          rw [hq'] at this; exact this
        refine h.2.2 ⟨nodeWall U c k (i :: s), Good.occ hsi hai, fun he => ?_, ?_, v, ?_, ?_⟩
        · have := nodeWall_loop_injective G.geo G.jor (a₁ := ⟨i :: s, hsi, hai⟩) (a₂ := ⟨r, hr, hb⟩) he
          have h5 : i :: s = r := congrArg Subtype.val this
          rw [← h5] at hq'
          exact hl (List.append_left_eq_self.1 hq')
        · rw [G.side_eq hs ha ht, G.trace hsi hai]; exact frontier_subset_closure.trans (G.clos s i hai)
        · rw [G.side_eq hsi hai hvp, G.trace hr hb]; exact frontier_subset_closure.trans hcl
        · rw [G.side_eq hs ha ht, G.side_eq hsi hai hvp]; exact subset_closure.trans (G.clos s i hai)
  · have := G.tree.domain_suffix q r (by rw [hq]; exact ha)
    rw [hq] at this
    exact (hno (this (h1 hx))).elim

end Good

/-- The bounded side of a wall in a ball lies in the ball. -/
theorem inner_le_ball {W : Wall} (hW : W.Valid) {n : ℕ} (hn : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {t : Side}
    (ht : pole ∉ W.side t) : sideWindow W t ≤ fieldBall n := by
  have hp : pole ∉ W.loop.trace := fun h => by
    obtain ⟨w, -, hw⟩ := hn h; exact OnePoint.coe_ne_infty w hw
  have hb : pt ⁻¹' W.loop.trace ⊆ Metric.ball 0 ((n : ℝ) + 1) := fun z hz => by
    obtain ⟨w, hw, he⟩ := hn hz; exact pt_inj he ▸ hw
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball ((isClosed_trace W.loop).preimage hcoe.continuous) hb
  obtain ⟨z, hz⟩ := pre_nonempty (trace_connected hW).nonempty hp
  have hr0 : 0 ≤ r := dist_nonneg.trans (Metric.mem_ball.1 (hsub hz)).le
  have h1 := P220.disk_fill hW ht hr0 (hsub.trans Metric.ball_subset_closedBall) hp
  change points _ ⊆ points _
  rw [points_sideWindow hW, points_fieldBall]
  exact fun w hw => Metric.closedBall_subset_ball hr (h1 (Or.inl hw))

theorem localFacts_of_good {p : Bool} {U : Window} {c : ℝ} {k : Fld U} (G : Good p U c k) {n : ℕ}
    (hn : fieldBall n ≤ U) :
    LocalFacts n (reduceField commonPeriod (restrictField (fieldBall n) k)) (signedDiskSystem U c k) := by
  have hex : ∀ W, ∃ q : (ℕ × List ℕ) × ℤ, Occurs (signedDiskSystem U c k) W →
      ActiveNode U c k (q.1.1 :: q.1.2) ∧ nodeWall U c k (q.1.1 :: q.1.2) = W ∧ ∀ t, pole ∉ W.side t →
        (nodeState U c k (q.1.1 :: q.1.2)).2 = W.datum t + (q.2 : ℝ) * commonPeriod ∧
        (nodeState U c k q.1.2).2 = W.datum t.opp + (q.2 : ℝ) * commonPeriod := by
    intro W
    by_cases hW : Occurs (signedDiskSystem U c k) W
    · obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c k W).1 hW
      obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hs
      obtain ⟨j, hj⟩ := G.heights ha
      exact ⟨((i, s), j), fun _ => ⟨ha, rfl, hj⟩⟩
    · exact ⟨((0, []), 0), fun h => (hW h).elim⟩
  choose q hq using hex
  refine ⟨restrictField (fieldBall n) k, rfl, fun W => (q W).2, ?_, ?_⟩
  · rintro W ⟨hW, hWn⟩ t ht
    obtain ⟨ha, he, hh⟩ := hq W hW
    have hle := inner_le_ball (valid_of G.valid hW) hWn ht
    have hs : (q W).1.1 :: (q W).1.2 ≠ [] := List.cons_ne_nil _ _
    refine ⟨?_, ?_⟩
    · have := G.carpet_null hs ha (t := t) (by rw [he]; exact ht)
      rwa [he] at this
    · rw [P202.restrict_restrict hn hle, ← (hh t ht).1]
      have h1 := G.window_eq hs ha (t := t) (by rw [he]; exact ht)
      rw [he] at h1
      rw [h1]; exact G.bh _ ha
  · rintro P ⟨hP, -⟩ W ⟨hW, -⟩ t u ht hu hPW
    obtain ⟨ha, he, hh⟩ := hq P hP
    obtain ⟨hb, he', hh'⟩ := hq W hW
    obtain ⟨i, hi⟩ := G.child_node (List.cons_ne_nil _ _) ha (List.cons_ne_nil _ _) hb (t := t)
      (by rw [he]; exact ht) (by rw [he, he']; exact hPW)
    rw [← (hh' u hu).2, ← (hh t ht).1, (List.cons.inj hi).2]

end CriticalFK.P1139
