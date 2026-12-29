import CriticalFK.P1196Field
import CriticalFK.P1064Glue
import CriticalFK.P1076Disk
import CriticalFK.P203MixedValidity
import CriticalFK.P1082Trees
import CriticalFK.P220Nest

/-! P1196: one disk sample. The bounded side of the wall of a node is its cell,
the other side is the complement of the closed cell, and the two sides carry
the heights of the cell and of its parent, up to one common period multiple. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1196
open S10 P38 P203 P1064 P801

/-- The almost sure facts of one disk sample, all about one field. -/
structure Sample (p : Bool) (U : Window) (c : ℝ) (k : Fld U) (D : JordanHierarchy) : Prop where
  valid : ValidSystem p (signedDiskSystem U c k)
  noPole : ∀ W, Occurs (signedDiskSystem U c k) W → pole ∉ W.loop.trace
  jor : ∀ s, s ≠ [] → ActiveNode U c k s →
    (nestingLoopReader U c k s).trace = frontier (onSphere (nodeState U c k s).1)
  lat : ∀ i s, ActiveNode U c k (i :: s) → ∃ m e : ℤ, (e = 1 ∨ e = -1) ∧
    (nodeState U c k s).2 = integerHeight m ∧
    (nodeState U c k (i :: s)).2 = integerHeight m + (2 * (e : ℝ)) * heightGap
  act : ∀ s, D.tree.active s ↔ ActiveNode U c k s
  dom : ∀ s, ActiveNode U c k s → D.tree.domain s = onSphere (nodeState U c k s).1
  hgt : ∀ s, ActiveNode U c k s → D.height s = (nodeState U c k s).2
  reg : P1013.TreeRegular D
  inner : ∀ s, s ≠ [] → ActiveNode U c k s →
    FullTrace k (onSphere (nodeState U c k s).1) (nodeState U c k s).2
  outer : ∀ i s, ActiveNode U c k (i :: s) →
    FullTrace k (closure (onSphere (nodeState U c k (i :: s)).1))ᶜ (nodeState U c k s).2

/-- An open connected set is the component of the complement of its frontier. -/
theorem comp_frontier {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsOpen D)
    (hc : IsPreconnected D) {x : X} (hx : x ∈ D) : connectedComponentIn (frontier D)ᶜ x = D := by
  have hdis := disjoint_frontier_iff_isOpen.2 hD
  have hsub : D ⊆ (frontier D)ᶜ := fun y hy hf => hdis.le_bot ⟨hf, hy⟩
  refine Subset.antisymm (fun y hy => ?_) (hc.subset_connectedComponentIn hx hsub)
  by_contra hyD
  obtain ⟨z, hz, hzf⟩ := Lib.N21_3.inter_frontier_nonempty_of_isPreconnected
    isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsub hx)) hx hy hyD
  exact connectedComponentIn_subset _ _ hz hzf

theorem pole_notMem_onSphere (V : Window) : pole ∉ onSphere V := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

theorem pole_side {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    pole ∈ W.side s ∨ pole ∈ W.side s.opp :=
  ((P209.sides hW s).union ▸ hp : pole ∈ W.side s ∪ W.side s.opp)

/-- The wall of a node, with its cell. -/
theorem node_side {U : Window} {c : ℝ} {k : Fld U} {i : ℕ} {s : List ℕ}
    (ha : ActiveNode U c k (i :: s)) {W : S10.Wall} (hv : W.Valid) (hp : pole ∉ W.loop.trace)
    (ht : W.loop.trace = frontier (onSphere (nodeState U c k (i :: s)).1)) {t : Side}
    (h : pole ∉ W.side t) : W.side t = onSphere (nodeState U c k (i :: s)).1 := by
  have hcell : points (nodeState U c k (i :: s)).1 = S10.rawCell _ _ i := P202.points_cell ha.2
  have hx : rationalPoint i ∈ points (nodeState U c k (i :: s)).1 := by
    rw [hcell]; exact mem_connectedComponentIn ha.2.1
  have hc : IsPreconnected (onSphere (nodeState U c k (i :: s)).1) := by
    refine IsPreconnected.image ?_ _ P209.hcoe.continuous.continuousOn
    rw [hcell]; exact isPreconnected_connectedComponentIn
  have hxs : pt (rationalPoint i) ∈ onSphere (nodeState U c k (i :: s)).1 := mem_image_of_mem _ hx
  have h1 := comp_frontier (P202.isOpen_onSphere _) hc hxs
  rw [← ht] at h1
  have hxt : pt (rationalPoint i) ∉ W.loop.trace := by
    rw [ht]
    exact fun h => (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere _)).le_bot ⟨h, hxs⟩
  have h2 := P209.sides hv t
  have hxu : pt (rationalPoint i) ∈ W.side t ∪ W.side t.opp := by rw [h2.union]; exact hxt
  rcases hxu with h3 | h3
  · rw [← h2.compA h3, h1]
  · have h4 := h2.symm.compA h3
    rw [h1] at h4
    have h5 := (pole_side hv hp t).resolve_left h
    rw [← h4] at h5
    exact (pole_notMem_onSphere _ h5).elim

namespace Sample
variable {p : Bool} {U : Window} {c : ℝ} {k : Fld U} {D : JordanHierarchy}
  (G : Sample p U c k D)
include G

omit G in
theorem occ {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    Occurs (signedDiskSystem U c k) (nodeWall U c k s) :=
  (occurs_signedDiskSystem U c k _).2 ⟨s, hs, ha, rfl⟩

theorem wall {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) : (nodeWall U c k s).Valid :=
  (G.valid.1 _ (occ hs ha)).1

theorem trace {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    (nodeWall U c k s).loop.trace = frontier (onSphere (nodeState U c k s).1) := by
  rw [nodeWall_loop U c k s hs]; exact G.jor s hs ha

theorem side_eq {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) :
    (nodeWall U c k s).side t = onSphere (nodeState U c k s).1 := by
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  exact node_side ha (G.wall hs ha) (G.noPole _ (occ hs ha)) (G.trace hs ha) ht

theorem opp_eq {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) :
    (nodeWall U c k s).side t.opp = (closure (onSphere (nodeState U c k s).1))ᶜ := by
  have h := P209.sides (G.wall hs ha) t
  rw [← G.side_eq hs ha ht, h.closureA, compl_union, ← h.union]
  ext x
  constructor
  · intro hx
    exact ⟨fun h' => h.disj.le_bot ⟨h', hx⟩, Or.inr hx⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact (h1 h2).elim
    · exact h2

theorem exists_inner {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    ∃ t, pole ∉ (nodeWall U c k s).side t := by
  have h := P209.sides (G.wall hs ha) .left
  rcases pole_side (G.wall hs ha) (G.noPole _ (occ hs ha)) .left with h1 | h1
  · exact ⟨_, fun h' => h.disj.le_bot ⟨h1, h'⟩⟩
  · exact ⟨_, fun h' => h.disj.le_bot ⟨h', h1⟩⟩

theorem heights {i : ℕ} {s : List ℕ} (ha : ActiveNode U c k (i :: s)) :
    ∃ j : ℤ, ∀ t, pole ∉ (nodeWall U c k (i :: s)).side t →
      (nodeState U c k (i :: s)).2 =
        (nodeWall U c k (i :: s)).datum t + (j : ℝ) * commonPeriod ∧
      (nodeState U c k s).2 =
        (nodeWall U c k (i :: s)).datum t.opp + (j : ℝ) * commonPeriod := by
  have hs : i :: s ≠ [] := List.cons_ne_nil _ _
  obtain ⟨m, e, he, h1, h2⟩ := G.lat i s ha
  have hv := G.wall hs ha
  have hl : (nodeWall U c k (i :: s)).level = (m + e) % 4 := by
    change midpointResidue _ _ = _
    rw [h1, h2, midpointResidue_step]
  have hlR : (((nodeWall U c k (i :: s)).level : ℤ) : ℝ) =
      (m : ℝ) + e - 4 * (((m + e) / 4 : ℤ) : ℝ) := by
    rw [hl, Int.emod_def]; push_cast; ring
  have hg := heightGap_pos
  have hleft : (nodeWall U c k (i :: s)).leftPoint ∈ (nodeWall U c k (i :: s)).side .left :=
    mem_connectedComponentIn hv.2
  have hlp : (nodeWall U c k (i :: s)).leftPoint =
      if (nodeState U c k s).2 < (nodeState U c k (i :: s)).2 then pole
        else pt (rationalPoint i) := rfl
  refine ⟨(m + e) / 4, fun t ht => ?_⟩
  rcases he with rfl | rfl
  · rw [ite_eq_left (by rw [h1, h2]; push_cast; linarith)] at hlp
    rw [hlp] at hleft
    cases t with
    | left => exact (ht hleft).elim
    | right =>
      simp only [S10.Wall.datum, sideHeight, integerHeight, Side.sign, Side.opp,
        commonPeriod] at h1 h2 ⊢
      rw [h1, h2, hlR]; push_cast
      constructor <;> ring
  · rw [ite_eq_right (by rw [h1, h2]; push_cast; linarith)] at hlp
    rw [hlp] at hleft
    cases t with
    | right =>
      exfalso
      have h4 : pt (rationalPoint i) ∈ (nodeWall U c k (i :: s)).side .right := by
        rw [G.side_eq hs ha ht]
        refine mem_image_of_mem _ ?_
        rw [show points (nodeState U c k (i :: s)).1 = S10.rawCell _ _ i from
          P202.points_cell ha.2]
        exact mem_connectedComponentIn ha.2.1
      exact (P209.sides hv .left).disj.le_bot ⟨hleft, h4⟩
    | left =>
      simp only [S10.Wall.datum, sideHeight, integerHeight, Side.sign, Side.opp,
        commonPeriod] at h1 h2 ⊢
      rw [h1, h2, hlR]; push_cast
      constructor <;> ring

/-- The level of the wall of a node, in every plane field which agrees with the
sample on a ball containing the wall. -/
theorem full {n : ℕ} (hn : fieldBall n ≤ U) {M : PlaneField}
    (hM : restrictField (fieldBall n) M = restrictField (fieldBall n) k)
    {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s)
    (hb : (nodeWall U c k s).loop.trace ⊆ S43.disk ((n : ℝ) + 1)) :
    (∃ d, FullLevel M (nodeWall U c k s) d) ∧ ∀ t, pole ∉ (nodeWall U c k s).side t →
      realSideMean M (nodeWall U c k s) t = (nodeState U c k s).2 := by
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨j, hj⟩ := G.heights ha
  have hv := G.wall hs ha
  have hU (u : Side) : frontier ((nodeWall U c k (i :: s)).side u) ⊆ onSphere (fieldBall n) := by
    rw [(P209.sides hv u).frontierA]
    change _ ⊆ IGBlueprint.pt '' points (fieldBall n)
    rw [points_fieldBall]
    exact hb
  have hd (u : Side) : sideHeight (integerHeight (nodeWall U c k (i :: s)).level +
      (j : ℝ) * commonPeriod) u = (nodeWall U c k (i :: s)).datum u + (j : ℝ) * commonPeriod :=
    sideHeight_add _ _ u
  obtain ⟨t, ht⟩ := G.exists_inner hs ha
  have hi : FullTrace M ((nodeWall U c k (i :: s)).side t) (sideHeight
      (integerHeight (nodeWall U c k (i :: s)).level + (j : ℝ) * commonPeriod) t) := by
    apply fullTrace_plane hn (hU t) hM
    rw [hd, ← (hj t ht).1, G.side_eq hs ha ht]
    exact G.inner _ hs ha
  have ho : FullTrace M ((nodeWall U c k (i :: s)).side t.opp) (sideHeight
      (integerHeight (nodeWall U c k (i :: s)).level + (j : ℝ) * commonPeriod) t.opp) := by
    apply fullTrace_plane hn (hU t.opp) hM
    rw [hd, ← (hj t ht).2, G.opp_eq hs ha ht]
    exact G.outer _ _ ha
  have hf : FullLevel M (nodeWall U c k (i :: s))
      (integerHeight (nodeWall U c k (i :: s)).level + (j : ℝ) * commonPeriod) := by
    refine ⟨⟨j, rfl⟩, fun u => ?_⟩
    cases t <;> cases u
    exacts [hi, ho, ho, hi]
  refine ⟨⟨_, hf⟩, fun u hu => ?_⟩
  unfold realSideMean
  rw [P205.level_unique (isActualLevel_actual hv ⟨_, hf⟩) (isActualLevel_of_full hv hf), hd,
    (hj u hu).1]

/-- The forest at one node: the subtree of the nesting tree. -/
theorem forest {n : ℕ} (hn : fieldBall n ≤ U) {M : PlaneField}
    (hM : restrictField (fieldBall n) M = restrictField (fieldBall n) k)
    {a : List ℕ} (hne : a ≠ []) (ha : ActiveNode U c k a)
    (hb : (nodeWall U c k a).loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {t : Side} (ht : pole ∉ (nodeWall U c k a).side t) :
    SideForest M (signedDiskSystem U c k) (nodeWall U c k a) t := by
  have hda := (G.act a).2 ha
  have hside : (nodeWall U c k a).side t = D.tree.domain a := by
    rw [G.side_eq hne ha ht, G.dom a ha]
  have hball := side_subset_disk (G.wall hne ha) (by positivity) hb ht
  rw [hside] at hball
  have hr := subtree_regular G.reg a hda
  refine ⟨subtree D a hda, ⟨hside.symm, ?_, ?_, ?_⟩, hr.1, hr.2⟩
  · change D.height a = _
    rw [(G.full hn hM hne ha hb).2 t ht, G.hgt a ha]
  · intro b hb0 hact
    change D.tree.active (b ++ a) at hact
    have hba := (G.act _).1 hact
    have hs : b ++ a ≠ [] := List.append_ne_nil_of_left_ne_nil hb0 a
    obtain ⟨u, hu⟩ := G.exists_inner hs hba
    have htr : (nodeWall U c k (b ++ a)).loop.trace ⊆ S43.disk ((n : ℝ) + 1) := by
      rw [G.trace hs hba, ← G.dom _ hba]
      exact frontier_subset_closure.trans ((D.tree.closure_proper_suffix hb0 a hact).trans hball)
    refine ⟨nodeWall U c k (b ++ a), u, occ hs hba, ?_, ?_⟩
    · rw [G.side_eq hs hba hu]; exact (G.dom _ hba).symm
    · rw [(G.full hn hM hs hba htr).2 u hu]; exact (G.hgt _ hba).symm
  · intro V hV hsub
    obtain ⟨r, hr0, hra, rfl⟩ := (occurs_signedDiskSystem U c k V).1 hV
    have hdr := (G.act r).2 hra
    rw [hside, G.trace hr0 hra, ← G.dom r hra] at hsub
    obtain ⟨x, hx⟩ : (frontier (D.tree.domain r)).Nonempty := by
      rw [G.dom r hra, ← G.trace hr0 hra]
      exact (P202.trace_connected (G.wall hr0 hra)).nonempty
    have hno : x ∉ D.tree.domain r := fun h' =>
      (disjoint_frontier_iff_isOpen.2 (D.tree.isOpen r)).le_bot ⟨hx, h'⟩
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _
      (D.tree.isOpen a) (hsub hx)
    rcases P1082.overlap_suffix D.tree hda hdr hz1 hz2 with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨u, hu⟩ := G.exists_inner hr0 hra
      refine ⟨q, u, ?_, hdr, ?_⟩
      · rintro rfl
        exact hno (hsub hx)
      · rw [G.side_eq hr0 hra hu]; exact (G.dom _ hra).symm
    · exact (hno (D.tree.domain_suffix q r hda (hsub hx))).elim

theorem localForest {n : ℕ} (hn : fieldBall n ≤ U) {K : Set ℂ} (hK : IsCompact K)
    (h1 : points (fieldBall n) ⊆ K) (h2 : K ⊆ points U) :
    LocalForest n (reduceField commonPeriod (restrictField (fieldBall n) k))
      (signedDiskSystem U c k) := by
  obtain ⟨M, hM⟩ := exists_plane_extension hK h1 h2 k
  refine ⟨M, by rw [hM], fun W hW hb => ?_⟩
  obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c k W).1 hW
  exact ⟨(G.full hn hM hs ha hb).1, fun t ht => G.forest hn hM hs ha hb ht⟩

end Sample
end CriticalFK.P1196
