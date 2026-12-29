import CriticalFK.P1199Defs

/-! P1199: in one disk sample the carpet of a wall on its bounded side is the trace of the canonical layer
of the node, and the direct children are the walls of the child nodes, with their names. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1199
open S10 P202 P209 P38 P203 P1139

/-- The layer of a node at depth `m` lies in the carpet of depth `m + 1`. -/
theorem node_sub_full (s : List ℕ) : ∀ (U : Window) (c : ℝ) (k : Fld U), ActiveNode U c k s →
    (nodeLayer U c k s).trace ⊆ fullCarpet (s.length + 1) U c k := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U c k _
    have h : nodeLayer U c k [] = twoValued U c (2 * heightGap) (2 * heightGap) k :=
      congrArg _ (P202.restrict_self k)
    rw [h]
    exact fun z hz => subset_closure (Or.inl hz)
  | append_singleton s i ih =>
    intro U c k ha
    obtain ⟨h1, h2⟩ := (activeNode_append U c k s [i]).1 ha
    have h3 := ih _ _ _ h2
    have h : nodeLayer U c k [] = twoValued U c (2 * heightGap) (2 * heightGap) k :=
      congrArg _ (P202.restrict_self k)
    have h4 : CellIndex U (twoValued U c (2 * heightGap) (2 * heightGap) k) i := h ▸ h1.2
    have h5 : nodeState U c k [i] = (cell U (twoValued U c (2 * heightGap) (2 * heightGap) k) i,
        (twoValued U c (2 * heightGap) (2 * heightGap) k).label i) := by
      rw [← h]; rfl
    rw [nodeLayer_append, List.length_append]
    rw [h5] at h3 ⊢
    exact fun z hz => subset_closure (Or.inr (mem_iUnion₂.2 ⟨i, h4, h3 hz⟩))

/-- A small set with closure inside the window is small in the plane. -/
theorem small_top {U : Window} {A K₀ : Set ℂ} (hK₀ : IsCompact K₀) (h1 : A ⊆ K₀) (h2 : K₀ ⊆ points U)
    (hs : SmallCarpet U A) : SmallCarpet ⊤ A := by
  intro K hK _
  obtain ⟨C, d, hC, hd, N, hN⟩ := hs (K ∩ K₀) (hK.inter hK₀) (inter_subset_right.trans h2)
  refine ⟨C, d, hC, hd, N, fun n hn => (measure_mono ?_).trans (hN n hn)⟩
  rintro z ⟨w, hw, hz⟩
  exact ⟨w, ⟨hw.1, hw.2, h1 hw.1⟩, hz⟩

section disk
variable {p : Bool} {U : Window} {c : ℝ} {k : Fld U} (G : Good p U c k)
include G

/-- The wall of a child node is a direct child. -/
theorem node_child {s : List ℕ} (hs : s ≠ []) {t : Side} (ht : pole ∉ (nodeWall U c k s).side t) {i : ℕ}
    (ha : ActiveNode U c k (i :: s)) :
    DirectChild (signedDiskSystem U c k) (nodeWall U c k s) t (nodeWall U c k (i :: s)) := by
  have hsi : i :: s ≠ [] := List.cons_ne_nil _ _
  obtain ⟨v, hvp⟩ := G.exists_inner (Good.occ hsi ha)
  have hin : Inn (signedDiskSystem U c k) (nodeWall U c k s) t (nodeWall U c k (i :: s)) v := by
    refine ⟨Good.occ hsi ha, fun he => ?_, ?_⟩
    · have := nodeWall_loop_injective G.geo G.jor (a₁ := ⟨i :: s, hsi, ha⟩) (a₂ := ⟨s, hs, ha.1⟩) he
      exact absurd (congrArg Subtype.val this) (by simp)
    · rw [G.side_eq hsi ha hvp, G.side_eq hs ha.1 ht]
      exact subset_closure.trans (G.clos s i ha)
  obtain ⟨X, u, hX, hXc, hsub⟩ := P209.exists_child G.valid (Good.occ hs ha.1) hin
  obtain ⟨r, hr, hb, rfl⟩ := (occurs_signedDiskSystem U c k X).1 hX.1
  obtain ⟨j, rfl⟩ := G.child_node hs ha.1 hr hb ht hXc
  have hup : pole ∉ (nodeWall U c k (j :: s)).side u := fun h => ht (hX.2.2 h)
  rw [G.side_eq hsi ha hvp, G.side_eq hr hb hup] at hsub
  have hz : rationalPoint i ∈ points (cell (nodeState U c k s).1 (nodeLayer U c k s) i) := by
    rw [P202.points_cell ha.2]; exact mem_connectedComponentIn ha.2.1
  obtain ⟨w, hw, hwz⟩ := hsub (mem_image_of_mem pt hz)
  have := pt_inj hwz
  subst this
  have h1 := (P201.mem_cel.1 (P201.mem_cell.1 hz)).2.1
  have h2 := (P201.mem_cel.1 (P201.mem_cell.1 (show rationalPoint i ∈ points (cell _ _ j) from hw))).2.1
  rw [show i = j from h1.symm.trans h2]
  exact hXc

theorem node_trace {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) {t : Side}
    (ht : pole ∉ (nodeWall U c k s).side t) :
    (nodeLayer U c k s).trace = pt ⁻¹' sideCarpet (signedDiskSystem U c k) (nodeWall U c k s) t := by
  have hW := Good.occ hs ha
  have hreg : P201.Reg (nodeState U c k s).1 (nodeLayer U c k s) := G.reg s ha
  have hside := G.side_eq hs ha ht
  have hpre : pt ⁻¹' (nodeWall U c k s).side t = points (nodeState U c k s).1 := by
    rw [hside]; exact preimage_image_eq _ OnePoint.coe_injective
  rw [sideCarpet_eq G.valid hW, preimage_sdiff, closure_pre, hpre]
  ext z
  constructor
  · refine fun hz => ⟨hreg.2.1 hz, ?_⟩
    rintro ⟨V, u, hV, hzV⟩
    obtain ⟨X, v, hX, hXc, hsub⟩ := P209.exists_child G.valid hW hV
    obtain ⟨r, hr, hb, rfl⟩ := (occurs_signedDiskSystem U c k X).1 hX.1
    obtain ⟨j, rfl⟩ := G.child_node hs ha hr hb ht hXc
    have hvp : pole ∉ (nodeWall U c k (j :: s)).side v := fun h => ht (hX.2.2 h)
    have h1 := hsub hzV
    rw [G.side_eq hr hb hvp] at h1
    obtain ⟨w, hw, hwz⟩ := h1
    have := pt_inj hwz
    subst this
    exact (P201.mem_off.1 (P201.mem_cel.1 (P201.mem_cell.1
      (show w ∈ points (cell _ (nodeLayer U c k s) j) from hw))).1).2 hz
  · rintro ⟨h1, h2⟩
    by_contra hzt
    by_cases hzV : z ∈ points (nodeState U c k s).1
    · obtain ⟨i, hi⟩ := P202.exists_cell ⟨hzV, hzt⟩
      have hai : ActiveNode U c k (i :: s) := ⟨ha, P202.index_of_mem hi⟩
      have hsi : i :: s ≠ [] := List.cons_ne_nil _ _
      obtain ⟨v, hvp⟩ := G.exists_inner (Good.occ hsi hai)
      have hc := node_child G hs ht hai
      have hvs : (nodeWall U c k (i :: s)).side v ⊆ (nodeWall U c k s).side t := by
        rw [G.side_eq hsi hai hvp, hside]; exact subset_closure.trans (G.clos s i hai)
      refine h2 ⟨_, v, inn_of_child G.valid hW hc hvs, ?_⟩
      rw [G.side_eq hsi hai hvp]; exact mem_image_of_mem _ hi
    · exact hzt (hreg.1 ⟨h1, fun h => hzV (interior_subset h)⟩)

theorem facts_of_good (hcomp : ∀ j : ℤ, ∀ s, ActiveNode U c k s → HeightCompatible ((j : ℝ) * commonPeriod)
      (nodeState U c k s).1 (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k))
    (hsm : ∀ m, SmallCarpet U (fullCarpet m U c k)) {n : ℕ} (hn : fieldBall n ≤ U) :
    Facts n (reduceField commonPeriod (restrictField (fieldBall n) k)) (signedDiskSystem U c k) := by
  have hex : ∀ W, ∃ j : ℤ, ∀ i s, ActiveNode U c k (i :: s) → nodeWall U c k (i :: s) = W →
      ∀ t, pole ∉ W.side t → (nodeState U c k (i :: s)).2 = W.datum t + (j : ℝ) * commonPeriod ∧
        (nodeState U c k s).2 = W.datum t.opp + (j : ℝ) * commonPeriod := by
    intro W
    by_cases hW : ∃ i s, ActiveNode U c k (i :: s) ∧ nodeWall U c k (i :: s) = W
    · obtain ⟨i, s, ha, rfl⟩ := hW
      obtain ⟨j, hj⟩ := G.heights ha
      refine ⟨j, fun i' s' ha' he t ht => ?_⟩
      have := nodeWall_loop_injective G.geo G.jor (a₁ := ⟨i' :: s', List.cons_ne_nil _ _, ha'⟩)
        (a₂ := ⟨i :: s, List.cons_ne_nil _ _, ha⟩) (congrArg Wall.loop he)
      obtain ⟨rfl, rfl⟩ := List.cons.inj (congrArg Subtype.val this)
      exact hj t ht
    · exact ⟨0, fun i s ha he => (hW ⟨i, s, ha, he⟩).elim⟩
  choose κ hκ using hex
  refine ⟨restrictField (fieldBall n) k, rfl, κ, ?_⟩
  rintro W ⟨hW, hWn⟩ t ht
  obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c k W).1 hW
  have hle := inner_le_ball (valid_of G.valid hW) hWn ht
  have hcl : closure (points (nodeState U c k s).1) ⊆ Metric.closedBall 0 ((n : ℝ) + 1) ∧
      closure (points (nodeState U c k s).1) ⊆ points U := by
    have h1 := inner_sub_disk (valid_of G.valid hW) hWn ht
    have h2 : closure ((nodeWall U c k s).side t) ⊆ S43.disk ((n : ℝ) + 1) := by
      rw [(sides (valid_of G.valid hW) t).closureA]; exact union_subset h1 hWn
    have h3 : closure (points (nodeState U c k s).1) ⊆ Metric.ball 0 ((n : ℝ) + 1) := by
      have h4 := preimage_mono (f := pt) h2
      rw [closure_pre, G.side_eq hs ha ht] at h4
      rw [show pt ⁻¹' onSphere (nodeState U c k s).1 = points (nodeState U c k s).1 from
        preimage_image_eq _ OnePoint.coe_injective] at h4
      intro z hz
      obtain ⟨w, hw, he⟩ := h4 hz
      exact pt_inj he ▸ hw
    refine ⟨h3.trans Metric.ball_subset_closedBall, h3.trans ?_⟩
    rw [← points_fieldBall]; exact hn
  rw [P202.restrict_restrict hn hle]
  obtain ⟨i₀, s₀, rfl⟩ := List.exists_cons_of_ne_nil hs
  rw [← (hκ _ i₀ s₀ ha rfl t ht).1, G.window_eq hs ha ht]
  refine ⟨G.bh _ ha, fun j => hcomp j _ ha, ?_, node_trace G hs ha ht, fun i hi => ?_⟩
  · have hreg : P201.Reg _ (nodeLayer U c k (i₀ :: s₀)) := G.reg _ ha
    refine small_top (K₀ := closure (points (nodeState U c k (i₀ :: s₀)).1))
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl.1) hreg.2.1 hcl.2 ?_
    exact P1091.small_mono (node_sub_full _ U c k ha) (hsm _)
  · have hai : ActiveNode U c k (i :: i₀ :: s₀) := ⟨ha, hi⟩
    have hsi : i :: i₀ :: s₀ ≠ [] := List.cons_ne_nil _ _
    obtain ⟨v, hvp⟩ := G.exists_inner (Good.occ hsi hai)
    have hh := hκ _ i _ hai rfl v hvp
    exact ⟨(_, v), node_child G hs ht hai, G.side_eq hsi hai hvp, rfl, hh.1.symm, hh.2.symm⟩

end disk
end CriticalFK.P1199
