import CriticalFK.P1139Heights
import CriticalFK.P1199Disk
import CriticalFK.P1182Plan

/-! P1310: the comparison of two wall systems inside a ball, read from ONE local field. It does not
depend on the lift nor on the enumerations; it holds for two disk samples with aligned fields. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1310
open S10 P38 P203 P801 P1139

/-- STAR and arc exclusion for the bounded sides of the walls inside a ball. The heights are the
boundary heights of the given field of the ball. -/
def LC (n : ℕ) (h : Fld (fieldBall n)) (S T : WallSystem) : Prop :=
  ∀ (W V : S10.Wall) (s t : Side) (x y : ℝ), W ∈ locW n S → V ∈ locW n T →
    pole ∉ W.side s → pole ∉ V.side t →
    BoundaryHeight (sideWindow W s) x (restrictField (sideWindow W s) h) →
    BoundaryHeight (sideWindow V t) y (restrictField (sideWindow V t) h) →
    2 * heightGap ≤ |x - y| →
    (W.side s ⊆ V.side t →
      ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t) ∧
    ¬ ProperBoundaryComponent (W.side s) (V.side t)

theorem unshift (U : Window) (d : ℝ) (k : Fld U) :
    fieldHeightEquiv U (-d) (fieldHeightEquiv U d k) = k := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [fieldHeightEquiv_apply, fieldHeightEquiv_apply]
  ring

theorem side_le {W : S10.Wall} (hW : W.Valid) {n : ℕ} (hn : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {t : Side} (ht : pole ∉ W.side t) : sideWindow W t ≤ fieldBall n := inner_le_ball hW hn ht

theorem LC.shift {n : ℕ} {h : Fld (fieldBall n)} {S T : WallSystem}
    (hS : ∀ W, Occurs S W → W.Valid) (hT : ∀ W, Occurs T W → W.Valid) (H : LC n h S T) (d : ℝ) :
    LC n (fieldHeightEquiv (fieldBall n) d h) S T := by
  intro W V s t x y hW hV hs ht hx hy hg
  have key : ∀ {X : S10.Wall} {u : Side} {z : ℝ}, sideWindow X u ≤ fieldBall n →
      BoundaryHeight (sideWindow X u) z
        (restrictField (sideWindow X u) (fieldHeightEquiv (fieldBall n) d h)) →
      BoundaryHeight (sideWindow X u) (z + -d) (restrictField (sideWindow X u) h) := by
    intro X u z hle hz
    have h1 := hz.shift (d := -d)
    rwa [restrict_fieldHeightEquiv hle, unshift] at h1
  refine H W V s t (x + -d) (y + -d) hW hV hs ht (key (side_le (hS W hW.1) hW.2 hs) hx)
    (key (side_le (hT V hV.1) hV.2 ht) hy) ?_
  rwa [add_sub_add_right_eq_sub]

theorem sameWall_window {W V : S10.Wall} (h : SameWall W V) (s : Side) :
    sideWindow W s = sideWindow V s := by
  unfold sideWindow
  rw [P208.sameWall_side h s]

theorem child_same {n : ℕ} {T T' : WallSystem} (h : SameContainedWalls (S43.disk ((n : ℝ) + 1)) T T')
    {V V' X : S10.Wall} {t : Side} (hv : SameWall V V') (hs : V.side t ⊆ S43.disk ((n : ℝ) + 1))
    (hX : DirectChild T V t X) : ∃ X', DirectChild T' V' t X' ∧ SameWall X X' := by
  obtain ⟨X', hX', he⟩ := h.1 X hX.1 (hX.2.1.trans hs)
  have hside := P208.sameWall_side hv t
  refine ⟨X', ⟨hX', ?_, ?_⟩, he⟩
  · rw [← he.1, ← hside]; exact hX.2.1
  · rintro ⟨Z', hZ', h1, h2, u, h3, h4⟩
    rw [← hside] at h2 h4
    obtain ⟨Z, hZ, hz⟩ := h.2 Z' hZ' (h2.trans hs)
    refine hX.2.2 ⟨Z, hZ, ?_, ?_, u, ?_, ?_⟩
    · rw [hz.1, he.1]; exact h1
    · rw [hz.1]; exact h2
    · rw [he.1, P208.sameWall_side hz u]; exact h3
    · rw [P208.sameWall_side hz u]; exact h4

/-- Only the physical walls inside the ball matter. -/
theorem LC.congr {n : ℕ} {h : Fld (fieldBall n)} {S S' T T' : WallSystem}
    (hT : (∀ W, Occurs T W → W.Valid) ∨ ∀ W, Occurs T' W → W.Valid) (H : LC n h S T)
    (h1 : SameContainedWalls (S43.disk ((n : ℝ) + 1)) S S')
    (h2 : SameContainedWalls (S43.disk ((n : ℝ) + 1)) T T') : LC n h S' T' := by
  intro W' V' s t x y hW' hV' hs ht hx hy hg
  obtain ⟨W, hW, hw⟩ := h1.2 W' hW'.1 hW'.2
  obtain ⟨V, hV, hv⟩ := h2.2 V' hV'.1 hV'.2
  have hWs := P208.sameWall_side hw s
  have hVs := P208.sameWall_side hv t
  rw [← hWs] at hs
  rw [← hVs] at ht
  rw [← sameWall_window hw s] at hx
  rw [← sameWall_window hv t] at hy
  have hVn : V ∈ locW n T := ⟨hV, by rw [hv.1]; exact hV'.2⟩
  have hVv : V.Valid := hT.elim (fun h => h V hV)
    fun h => P208.sameWall_valid (P208.sameWall_symm hv) (h V' hV'.1)
  obtain ⟨h3, h4⟩ := H W V s t x y ⟨hW, by rw [hw.1]; exact hW'.2⟩ hVn hs ht hx hy hg
  rw [← hWs, ← hVs]
  refine ⟨fun hsub => ?_, h4⟩
  obtain ⟨X, u, hX, h5, h6⟩ := h3 hsub
  obtain ⟨X', hX', he⟩ := child_same h2 hv (inner_sub_disk hVv hVn.2 ht) hX
  refine ⟨X', u, hX', ?_, ?_⟩
  · rw [← P208.sameWall_side he u]; exact h5
  · rw [← P208.sameWall_side he u]; exact h6

/-- **Two disk samples** with aligned fields. -/
theorem lc_disk {p q : Bool} {U V : Window} {n : ℕ} {c d : ℝ} {h : Fld U} {k : Fld V}
    (G : P1139.Good p U c h) (G' : P1139.Good q V d k) (a : AlignedRealLift U V (fieldBall n) h k)
    (hs : TreeStar (diskHierarchy V d k) (diskHierarchy U c h) (fieldBall n)
      (-((a.shift : ℝ) * commonPeriod)))
    (hx : ∀ s t, (diskHierarchy U c h).active s → (diskHierarchy V d k).active t →
      nodeWindow (diskHierarchy U c h) s ≤ fieldBall n →
      nodeWindow (diskHierarchy V d k) t ≤ fieldBall n →
      2 * heightGap ≤ |nodeHeight (diskHierarchy U c h) s -
        a.alignedHeight (nodeHeight (diskHierarchy V d k) t)| →
      ¬ ProperBoundaryComponent (onSphere (nodeWindow (diskHierarchy U c h) s))
        (onSphere (nodeWindow (diskHierarchy V d k) t))) :
    LC n (restrictField (fieldBall n) h) (signedDiskSystem U c h) (signedDiskSystem V d k) := by
  intro W X s t x y hW hX hs' ht hBx hBy hg
  obtain ⟨r, hr, hra, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW.1
  obtain ⟨b, hb, hba, rfl⟩ := (occurs_signedDiskSystem V d k X).1 hX.1
  have hvW := G.valid.1 _ hW.1 |>.1
  have hvX := G'.valid.1 _ hX.1 |>.1
  have hle := side_le hvW hW.2 hs'
  have hle' := side_le hvX hX.2 ht
  have hbW := side_boundedDisk hvW (G.noPole _ hW.1) hs'
  have hbX := side_boundedDisk hvX (G'.noPole _ hX.1) ht
  have ew := G.window_eq hr hra hs'
  have ew' := G'.window_eq hb hba ht
  -- the two heights
  have hx0 : x = (P38.nodeState U c h r).2 := by
    rw [P202.restrict_restrict a.left_le hle] at hBx
    refine hBx.unique hbW ?_
    rw [ew]
    exact G.bh r hra
  have hy0 : (P38.nodeState V d k b).2 = y + (a.shift : ℝ) * commonPeriod := by
    refine boundaryHeight_eq_of_field_shift hbX hBy
      (l := restrictField (sideWindow (nodeWall V d k b) t) k) ?_ ?_
    · rw [ew']
      exact G'.bh b hba
    · rw [← restrict_fieldHeightEquiv hle', ← a.eq, P202.restrict_restrict a.right_le hle']
  -- the node data in the language of `diskHierarchy`
  have w1 : nodeWindow (diskHierarchy U c h) r = (P38.nodeState U c h r).1 :=
    congrArg Prod.fst (P38.s43_nodeState U c h r)
  have w2 : ∀ b, nodeWindow (diskHierarchy V d k) b = (P38.nodeState V d k b).1 := fun b =>
    congrArg Prod.fst (P38.s43_nodeState V d k b)
  have e1 : nodeHeight (diskHierarchy U c h) r = x :=
    (congrArg Prod.snd (P38.s43_nodeState U c h r)).trans hx0.symm
  have e2 : nodeHeight (diskHierarchy V d k) b = y + (a.shift : ℝ) * commonPeriod :=
    (congrArg Prod.snd (P38.s43_nodeState V d k b)).trans hy0
  have a1 : (diskHierarchy U c h).active r := by
    simpa only [diskHierarchy, Hierarchy.active, P38.s43_activeNode, decide_eq_true_eq] using hra
  have a2 : ∀ b, (diskHierarchy V d k).active b ↔ P38.ActiveNode V d k b := fun b => by
    simp only [diskHierarchy, Hierarchy.active, P38.s43_activeNode, decide_eq_true_eq]
  have s1 := G.side_eq hr hra hs'
  have s2 := G'.side_eq hb hba ht
  have l1 : nodeWindow (diskHierarchy U c h) r ≤ fieldBall n := by rw [w1, ← ew]; exact hle
  have l2 : nodeWindow (diskHierarchy V d k) b ≤ fieldBall n := by rw [w2, ← ew']; exact hle'
  constructor
  · intro hsub
    obtain ⟨i, hi, hin⟩ := hs b r ((a2 b).2 hba) a1 l2 l1 (by
      rw [w1, w2]
      intro z hz
      have h1 : pt z ∈ (nodeWall V d k b).side t := hsub (by rw [s1]; exact mem_image_of_mem _ hz)
      rw [s2] at h1
      exact (OnePoint.coe_injective.mem_set_image).1 h1) (by
      rw [e1, e2, show y + (a.shift : ℝ) * commonPeriod - (x - -((a.shift : ℝ) * commonPeriod)) =
        y - x by ring, abs_sub_comm]
      exact hg)
    have hia := (a2 _).1 hi
    have hne : i :: b ≠ [] := List.cons_ne_nil _ _
    obtain ⟨u, hu⟩ := G'.exists_inner (P1139.Good.occ hne hia)
    refine ⟨nodeWall V d k (i :: b), u, P1199.node_child G' hb ht hia, ?_, ?_⟩
    · rw [s1, G'.side_eq hne hia hu, ← w1, ← w2]
      exact image_mono hin
    · rw [s2, G'.side_eq hne hia hu]
      exact subset_closure.trans (G'.clos b i hia)
  · have h1 := hx r b a1 ((a2 b).2 hba) l1 l2 (by
      rw [e1, e2]
      unfold AlignedRealLift.alignedHeight
      rwa [add_sub_cancel_right])
    rwa [w1, w2, ← s1, ← s2] at h1

/-- The boundary height of the field at a bounded side is the side mean in the common lift. -/
theorem rep_height {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid)
    (hL : LiftAtWall J W (liftAtWall J W)) {t : Side}
    (hB : BoundaryHeight (sideWindow W t) (W.datum t)
      (restrictField (sideWindow W t) (liftAtWall J W))) :
    BoundaryHeight (sideWindow W t) (realSideMean J.rep W t)
      (restrictField (sideWindow W t) J.rep) := by
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  obtain ⟨j, hj⟩ := P205.lift_eq hL.1
  have h1 := (P205.actualLevel_eq hW (Lib.N21_2.reduce_rep commonPeriod_pos J) hL hφ).2
  have h2 : liftAtWall J W φ = J.rep φ + (j : ℝ) * commonPeriod := by
    conv_lhs => rw [hj]
    rw [Lib.N25_2Pin.shift_apply, hφ, mul_one]
  have h3 : realSideMean J.rep W t = W.datum t + -((j : ℝ) * commonPeriod) := by
    unfold realSideMean Wall.datum sideHeight
    rw [h1, h2]
    ring
  have h4 : restrictField (sideWindow W t) (liftAtWall J W) =
      fieldHeightEquiv (sideWindow W t) ((j : ℝ) * commonPeriod)
        (restrictField (sideWindow W t) J.rep) := by
    rw [← restrict_fieldHeightEquiv le_top]
    exact congrArg _ hj
  have h5 := hB.shift (d := -((j : ℝ) * commonPeriod))
  rwa [h4, unshift, ← h3] at h5

end CriticalFK.P1310
