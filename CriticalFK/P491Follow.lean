import CriticalFK.P491Compact
import CriticalFK.P91Circle

/-! The boundary and child-agreement parts of the one-level comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma origin_cell {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2)
    (a : S03.DiskDart D.2) : origin J a ∈ dartCell J a := by
  unfold origin dartCell
  cases h : J.darts.symm (.inl (.inl a)) with
  | inl t => exact ⟨ST1.triangleCorner (if t.2 then 2 else 0), rfl⟩
  | inr q => exact mem_singleton _

lemma flag_cell {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2)
    {a : S03.DiskDart D.2} {t : ST1.Flag (ST4.size J.index)}
    (h : J.darts (.inl t) = .inl (.inl a)) (p : ST1.Triangle) :
    spot J t p ∈ dartCell J a := by
  unfold dartCell
  rw [← h, Equiv.symm_apply_apply]
  exact ⟨p, rfl⟩

lemma size_pos (hL : Level T ω L) (n : ℕ) : 0 < (L.x n).1.1 :=
  lt_of_lt_of_le (by decide : 0 < 2) (hL.2.1 n).1

lemma follow_plane (hcap : S48.CapSphere) {D : ℕ → S08.Filling}
    (hD : ∀ n, 0 < (D n).1) (H : ∀ n, Frame (D n))
    (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : ∀ n, MapsTo (G n) (capSide (H n).cap) (closedBall 0 1))
    (hH : FramesFollow H G) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ capSide (H n).cap,
      dist (plane ((H n).place u)) (G n u) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := uniform_plane hε
  filter_upwards [hH δ hδ] with n hn u hu
  exact hd _ ((frame_side_iff hcap (hD n) (H n) u).1 hu)
    _ ⟨G n u, hG n hu, rfl⟩ (hn u hu)

lemma childAgree_follow (hcap : S48.CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1)
    (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G) :
    ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)) := by
  intro j hj ε hε
  filter_upwards [hG.2.2.1 j hj (ε / 2) (by positivity),
    follow_plane hcap (size_pos hL) H G (fun n => (hG.1 n).2) hH (ε / 2) (by positivity)]
    with n hn hn' P hP hp
  have hside := ((hcap _ (size_pos hL n)).2 (H n).cap (H n).exact).2.1
  refine ⟨?_, ?_⟩
  · intro t t' htt p
    obtain ⟨a, ha, ha'⟩ := htt
    exact lt_of_le_of_lt (dist_triangle _ (G n (spot (H n).cap t' (samePoint t t' p))) _)
      (by linarith [hn' _ (hside (P.dart a) (flag_cell _ ha' (samePoint t t' p))),
        (hn P hP hp).1 t t' ⟨a, ha, ha'⟩ p])
  · intro a
    exact lt_of_le_of_lt (dist_triangle _ (G n (origin (H n).cap (P.dart a))) _)
      (by linarith [hn' _ (hside (P.dart a) (origin_cell _ _)), (hn P hP hp).2 a])

lemma label_closed {y : LoopDisk} (hy : RegularDisk y) (t : ℝ) :
    y.label t ∈ closedBall (0 : ℂ) 1 := by
  have h := P91.label_mem y.length (mem_sphere_zero_iff_norm.1 hy.1) t
  exact mem_closedBall_zero_iff.2 (le_of_eq h)

lemma boundary_follow (hcap : S48.CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1)
    (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G) :
    ∀ ε > 0, ∀ᶠ n in atTop, BoundaryNear ε (H n) (T.disk ω) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := uniform_some (show 0 < ε / 2 by positivity)
  filter_upwards [hG.2.1 δ hδ, hH (ε / 2) (by positivity)] with n hn hn'
  intro i s t ht p hp
  have hs := (frame_side_iff hcap (size_pos hL n) (H n) _).2 hp
  have hb := hd _ ((hG.1 n).2 hs) _ (label_closed hL.2.2.2.1.1 _)
    (hn i s t ht p hs)
  change dist (OnePoint.some (G n (spot (H n).cap t p)))
    (OnePoint.some ((T.disk ω).label (i / (L.x n).1.1)) : ST3.Sphere) < ε / 2 at hb
  exact lt_of_le_of_lt (dist_triangle _ (OnePoint.some (G n (spot (H n).cap t p))) _)
    (by linarith [hn' _ hs])

end CriticalFK.P491
