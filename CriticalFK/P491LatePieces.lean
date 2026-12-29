import CriticalFK.P491LevelCover
import CriticalFK.P491ChildComparison

/-! Every interface inside an unretained finite piece is small in the parent frame. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST3 P84

lemma child_trace_cells {D : S08.Filling} (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    {i : S09.SourceLoop (capSample F.cap)} (hi : i ≠ capLoop F.cap)
    {z : Sphere} (hz : z ∈ range (H.tour (childLoop P hP F H i))) :
    ∃ a, z ∈ H.place '' dartCell H.cap (P.dart a) := by
  rw [(H.tour_spec _).2] at hz
  obtain ⟨z,⟨t,ht,s,hs⟩,rfl⟩ := hz
  subst z
  obtain ⟨t',_,a,_,ha⟩ := childLoop_flag_preimage P hP F H hi ht
  exact ⟨a,_,flag_cell H.cap ha _,rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma late_piece_loops_small (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ k P (h : (L.pieces n)[k]? = some P) (hp : 0 < P.filling.1),
      (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ k) →
      ∀ i : S09.SourceLoop (capSample (F n k P h hp).cap), i ≠ capLoop (F n k P h hp).cap →
      (loopOf ((H n).tour (childLoop P (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h))
        (F n k P h hp) (H n) i))).diameter < ε := by
  obtain ⟨δ,hδ,hd⟩ := uniform_some (show 0 < ε/6 by positivity)
  obtain ⟨N,hN⟩ := hG.2.2.2.2.2.2 δ hδ
  refine ⟨N,?_⟩
  filter_upwards [hN,hH (ε/6) (by positivity)] with n hn hnH k P h hp hex i hi
  unfold Loop.diameter
  rw [trace_loopOf]
  apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (show 0 ≤ ε/2 by positivity) ?_) (by linarith)
  intro z hz z' hz'
  obtain ⟨a,u,hu,rfl⟩ := child_trace_cells P _ (F n k P h hp) (H n) hi hz
  obtain ⟨a',u',hu',rfl⟩ := child_trace_cells P _ (F n k P h hp) (H n) hi hz'
  have hside := ((hcap _ (size_pos hL n)).2 (H n).cap (H n).exact).2.1
  have hs := hside (P.dart a) hu
  have hs' := hside (P.dart a') hu'
  have hh := hd _ ((hG.1 n).2 hs) _ ((hG.1 n).2 hs') (hn k P h hex a a' u hu u' hu')
  have h1 := hnH u hs
  have h2 := hnH u' hs'
  have htri := dist_triangle4 ((H n).place u) (OnePoint.some (G n u))
    (OnePoint.some (G n u')) ((H n).place u')
  rw [dist_comm ((OnePoint.some (G n u')) : Sphere)] at htri
  linarith

end CriticalFK.P491
