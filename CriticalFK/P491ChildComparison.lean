import CriticalFK.P491SegmentTransport
import CriticalFK.P491ChartOccurrence
import CriticalFK.P491Jumps

/-! Loop comparison inside a fixed child, including both parent perimeter units. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

lemma inside_of_loop_near (η ζ : ParametrizedLoop) {δ ε : ℝ}
    {𝒦 : Set (Set ℂ)} (hd : dLoop (loopOf η) (loopOf ζ) < δ)
    (h : InsideOne ε 𝒦 (range ζ)) : InsideOne (δ + ε) 𝒦 (range η) := by
  rw [dLoop_loopOf] at hd
  obtain ⟨r,hr⟩ := P12.frechet_exists_lt hd
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,hz,ht⟩ := h _ ⟨r t,rfl⟩
  refine ⟨z,hz,lt_of_le_of_lt (dist_triangle _ (ζ (r t)) _) ?_⟩
  have hh := (ContinuousMap.dist_apply_le_dist t).trans_lt hr
  change dist (η t) (ζ (r t)) < δ at hh
  linarith

lemma child_perimeters_near {D : S08.Filling} (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (i : S09.SourceLoop (capSample F.cap)) (l : ℝ),
      i ≠ capLoop F.cap → |l| ≤ C → |(P.filling.1 : ℝ) / D.1 - c| < δ →
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i : ℝ) / P.filling.1 - l| < δ →
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i : ℝ) / P.filling.1 - l| < δ →
      |(S03.bluePerimeter (ST1.representative H.cap.sample.1) (childLoop P hP F H i) : ℝ) / D.1 - c*l| < ε ∧
      |(S03.redPerimeter (ST1.representative H.cap.sample.1) (childLoop P hP F H i) : ℝ) / D.1 - c*l| < ε := by
  obtain ⟨δ,hδ,hd⟩ := perimeter_product_error hc hC hε
  refine ⟨δ,hδ,fun i l hi hl hratio hb hr => ?_⟩
  have hpos := frame_pos F
  have hb' := hd _ _ l (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio hb hl
  have hr' := hd _ _ l (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio hr hl
  rw [← perimeter_rescale hpos] at hb' hr'
  rcases childLoop_perimeters P hP F H i hi with ⟨eb,er⟩ | ⟨eb,er⟩
  · rw [← eb,← er]; exact ⟨hb',hr'⟩
  · rw [← er,← eb]; exact ⟨hr',hb'⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- Child agreement is uniform over every loop of this child, without a bound on its length. -/
lemma child_loops_follow (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      ∀ (i : S09.SourceLoop (capSample (F n _ P h hp).cap)) (hi : i ≠ capLoop (F n _ P h hp).cap),
        dLoop (loopOf ((H n).tour (childLoop P
          (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h)) (F n _ P h hp) (H n) i)))
          (loopOf (chartTour (T.shut ω j) ((F n _ P h hp).tour i)
            (frame_trace_disc hcap (F n _ P h hp) hi))) < ε := by
  filter_upwards [matched_flag_close hcap hL F H G hG hH hj (ε/2) (by positivity)]
    with n hn P h hp i hi
  apply child_tour_close_dual hcap P (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h))
    (F n _ P h hp) (H n) (T.shut ω j) (show 0 ≤ ε/2 by positivity) (by linarith) _ i hi
  intro t u htu p
  exact (hn P h hp t u htu p).le

end CriticalFK.P491
