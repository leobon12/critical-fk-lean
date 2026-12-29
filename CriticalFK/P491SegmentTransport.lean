import CriticalFK.P491ChartLoops
import CriticalFK.P491DualPoint

/-! Exact segment transport for the proposed trace-preserving corner exchange. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 ST1 S03 P70 P84 ST3

def dualSamePoint {m n : ℕ+} (t : Flag m) (u : Flag n) (p : Triangle) : Triangle :=
  if t.2 = u.2 then p else dualPoint p

lemma dualSamePoint_segment {m n : ℕ+} {M : Decorated m} {N : Decorated n}
    {t : Flag m} {u : Flag n} (hf : firstFlag M t ↔ firstFlag N u) (s : unitInterval) :
    dualSamePoint t u (segmentPoint M.2 t s) = segmentPoint N.2 u s := by
  unfold dualSamePoint
  by_cases hb : t.2 = u.2
  · rw [ite_eq_left hb]
    have hc : t.1.1 ∈ M.2 ↔ u.1.1 ∈ N.2 := by
      unfold firstFlag at hf
      rw [hb] at hf
      cases u.2 <;> by_cases ht : t.1.1 ∈ M.2 <;> by_cases hu : u.1.1 ∈ N.2 <;>
        simp_all
    simp only [segmentPoint, hc]
  · rw [ite_eq_right hb]
    apply dualPoint_segment
    unfold firstFlag at hf
    cases h₁ : t.2 <;> cases h₂ : u.2 <;>
      by_cases ht : t.1.1 ∈ M.2 <;> by_cases hu : u.1.1 ∈ N.2 <;> simp_all

lemma child_segment_transport {D : S08.Filling} (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {u : Flag (ST4.size H.cap.index)}
    (h : SameFlag H.cap P F.cap t u) (s : unitInterval) :
    dualSamePoint t u (segmentPoint (representative F.cap.sample.1).2 t s) =
      segmentPoint (representative H.cap.sample.1).2 u s :=
  dualSamePoint_segment (sameFlag_first P hP F H h) s

lemma child_tour_close {D : S08.Filling} (hcap : CapSphere) (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    (φ : S07.ClosureMap) {r ε : ℝ} (hr : 0 ≤ r) (hε : r < ε)
    (hc : ∀ t u, SameFlag H.cap P F.cap t u → ∀ s : unitInterval,
      dist (H.place (spot H.cap u (segmentPoint (representative H.cap.sample.1).2 u s)))
        (OnePoint.some (ext φ (plane (F.place
          (spot F.cap t (segmentPoint (representative F.cap.sample.1).2 t s)))))) ≤ r)
    (i : S09.SourceLoop (capSample F.cap)) (hi : i ≠ capLoop F.cap) :
    dLoop (loopOf (H.tour (childLoop P hP F H i)))
      (loopOf (chartTour φ (F.tour i) (frame_trace_disc hcap F hi))) < ε := by
  let e := childInterfaceIso P hP F H i hi
  rw [← placedTour_loop F H e]
  apply lt_of_le_of_lt (P263.dLoop_le_of_near _ _ r hr _) hε
  intro z
  obtain ⟨⟨t,s⟩,ht⟩ := traceSegment_surjective (representative F.cap.sample.1) i
    (frameTraceTour F i z)
  have hp : F.tour i z = F.place
      (spot F.cap t.val (segmentPoint (representative F.cap.sample.1).2 t.val s)) := by
    have hx := congrArg (fun x : LoopTrace (representative F.cap.sample.1) i => F.place x.val) ht
    change F.place (spot F.cap t.val (segmentPoint
      (representative F.cap.sample.1).2 t.val s)) = F.place (F.place.symm (F.tour i z)) at hx
    rw [Homeomorph.apply_symm_apply] at hx
    exact hx.symm
  change dist (H.place (e.traceMap (frameTraceTour F i z)).val)
    (OnePoint.some (ext φ (plane (F.tour i z)))) ≤ r
  rw [← ht, e.traceMap_segment, hp]
  exact hc t.val (childFlag P hP F H i hi t) (childFlag_spec P hP F H i hi t) s

lemma child_tour_close_dual {D : S08.Filling} (hcap : CapSphere) (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    (φ : S07.ClosureMap) {r ε : ℝ} (hr : 0 ≤ r) (hε : r < ε)
    (hc : ∀ t u, SameFlag H.cap P F.cap t u → ∀ p,
      dist (H.place (spot H.cap u (dualSamePoint t u p)))
        (OnePoint.some (ext φ (plane (F.place (spot F.cap t p)))) : ST3.Sphere) ≤ r)
    (i : S09.SourceLoop (capSample F.cap)) (hi : i ≠ capLoop F.cap) :
    dLoop (loopOf (H.tour (childLoop P hP F H i)))
      (loopOf (chartTour φ (F.tour i) (frame_trace_disc hcap F hi))) < ε := by
  apply child_tour_close hcap P hP F H φ hr hε _ i hi
  intro t u h s
  rw [← child_segment_transport P hP F H h s]
  exact hc t u h _

end CriticalFK.P491
