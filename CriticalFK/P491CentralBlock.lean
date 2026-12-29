import CriticalFK.P491Blocks
import CriticalFK.P491LimitLoops
import CriticalFK.P491SmallLoops

/-! Singleton correspondences for the central loops of positive jumps. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

lemma singleton_block {D : S08.Filling} (H : Frame D) (y : LoopDisk) (𝒦 : Set (Set ℂ))
    (a : S09.SourceLoop (capSample H.cap)) (b : Occurrence y.2) {τ δ ε : ℝ}
    (hδ : 0 ≤ δ) (hbound : τ + 2*δ ≤ ε) (ha : a ≠ capLoop H.cap)
    (hd : dLoop (loopOf (H.tour a)) (occurrenceLoop b) < δ)
    (hp : |(S03.bluePerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 -
        cutLength y.1.1 (occurrenceLoop b)| < ε ∧
      |(S03.redPerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 -
        cutLength y.1.1 (occurrenceLoop b)| < ε) :
    Nonempty (LoopBlock H y 𝒦 {a} {b} τ δ ε) := by
  refine ⟨⟨fun a' b' => a' = a ∧ b' = b ∧ τ ≤ (occurrenceLoop b).diameter,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro a' b' c ⟨rfl,_,_⟩ ⟨rfl,_,_⟩; rfl
  · rintro a' b' ⟨_,rfl,_⟩; exact mem_singleton _
  · rintro a' b' ⟨rfl,_,_⟩; exact ha
  · rintro a' b' ⟨_,rfl,h⟩; exact h
  · rintro a' b' ⟨rfl,rfl,_⟩; exact ⟨hd,hp⟩
  · rintro a' (rfl : a' = a) hh
    have hb : (occurrenceLoop b).diameter < τ := by
      by_contra hn; exact hh ⟨b,rfl,rfl,le_of_not_gt hn⟩
    have hs := loopSmall_near (𝒦 := 𝒦) hδ hbound hd (.inl hb)
    simpa only [LoopSmall,trace_loopOf] using hs
  · intro b' hb' hh
    have he : b' = b := hb'
    subst b'
    left
    have hb : (occurrenceLoop b).diameter < τ := by
      by_contra hn; exact hh ⟨a,rfl,rfl,le_of_not_gt hn⟩
    exact hb.trans_le (by linarith)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma central_block (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (𝒦 : Set (Set ℂ)) (j : PositiveJump T ω) {τ δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hbound : τ + 2*δ ≤ ε) :
    ∀ᶠ n in atTop, ∃ r : LevelRing L n, r.index = L.step j n ∧
      Nonempty (LoopBlock (H n) (T.disk ω) 𝒦 {r.loop hL (H n)}
        {limitLoops hL (.inl j)} τ δ ε) := by
  obtain ⟨d,hj,hpos⟩ := j.property
  filter_upwards [fixed_positive_ring hL hj hpos,
    fixed_ring_loop hcap hL F H G hG hH hj hδ,
    fixed_ring_perimeters hL H hj hε] with n hn hd hp
  obtain ⟨r,hr⟩ := hn
  refine ⟨r,hr,singleton_block (H n) (T.disk ω) 𝒦 _ _ hδ.le hbound (r.nonseam hL (H n)) ?_ ?_⟩
  · rw [(limitLoops_positive hL j hj).1]
    exact hd r hr
  · rw [(limitLoops_positive hL j hj).2]
    exact (hp r hr).2

end CriticalFK.P491
