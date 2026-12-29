import CriticalFK.P491Parts
import CriticalFK.P491LatePieces

/-! Source coverage by the finitely retained pieces and central rings. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

structure PickedChild (L : LevelData) (n j : ℕ) where
  piece : Piece (L.x n).1
  listed : (L.pieces n)[L.step j n]? = some piece
  positive : 0 < piece.filling.1

def PickedChild.sources (hL : Level T ω L) (F : ChildFrames L) {n j : ℕ}
    (H : Frame (L.x n).1) (c : PickedChild L n j) : Set (S09.SourceLoop (capSample H.cap)) :=
  childSources hL c.listed (F n _ c.piece c.listed c.positive) H

def partSources (hL : Level T ω L) (F : ChildFrames L) {n N : ℕ}
    (H : Frame (L.x n).1) (R : EarlyPositive T ω N → LevelRing L n)
    (C : ∀ j : EarlyChild T ω N, PickedChild L n j.val.val) :
    EarlyPart T ω N → Set (S09.SourceLoop (capSample H.cap))
  | .inl j => {(R j).loop hL H}
  | .inr j => (C j).sources hL F H

lemma source_outside_parts (hL : Level T ω L) (F : ChildFrames L) {n N : ℕ}
    (H : Frame (L.x n).1) (R : EarlyPositive T ω N → LevelRing L n)
    (hR : ∀ j, (R j).index = L.step j.val.val n)
    (C : ∀ j : EarlyChild T ω N, PickedChild L n j.val.val)
    (hneg : ∀ j : EarlyChild T ω N, ∀ d, T.piece ω j.val.val = some d →
      d.positive ≠ true → ∀ r : LevelRing L n, r.index ≠ L.step j.val.val n)
    {ε : ℝ}
    (hchild : ∀ k P (h : (L.pieces n)[k]? = some P) (hp : 0 < P.filling.1),
      (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ k) →
      ∀ i : S09.SourceLoop (capSample (F n k P h hp).cap), i ≠ capLoop (F n k P h hp).cap →
      (loopOf (H.tour (childLoop P (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h))
        (F n k P h hp) H i))).diameter < ε)
    (hring : ∀ r : LevelRing L n, (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ r.index) →
      (loopOf (H.tour (r.loop hL H))).diameter < ε)
    (a : S09.SourceLoop (capSample H.cap)) (ha : a ≠ capLoop H.cap)
    (hout : ¬ ∃ i : EarlyPart T ω N, a ∈ partSources hL F H R C i) :
    (loopOf (H.tour a)).diameter < ε := by
  rcases level_loop_cover hL F H a ha with ⟨k,P,h,hp,q,hq,rfl⟩ | ⟨r,rfl⟩
  · apply hchild k P h hp _ q hq
    intro j hj hjs he
    let i : EarlyChild T ω N := ⟨⟨j,hjs⟩,hj⟩
    have hc := (C i).listed
    have hi : L.step i.val.val n = k := he
    rw [hi] at hc
    have heP : P = (C i).piece := Option.some.inj (h.symm.trans hc)
    subst k
    subst P
    exact hout ⟨.inr i,q,hq,rfl⟩
  · apply hring r
    intro j hj hjs he
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hjs
    by_cases hp : d.positive = true
    · let i : EarlyPositive T ω N := ⟨⟨j,d,hd,hp⟩,hj⟩
      have hh : R i = r := LevelRing.same_index _ ((hR i).trans he)
      exact hout ⟨.inl i,congrArg (fun r : LevelRing L n => r.loop hL H) hh.symm⟩
    · exact hneg ⟨⟨j,hjs⟩,hj⟩ d hd hp r he.symm

end CriticalFK.P491
