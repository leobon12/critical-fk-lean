import CriticalFK.P491Track
import CriticalFK.P491RunDisjoint
import CriticalFK.P491CapTurn

/-! Vertex invariance and interior embeddings along the actual survivors of a run. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 S08 S48 F14 I01

lemma attach_turn {D : Filling} {a : Step} {C E : Piece D}
    (hD : 2 ≤ D.1) (h : Attach D a C E) {β : Type*} {s : DiskDart D.2 → β}
    (hs : Turn D s) : Turn E.filling (s ∘ E.dart) := by
  cases a with
  | bridge side k =>
    cases side <;> obtain ⟨_,E₀,r,e,hr,_,hj,hC,hE⟩ := h
    · rw [show E.dart = (fun a => e (.inl (.inr a))) ∘ r from funext hE]
      exact (bridge_turn_right hj hs).reroot hr
    · rw [show E.dart = (fun a => e (.inl (.inl a))) ∘ r from funext hE]
      exact (bridge_turn_left hj hs).reroot hr
  | face side runs =>
    obtain ⟨h0,hC,E₀,r,e,hr,hq,hj,hC',hE⟩ := h
    rw [show E.dart = (fun a => e (.inl (.inl (.inr a)))) ∘ r from funext hE]
    exact (face_turn_outer (run_RW C.filling.2 E₀.2 side h0 hC (by omega)) hj hs).reroot hr

variable {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
  {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

lemma Track.embedding (h : Track D T b w l c E)
    (hT : DiskEmbedding T.filling D T.dart) {i : ℕ} (hi : i ≤ w.length) :
    DiskEmbedding (E i).filling D (E i).dart :=
  run_embedding (h.run i hi) hT _ (by simp)

lemma Track.turn (h : Track D T b w l c E) {β : Type*} {s : DiskDart D.2 → β}
    (hs : Turn T.filling (s ∘ T.dart)) {i : ℕ} (hi : i ≤ w.length) :
    Turn (E i).filling (s ∘ (E i).dart) := by
  induction i with
  | zero => rw [h.start]; exact hs
  | succ i ih =>
    obtain ⟨C,E',_,he,_,_,ha⟩ := h.step i hi
    have hp : 2 ≤ (E i).filling.1 := by
      rw [h.per i (by omega)]; unfold SideLengths.perimeter; omega
    have ht := attach_turn hp ha (ih (by omega))
    rw [he]
    exact ht

lemma Track.apart (h : Track D T b w l c E)
    (hT : DiskEmbedding T.filling D T.dart) {i j : ℕ} (hij : j < i) (hi : i ≤ w.length)
    {P : Piece D} (hP : l[j]? = some P) (a : DiskDart P.filling.2)
    (x : DiskDart (E i).filling.2) : P.dart a ≠ (E i).dart x := by
  obtain ⟨C,E',hC,hE,_,_,ha⟩ := h.step j (by omega)
  obtain rfl := Option.some.inj (hP.symm.trans hC)
  obtain ⟨y,hy⟩ := (h.later hij hi).1 x
  obtain ⟨y,hy'⟩ := dart_cast hE y
  rw [hy,hy']
  exact fun he => attach_darts_disjoint ha a y ((h.embedding hT (by omega)).inj he)

lemma Track.occ {x : FDisk} {b w l c E}
    (h : Track x.1 (wholePiece x.1) b w l c E) {i : ℕ} (hi : i ≤ w.length)
    {o : Occurrence} (ho : o.height ≤ (c i).get o.side)
    {a : DiskDart (E i).filling.2} (ha : boundaryDart (E i).filling.2 (occSlot (c i) o) = some a) :
    OccAt x b w i o ((E i).dart a) := by
  refine ⟨c i,l.take i ++ [E i],E i,h.lens hi,ho,h.run i hi,?_,?_⟩
  · simp
  · rw [ha]; rfl

end CriticalFK.P491.R
