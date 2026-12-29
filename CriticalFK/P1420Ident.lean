import CriticalFK.P1172Caller
import CriticalFK.P491LevelRings

/-! P1420: the ring which `P1172.ringDarts` reads is the ring `P491.LevelRing` of the same step, with the same numbers of the darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1420
open S03 S08 S48 F14 I01 P491

/-- The identification of a face step with its parts is unique. -/
theorem face_equiv {D : Filling} {S N : Piece D} {c c' : SideLengths} {side : F14.Side} {runs : List ℕ}
    (A : FaceStep S N c c' side runs) {C E₀ : Filling}
    {e : FaceDart C.2 E₀.2 (runWord side runs).length ≃ DiskDart S.filling.2}
    (hC : C.1 = runs.sum) (hE : E₀.1 + 2 = S.filling.1 + runs.length)
    (he : IsJoin S.filling (faceFlip C.2 E₀.2) (faceNext C.2 E₀.2 (runWord side runs)) (faceCrossed C.2 E₀.2) (.inl (.inr false)) e)
    (i : Fin (runWord side runs).length) (b : Bool) : e (.inr (i, b)) = A.equiv (.inr (i, b)) := by
  obtain ⟨E₁, r, hr⟩ := P480.rer_exists (newRoot E₀.1 (.face side runs)) E₀
  have hA : Attach S.filling (.face side runs) ⟨C, fun a => e (.inl (.inl (.inl a)))⟩ ⟨E₁, fun a => e (.inl (.inl (.inr (r a))))⟩ :=
    ⟨A.positive, hC, E₀, r, e, hr, hE, he, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := P489.attach_unique A.per A.lengths hA A.attach
  obtain ⟨child, tail, next, per, lengths, positive, childPer, outer, reroot, equiv, rooted, outerPer, joined, childDart, tailDart⟩ := A
  dsimp only at *
  subst h1 h2
  dsimp only at *
  have h3 : outer.1 = E₀.1 := by omega
  rw [h3] at rooted
  obtain rfl := P480.Rer.right_unique ⟨r, hr⟩ ⟨reroot, rooted⟩
  exact DFunLike.congr_fun (P489.join_unique he joined) _

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem survivor_eq (hL : Level T ω L) {n l : ℕ} (hl : l ≤ (L.word n).length) {E : Piece (L.x n).1}
    (h : P1172.Survives (L.x n) (L.split n) (L.word n) l E) : E = levelSurvivor hL n l :=
  P1172.survives_unique h ⟨_, (levelTrack hL n).run l hl, by simp⟩

/-- The cell of a ring dart is a central flag of the ring of P491. -/
theorem ring_dart (hL : Level T ω L) {n l lo hi : ℕ} (H : Frame (L.x n).1) {d : DiskDart (L.x n).1.2}
    (hd : d ∈ P1172.ringDarts (L.x n) (L.split n) (L.word n) l lo hi) :
    ∃ (r : LevelRing L n) (k : Fin (runWord r.side r.runs).length) (b : Bool), r.index = l ∧
      lo ≤ P1172.baseNumber r.side r.runs k ∧ P1172.baseNumber r.side r.runs k < hi ∧
      dartCell H.cap d = range (spot H.cap (centralFlag (r.step hL).joined (r.embedding hL) H k b)) := by
  obtain ⟨E, s, runs, C, E₀, e, q, hS, hw, -, hC, hE, he, h1, h2, rfl⟩ := hd
  obtain rfl := survivor_eq hL (List.getElem?_eq_some_iff.1 hw).1.le hS
  let r : LevelRing L n := ⟨l, s, runs, hw⟩
  refine ⟨r, q, (runWord s runs)[q], rfl, h1, h2, ?_⟩
  have h3 := centralFlag_spec (r.step hL).joined (r.embedding hL) H q (runWord s runs)[q]
  rw [← face_equiv (r.step hL) hC hE he] at h3
  have h4 := (Equiv.symm_apply_eq _).2 h3.symm
  change dartCell H.cap ((levelSurvivor hL n l).dart (e (.inr (q, (runWord s runs)[q])))) = _
  unfold dartCell
  erw [h4]

end CriticalFK.P1420
