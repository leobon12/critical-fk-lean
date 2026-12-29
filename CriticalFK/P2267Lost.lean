import CriticalFK.P2239Disk
import CriticalFK.P2128Piece
import CriticalFK.P2128Jump
import CriticalFK.P2128Slice

/-! P2267: a base which a ring uses up at once has a triangle of the ring on one of its two sides (`lost_ring`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2267
open I01 S03 P2129

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- **The active edge has a triangle of the ring on one side.** -/
theorem lost_ring (H : P2128.Go x z e) (hs : e.step = .face s runs) (h0 : 0 < runs.length) {t} (hd : bs (ST1.representative x.1.1) t ∈ range z.disk.dart)
    (hc : bs (ST1.representative x.1.1) t ∉ range e.child.dart) (ha : bs (ST1.representative x.1.1) t ∉ range e.after.disk.dart) :
    .inl t ∈ range z.disk.dart ∨ .inl (op (ST1.representative x.1.1) t) ∈ range z.disk.dart := by
  have hx : P872.Exact z.disk := P1118.located_exact H.loc
  obtain ⟨δ, A, R⟩ := P2128.ringed_of H hs
  have hl : 0 < (runWord s runs).length := by
    have h1 := (P491.runWord_count s runs).1
    have h2 : (runWord s runs).count true ≤ (runWord s runs).length := List.count_le_length
    exact h0.trans_le (h1.symm.le.trans h2)
  let j : Fin (runWord s runs).length := ⟨0, hl⟩
  have hw : (runWord s runs)[j] = true := P2128.word_first hl
  have h1 := R.root j hw (P490.ct_zero _ _)
  obtain ⟨u, h2, -, h3, -⟩ := R.loop.tri j
  rw [h3] at h1
  have h4 : .inl u ∈ range z.disk.dart := h2 ▸ (R.mine j _).1
  have key : ∀ v, bs (ST1.representative x.1.1) v = bs (ST1.representative x.1.1) u → .inl v ∈ range z.disk.dart := fun v hv => by
    rcases (P70.triangleOf_eq_iff _ u v).1 (Sum.inr.inj hv).symm with rfl | rfl
    · exact h4
    · exact seam_mem hx h4
  rcases P2239.lost_active hx H.ev hd hc ha with h | h
  · refine .inr (key _ ?_)
    rw [← flip_bs]
    have h5 : bs (ST1.representative x.1.1) t = A := P656.sideNumber_injective (h.trans R.act.symm)
    exact (congrArg _ h5).trans h1.symm
  · refine .inl (key _ ?_)
    have h5 : tutteFlip _ (bs (ST1.representative x.1.1) t) = A := P656.sideNumber_injective (h.trans R.act.symm)
    exact ((P70.tutteFlip_involutive _ _).symm.trans (congrArg _ h5)).trans h1.symm
end CriticalFK.P2267
