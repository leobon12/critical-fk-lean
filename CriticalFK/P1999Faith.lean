import CriticalFK.P1999Label
import CriticalFK.P1616Point
import CriticalFK.P1742Corner
import CriticalFK.P913Disjoint
import CriticalFK.P487Bridge

/-! P1999: in the disks of one exploration of a cap, different vertices are different points of the sphere (`Faith`). So a vertex which is cut
off as a point disk is no corner of the survivor. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open I01 S03 S08 P160

/-- Darts which start at one point of the sphere start at one vertex of the disk. -/
def Faith {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Prop :=
  ∀ a b, sideOrigin M (D.dart a) = sideOrigin M (D.dart b) → diskVertex D.filling.2 a = diskVertex D.filling.2 b

theorem faith_cap {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : J.Exact) : Faith J.interior := fun _ _ hab =>
  P1742.corner_eq_of (red := false) h (fun a => diskVertex D a) (fun a => P487.vertex_step D a) hab

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}

/-- A label of the assembled darts which is constant along turns is a function of the point. -/
theorem label_of {α : Type} {β : Type} (hz : Faith z.disk) {flip next : α → α} {crossed : α → Prop} {root : α} {e : α ≃ DiskDart z.disk.filling.2}
    (h : ActiveModel z flip next crossed root e) (v : α → β) (hv : ∀ a, v (next (flip a)) = v a) {a b : α}
    (hab : sideOrigin _ (z.disk.dart (e a)) = sideOrigin _ (z.disk.dart (e b))) : v a = v b := by
  have := P487.vertex_factor z.disk.filling.2 (fun a => v (e.symm a)) (fun a => by
    obtain ⟨y, rfl⟩ := e.surjective a
    rw [← h.1, ← h.2.1, e.symm_apply_apply, e.symm_apply_apply, hv]) (hz _ _ hab)
  simpa only [e.symm_apply_apply] using this

/-- The disk C is cut off, R stays: a point C is the start of a dart of z and of no dart of R. -/
structure Sep (z : PeelState (ST1.representative x.1.1)) (C R : EmbeddedDisk (ST1.representative x.1.1)) : Prop where
  child : Faith C
  rest : Faith R
  at_ : C.filling.1 = 0 → ∃ d, C.point = sideOrigin _ (z.disk.dart d)
  off : C.filling.1 = 0 → ∀ b, sideOrigin _ (R.dart b) ≠ C.point

theorem bridge_sep (hz : Faith z.disk) {A B} (h : EmbeddedBridge z A B) : Sep z A B ∧ Sep z B A := by
  obtain ⟨e, hm, hA, hB, -, -, h1, h2⟩ := h
  have key := fun {a b} => label_of hz hm (P487.bLabel A.filling.2 B.filling.2) P487.bLabel_turn (a := a) (b := b)
  have fA : Faith A := fun a b hab => by rw [hA, hA] at hab; exact Sum.inl.inj (key hab)
  have fB : Faith B := fun a b hab => by rw [hB, hB] at hab; exact Sum.inr.inj (key hab)
  refine ⟨⟨fA, fB, fun h0 => ⟨_, h1 h0⟩, fun h0 b hb => ?_⟩, ⟨fB, fA, fun h0 => ⟨_, h2 h0⟩, fun h0 b hb => ?_⟩⟩
  · rw [h1 h0, hB] at hb; cases key hb
  · rw [h2 h0, hA] at hb; cases key hb

theorem face_sep (hz : Faith z.disk) (hl : P659.Located z.disk) (hv : z.Valid) {s : F14.Side} {runs : List ℕ} {C R}
    (hR : ∀ a, P490.Slot R.filling.2 a → P70.sideColor _ (R.dart a) = R.blue) (h : EmbeddedFace x z s runs C R) : Sep z C R := by
  obtain ⟨hk, hsum, hper, e, hm, hCd, hRd, hb, hrb, i, t, ht, -, hpt⟩ := h
  have hq : runs.length ≤ R.filling.1 := by
    have hq := P656.valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hq
    omega
  have H := P490.run_RW C.filling.2 R.filling.2 s hk hsum.symm hq
  have H' := P487.run_RW C.filling.2 R.filling.2 s hk hsum.symm hq
  have kI := fun {a b} => label_of hz hm (iLabel C.filling.2 R.filling.2 (runWord s runs)) (iLabel_turn H) (a := a) (b := b)
  have kO := fun {a b} => label_of hz hm (P487.oLabel C.filling.2 R.filling.2 (runWord s runs)) (P487.oLabel_turn H') (a := a) (b := b)
  -- a point C starts at an inner dart of the ring
  have inner : C.filling.1 = 0 → ∃ j, C.point = sideOrigin _ (z.disk.dart (e (.inr (j,false)))) := fun h0 => by
    have hw : (runWord s runs)[i] = true := by
      by_contra hj
      have := P490.ct_lt (b := false) (i := i) (by simpa using hj)
      rw [H.inner, h0] at this; omega
    rw [hw] at ht
    refine ⟨cyclicNext i, ?_⟩
    have hf : z.disk.dart (e (.inr (cyclicNext i,false))) = tutteFlip _ (.inl t) := by
      rw [← ht, ← hl.flip, ← hm.1]; rfl
    have hcol : P70.sideColor (ST1.representative x.1.1) (.inl t) = R.blue := by
      obtain ⟨a, ha⟩ := P490.bd_exists R.filling.2 (by omega) (P490.ct (runWord s runs) true (i.val+1) - 1)
      have h1 := P490.link_inv' (fun y => P70.sideColor _ (z.disk.dart (e y))) H (fun y => by
        have := hl.color (e y)
        rw [← hm.1, ← hm.2.1] at this; exact this) i ha
      rw [ht, ← hRd] at h1
      rw [h1]; exact hR a ⟨_, ha⟩
    obtain ⟨a, ha, hac, hao⟩ := P1616.flag_origin (ST1.representative x.1.1) t C.blue
    rw [hf, hpt h0, ← hao]
    rcases ha with rfl | rfl
    · rw [hcol, hrb, hb] at hac
      revert hac; cases z.disk.blue <;> simp
    · rfl
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun h0 => ?_, fun h0 b hb => ?_⟩
  · rw [hCd, hCd] at hab; exact Option.some.inj (kI hab)
  · rw [hRd, hRd] at hab; exact Option.some.inj (kO hab)
  · obtain ⟨j, hj⟩ := inner h0; exact ⟨_, hj⟩
  · obtain ⟨j, hj⟩ := inner h0
    rw [hj, hRd] at hb
    cases kO hb

theorem event_sep (hz : Faith z.disk) (hl : P659.Located z.disk) {a} (h : IsPeelEvent x z a) : Sep z a.child a.after.disk := by
  have hloc := (P656.event_placed hl.toPlaced h).2
  obtain ⟨hv, -, -, -, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB
    · exact (bridge_sep hz hB).1
    · exact (bridge_sep hz hB).2
  · exact face_sep hz hl hv hloc.rim h.2.2.1
end CriticalFK.P1999
