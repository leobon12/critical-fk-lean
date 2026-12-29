import CriticalFK.P490Near
import CriticalFK.P656Root

/-! P656: vertex and colour invariants of the embedded disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490

variable {n : ℕ+} {M : ST1.Decorated n}

structure Placed (D : EmbeddedDisk M) : Prop where
  flip : ∀ a, D.dart (diskFlip D.filling.2 a) = tutteFlip M (D.dart a)
  cross : ∀ a, diskCrossed D.filling.2 a ↔ ∃ t, D.dart a = .inl t
  vertex : Turn D.filling (fun a => sideOrigin M (D.dart a))
  color : Turn D.filling (fun a => P70.sideColor M (D.dart a))
  rim : ∀ a, Slot D.filling.2 a → P70.sideColor M (D.dart a) = D.blue

theorem color_turn (a : TutteSide M) :
    P70.sideColor M (tutteNext M (tutteFlip M a)) = P70.sideColor M a := by
  have h := (P84.side_col M).1 (tutteFlip M a)
  rw [P70.tutteFlip_involutive] at h
  exact h.symm

theorem Placed.uncrossed {D : EmbeddedDisk M} (h : Placed D) {a : DiskDart D.filling.2}
    (ha : ¬ diskCrossed D.filling.2 a) :
    P70.sideColor M (D.dart (diskFlip _ a)) = P70.sideColor M (D.dart a) := by
  rw [h.flip]
  exact (not_ne_iff.mp (fun hn => ha ((h.cross a).2
    ((P70.sideColor_flip M _).1 hn)))).symm

theorem boundary_const {T : Filling} {s : DiskDart T.2 → Bool} (ht : Turn T s)
    (hf : ∀ a, Slot T.2 a → s (diskFlip T.2 a) = s a) :
    ∀ i a b, boundaryDart T.2 i = some a → boundaryDart T.2 0 = some b → s a = s b := by
  intro i
  induction i with
  | zero => intro a b ha hb; rw [ha] at hb; cases hb; rfl
  | succ i ih =>
    intro a b ha hb
    obtain ⟨c, hc⟩ := bd_exists T.2 (pos_of_dart a) i
    have he := (bd_next T.2 hc).symm.trans ha
    rw [← Option.some.inj he, ht.next, hf c ⟨i, hc⟩]
    exact ih c b hc hb

theorem Placed.boundary_color {D : EmbeddedDisk M} (h : Placed D)
    {a b : DiskDart D.filling.2} (ha : Slot D.filling.2 a) (hb : Slot D.filling.2 b) :
    P70.sideColor M (D.dart a) = P70.sideColor M (D.dart b) :=
  (h.rim a ha).trans (h.rim b hb).symm

theorem origin_anchor (d : TutteSide M) (b : Bool) (h : P70.sideColor M d = b) :
    ∃ t : ST1.Flag n, ST1.flagInclusion M.1.val t
      (ST1.triangleCorner (if b then 0 else 2)) = sideOrigin M d := by
  cases d with
  | inl t =>
    refine ⟨t, ?_⟩
    rw [← h]
    dsimp only [P70.sideColor, sideOrigin]
    split_ifs <;> simp_all
  | inr q =>
    refine ⟨seam M (triangleFlag M q), ?_⟩
    rw [← h]
    dsimp only [P70.sideColor, sideOrigin]
    split_ifs <;> simp_all

theorem Placed.reroot {D : EmbeddedDisk M} (h : Placed D)
    {E : Filling} {i : ℕ} {r} (hr : IsReroot E D.filling i r) : Placed (atRoot D E r) := by
  refine ⟨?_, ?_, h.vertex.reroot hr, h.color.reroot hr, ?_⟩
  · intro a
    change DiskDart E.2 at a
    change D.dart (r (diskFlip E.2 a)) = tutteFlip M (D.dart (r a))
    rw [hr.2.1, h.flip]
  · intro a
    exact (hr.2.2.2.1 a).trans (h.cross (r a))
  · intro a ha
    change DiskDart E.2 at a
    change Slot E.2 a at ha
    obtain ⟨j, hj, hb⟩ := ha.lt
    apply h.rim (r a)
    refine ⟨(j+i)%D.filling.1, ?_⟩
    have hh := hr.2.2.2.2 j hj
    rw [hb] at hh
    exact hh.symm

section cap
variable {D : Filling} {J : JoinedDisk D.1 D.2} {β : Type*}
variable (s : TutteSide (mp J) → β)

theorem cap_link (h : J.Exact)
    (hs : ∀ a, s (tutteNext (mp J) (tutteFlip (mp J) a)) = s a)
    {x : TutteSide (mp J)} {i : Fin (D.1+0)} (hx : J.darts x = .inr (i,true)) :
    ∃ d, boundaryDart D.2 (i.val+1) = some d ∧ s (J.interior.dart d) = s x := by
  have hf : J.darts (tutteFlip (mp J) x) = .inr (cyclicNext i,false) := by
    rw [h.2.1, hx]; rfl
  obtain ⟨d, hd, he⟩ := P490.ring_base h hf
  refine ⟨d, ?_, ?_⟩
  · rw [← hd, ← P160.boundary_mod]; rfl
  · change s (J.darts.symm (.inl (.inl d))) = s x
    rw [← he, Equiv.symm_apply_apply, hs]

theorem cap_turn (h : J.Exact)
    (hs : ∀ a, s (tutteNext (mp J) (tutteFlip (mp J) a)) = s a) :
    Turn D (fun a => s (J.interior.dart a)) := by
  intro a
  obtain ⟨x, hx⟩ := J.darts.surjective (.inl (.inl a))
  have hy : J.darts (tutteFlip (mp J) x) = .inl (.inl (diskFlip D.2 a)) := by
    rw [h.2.1, hx]; rfl
  have he : J.interior.dart a = x := by change J.darts.symm _ = x; rw [← hx]; simp
  change s (J.interior.dart (diskNext D.2 (diskFlip D.2 a))) = s (J.interior.dart a)
  dsimp only [JoinedDisk.interior] at he ⊢
  rw [he, ← hs x]
  rcases darts_next h hy with ⟨i, hi, hn⟩ | ⟨_, hn⟩
  · obtain ⟨d, hd, he⟩ := cap_link s h hs hn
    rw [← he]
    have heq := (bd_next D.2 hi).symm.trans hd
    rw [Option.some.inj heq]
    rfl
  · change s (J.darts.symm _) = _
    rw [← hn, Equiv.symm_apply_apply]

theorem cap_placed (h : J.Exact) : Placed J.interior := by
  have hf : ∀ a, J.interior.dart (diskFlip D.2 a) = tutteFlip (mp J) (J.interior.dart a) := by
    intro a
    apply J.darts.injective
    rw [h.2.1]
    simp only [JoinedDisk.interior, Equiv.apply_symm_apply]
    rfl
  have hc : ∀ a, diskCrossed D.2 a ↔ ∃ t, J.interior.dart a = .inl t := by
    intro a
    simpa only [JoinedDisk.interior, Equiv.apply_symm_apply, ringCrossed] using
      (h.2.2.2.1 (J.interior.dart a)).symm
  have hcolor := cap_turn (P70.sideColor (mp J)) h color_turn
  refine ⟨hf, hc, cap_turn (sideOrigin (mp J)) h (origin_turn _), hcolor, ?_⟩
  have heq : ∀ a, Slot D.2 a →
      P70.sideColor (mp J) (J.interior.dart (diskFlip D.2 a)) =
        P70.sideColor (mp J) (J.interior.dart a) := by
    intro a ha
    rw [hf]
    exact (not_ne_iff.mp (fun hn => ha.uncrossed ((hc a).2
      ((P70.sideColor_flip _ _).1 hn)))).symm
  obtain ⟨i, hi, ha⟩ := h.2.2.2.2
  obtain ⟨b, hb, hblue⟩ := cap_link (P70.sideColor (mp J)) h color_turn ha
  have hp := pos_of_dart b
  obtain ⟨r, hr⟩ := bd_exists D.2 hp 0
  have hb' := boundary_const hcolor heq _ b r hb hr
  intro a hslot
  obtain ⟨m, hm⟩ := hslot
  have hh := boundary_const hcolor heq _ a r hm hr
  change P70.sideColor (mp J) (J.interior.dart a) = true
  rw [hh, ← hb', hblue]
  simp [P70.sideColor, h.1]
end cap

end CriticalFK.P656
