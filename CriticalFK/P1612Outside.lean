import CriticalFK.P1612Ring
import CriticalFK.P1612Codes

/-! P1612: two samples whose rings are glued from the same pieces, except for one disk, agree outside of it. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490 P1158

/-- Colours agree outside, since they agree at the start and the map is connected. -/
theorem colors {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {D F : Filling}
    {ι : DiskDart D.2 → TutteSide M} {ι' : DiskDart F.2 → TutteSide M'} {ρ}
    (h : Tw D F (tutteFlip M) (tutteNext M) (P84.linkSide M) (tutteFlip M') (tutteNext M') (P84.linkSide M') ι ι' ρ)
    (hc : P84.Conn (tutteFlip M) (tutteNext M)) (hp : 0 < D.1) (hF : F.1 = D.1)
    (hf : ∀ a, ι (diskFlip D.2 a) = tutteFlip M (ι a))
    (hn : ∀ a, ¬ Slot D.2 a → ι (diskNext D.2 a) = tutteNext M (ι a))
    (rim : ∀ a b, Slot D.2 a → Slot D.2 b → P70.sideColor M (ι a) = P70.sideColor M (ι b))
    (rim' : ∀ a b, Slot F.2 a → Slot F.2 b → P70.sideColor M' (ι' a) = P70.sideColor M' (ι' b))
    {s s'} (hs : ρ s s') (h0 : P70.sideColor M s = P70.sideColor M' s') :
    ∀ a a', ρ a a' → P70.sideColor M a = P70.sideColor M' a' := by
  have col := P84.side_col M
  have col' := P84.side_col M'
  have fl : ∀ {a a'}, ρ a a' → (P70.sideColor M (tutteFlip M a) = P70.sideColor M' (tutteFlip M' a') ↔
      P70.sideColor M a = P70.sideColor M' a') := by
    intro a a' ha
    have h3 := (col.2 a).symm.trans ((h.cross _ _ ha).trans (col'.2 a'))
    revert h3
    cases P70.sideColor M a <;> cases P70.sideColor M (tutteFlip M a) <;> cases P70.sideColor M' a' <;>
      cases P70.sideColor M' (tutteFlip M' a') <;> simp
  have nx : ∀ {a a'}, ρ a a' → (P70.sideColor M (tutteNext M a) = P70.sideColor M' (tutteNext M' a') ↔
      P70.sideColor M a = P70.sideColor M' a') := by
    intro a a' ha
    rw [← col.1, ← col'.1]; exact fl ha
  have rg : ∀ a, tutteFlip M a ∈ range ι ↔ a ∈ range ι := by
    have key : ∀ a, a ∈ range ι → tutteFlip M a ∈ range ι := by
      rintro _ ⟨b, rfl⟩; exact ⟨_, hf b⟩
    exact fun a => ⟨fun ha => by simpa only [P70.tutteFlip_involutive M a] using key _ ha, key a⟩
  have uniq : ∀ {a a' b'}, ρ a a' → ρ a b' → a' = b' := fun h1 h2 => (h.one _ _ _ _ h1 h2).1 rfl
  -- a related dart of a rim is on the rim
  have slot : ∀ {b a'}, ρ (ι b) a' → ∃ i b', boundaryDart D.2 i = some b ∧ boundaryDart F.2 i = some b' ∧ a' = ι' b' := by
    intro b a' hb
    obtain ⟨i, hi⟩ : Slot D.2 b := by_contra fun hx => (h.left _).1 ⟨a', hb⟩ ⟨b, rfl, hx⟩
    obtain ⟨b', hb'⟩ := bd_exists F.2 (by rw [hF]; exact hp) i
    exact ⟨i, b', hi, hb', uniq hb (h.slots i b b' hi hb')⟩
  obtain ⟨d, hd⟩ := bd_exists D.2 hp 0
  obtain ⟨d', hd'⟩ := bd_exists F.2 (by rw [hF]; exact hp) 0
  have rims : ∀ {b a'}, ρ (ι b) a' → (P70.sideColor M (ι b) = P70.sideColor M' a' ↔
      P70.sideColor M (ι d) = P70.sideColor M' (ι' d')) := by
    intro b a' hb
    obtain ⟨i, b', h1, h2, rfl⟩ := slot hb
    rw [rim b d ⟨i, h1⟩ ⟨0, hd⟩, rim' b' d' ⟨i, h2⟩ ⟨0, hd'⟩]
  have inner : ∀ {a}, (¬ ∃ a', ρ a a') → ¬ ∃ a', ρ (tutteNext M a) a' := by
    intro a ha
    rw [h.left, not_not] at ha ⊢
    obtain ⟨b, rfl, hb⟩ := ha
    exact ⟨_, hn b hb, fun hx => hb (slot_of_next hx)⟩
  by_cases hA : P70.sideColor M (ι d) = P70.sideColor M' (ι' d')
  · let T : TutteSide M → Prop := fun a => ∀ a', ρ a a' → P70.sideColor M a = P70.sideColor M' a'
    have on : ∀ a ∈ range ι, T a := by
      rintro _ ⟨b, rfl⟩ a' hb; exact (rims hb).2 hA
    have rel : ∀ {a a'}, ρ a a' → (T a ↔ P70.sideColor M a = P70.sideColor M' a') := fun ha =>
      ⟨fun hT => hT _ ha, fun he b' hb => uniq ha hb ▸ he⟩
    have inv : P84.Inv2 (tutteFlip M) (tutteNext M) T := by
      intro a
      constructor
      · by_cases ha : a ∈ range ι
        · exact iff_of_true (on _ ((rg a).2 ha)) (on _ ha)
        · obtain ⟨a', ha'⟩ := (h.left a).2 fun ⟨b, hb, _⟩ => ha ⟨b, hb⟩
          rw [rel ha', rel (h.flip _ _ ha' ha)]; exact fl ha'
      · by_cases ha : ∃ a', ρ a a'
        · obtain ⟨a', ha'⟩ := ha
          rw [rel ha', rel (h.next _ _ ha')]; exact nx ha'
        · exact iff_of_true (fun a' h1 => absurd ⟨a', h1⟩ (inner ha)) fun a' h1 => absurd ⟨a', h1⟩ ha
    intro a a' ha
    exact ((hc s a T inv).1 ((rel hs).2 h0)) a' ha
  · let T : TutteSide M → Prop := fun a => ∃ a', ρ a a' ∧ P70.sideColor M a = P70.sideColor M' a'
    have on : ∀ a ∈ range ι, ¬ T a := by
      rintro _ ⟨b, rfl⟩ ⟨a', hb, he⟩; exact hA ((rims hb).1 he)
    have rel : ∀ {a a'}, ρ a a' → (T a ↔ P70.sideColor M a = P70.sideColor M' a') := fun ha =>
      ⟨fun ⟨b', hb, he⟩ => uniq hb ha ▸ he, fun he => ⟨_, ha, he⟩⟩
    have inv : P84.Inv2 (tutteFlip M) (tutteNext M) T := by
      intro a
      constructor
      · by_cases ha : a ∈ range ι
        · exact iff_of_false (on _ ((rg a).2 ha)) (on _ ha)
        · obtain ⟨a', ha'⟩ := (h.left a).2 fun ⟨b, hb, _⟩ => ha ⟨b, hb⟩
          rw [rel ha', rel (h.flip _ _ ha' ha)]; exact fl ha'
      · by_cases ha : ∃ a', ρ a a'
        · obtain ⟨a', ha'⟩ := ha
          rw [rel ha', rel (h.next _ _ ha')]; exact nx ha'
        · exact iff_of_false (fun ⟨a', h1, _⟩ => inner ha ⟨a', h1⟩) fun ⟨a', h1, _⟩ => ha ⟨a', h1⟩
    exact absurd ((hc s (ι d) T inv).1 ((rel hs).2 h0)) (on _ ⟨d, rfl⟩)

theorem conn (M : PalmSample) : P84.Conn (tutteFlip (ST1.representative M.2.1.1.1)) (tutteNext (ST1.representative M.2.1.1.1)) :=
  (P84.side_facts P70.U3_tutte_of M.2.1.1.1).conn

variable {x x' : PalmSample} {k l : ℕ} {w : RingWord k l} {A A' : Disk k} {B B' : Disk l}

/-- The refilled disk. -/
def newDisk (e' : Sd x' ≃ RingDart A' B') (s : Bool) {F : Filling}
    (j' : DiskDart F.2 → DiskDart (codeDisk ⟨(k,l),w,A',B'⟩ s).2) (b : Bool) : ED x' :=
  ⟨F, fun a => e'.symm (sideDart ⟨(k,l),w,A',B'⟩ s (j' a)), x'.2.2, b⟩

theorem outside_of {e : Sd x ≃ RingDart A B} {e' : Sd x' ≃ RingDart A' B'}
    (H : CutDarts ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 ⟨(k,l),w,A,B⟩ e)
    (H' : CutDarts ⟨⟨ST4.size x'.1,x'.2.1.1⟩,(markedLoop x').loop,false⟩ x'.2.2 ⟨(k,l),w,A',B'⟩ e')
    (s : Bool) {D : ED x} (hD : P659.Located D) (iD : Function.Injective D.dart) (hp : 0 < D.filling.1) {F : Filling}
    {j j' ρ'} (h : DT D.filling F (codeDisk ⟨(k,l),w,A,B⟩ s) (codeDisk ⟨(k,l),w,A',B'⟩ s) j j' ρ')
    (hF : F.1 = D.filling.1) (hj : ∀ b, e.symm (sideDart ⟨(k,l),w,A,B⟩ s (j b)) = D.dart b) {R}
    (t : Tw D.filling F (ringFlip A B) (ringNext w A B) (ringCrossed A B) (ringFlip A' B') (ringNext w A' B')
      (ringCrossed A' B') (fun b => sideDart ⟨(k,l),w,A,B⟩ s (j b)) (fun b => sideDart ⟨(k,l),w,A',B'⟩ s (j' b)) R)
    (hR : ∀ y, R (.inr y) (.inr y)) :
    Outside x x' D (newDisk e' s j' D.blue) (fun a a' => R (e a) (e' a')) := by
  obtain ⟨hb, hkl, -, -, hf, hn, hc, i, hi, h0⟩ := H
  obtain ⟨hb', -, -, -, hf', hn', hc', i', hi', h0'⟩ := H'
  obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
  have sd := (P659.ringSides_of_cut (c := ⟨(k,l),w,A',B'⟩) e' hkl hb' hf' hn' hc' h0').located s
  have T := t.map e.symm e'.symm (gl := tutteFlip _) (mx := tutteNext _) (dr := P84.linkSide _)
    (gl' := tutteFlip _) (mx' := tutteNext _) (dr' := P84.linkSide _)
    (fun a => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply])
    (fun a => by rw [Equiv.symm_apply_eq, hn, e.apply_symm_apply])
    (fun a => by rw [P84.linkSide, hc, e.apply_symm_apply])
    (fun a => by rw [Equiv.symm_apply_eq, hf', e'.apply_symm_apply])
    (fun a => by rw [Equiv.symm_apply_eq, hn', e'.apply_symm_apply])
    (fun a => by rw [P84.linkSide, hc', e'.apply_symm_apply])
  simp only [hj, Equiv.symm_symm] at T
  let N : ED x' := newDisk (w := w) e' s j' D.blue
  -- the new disk is a piece of the side
  have nf : ∀ a, N.dart (diskFlip F.2 a) = tutteFlip _ (N.dart a) := fun a => by
    have h1 := sd.flip (j' a)
    have h2 := h.sub'.flip a
    exact (congrArg (fun q => e'.symm (sideDart ⟨(k,l),w,A',B'⟩ s q)) h2).trans h1
  have nc : ∀ a, diskCrossed F.2 a ↔ ∃ u, N.dart a = .inl u := fun a =>
    (h.sub'.cross a).trans (sd.cross (j' a))
  have nn : ∀ a, ¬ Slot F.2 a → N.dart (diskNext F.2 a) = tutteNext _ (N.dart a) := fun a ha => by
    obtain ⟨h1, h2⟩ := h.sub'.next a ha
    exact (congrArg (fun q => e'.symm (sideDart ⟨(k,l),w,A',B'⟩ s q)) h1).trans (sd.next (j' a) h2)
  have nv : Turn F (fun a => sideOrigin _ (N.dart a)) := h.turn _ sd.vertex
  have nk : Turn F (fun a => P70.sideColor _ (N.dart a)) := h.turn _ sd.color
  have flat : ∀ a, Slot F.2 a → P70.sideColor _ (N.dart (diskFlip F.2 a)) = P70.sideColor _ (N.dart a) := by
    intro a ha
    rw [nf]
    exact (not_ne_iff.1 fun hx => ha.uncrossed ((nc a).2 ((P70.sideColor_flip _ _).1 hx))).symm
  obtain ⟨d', hd'⟩ := bd_exists F.2 (by rw [hF]; exact hp) 0
  have rim' : ∀ a b, Slot F.2 a → Slot F.2 b → P70.sideColor _ (N.dart a) = P70.sideColor _ (N.dart b) := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact (P656.boundary_const nk flat m a d' hm hd').trans (P656.boundary_const nk flat n b d' hn hd').symm
  have start : R (e (.inl x.2.2)) (e' (.inl x'.2.2)) := by rw [h0, h0']; exact hR _
  have cl := colors T (conn x) hp hF hD.flip hD.next (fun a b ha hb => (hD.rim a ha).trans (hD.rim b hb).symm)
    rim' start (by change (!x.2.2.2) = !x'.2.2.2; rw [hb, hb'])
  refine ⟨hb, hb', hp, hF, rfl, iD, ?_, hD, ⟨⟨nf, nc, nv, nk, ?_⟩, nn⟩, ?_, ?_, T.one, T.next, T.flip, T.cross, cl,
    T.slots, start⟩
  · intro a b hab
    have h1 := e'.symm.injective hab
    refine h.sub'.inj ?_
    cases s
    · exact Sum.inl_injective (Sum.inl_injective h1)
    · exact Sum.inr_injective (Sum.inl_injective h1)
  · rintro a ⟨m, hm⟩
    obtain ⟨c, hc⟩ := bd_exists D.filling.2 hp m
    rw [← hD.rim c ⟨m, hc⟩]
    exact (cl _ _ (T.slots m c a hc hm)).symm
  · exact T.left
  · exact T.right

end CriticalFK.P1612
