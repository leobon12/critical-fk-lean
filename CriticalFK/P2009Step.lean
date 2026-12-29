import CriticalFK.P1999Label
import CriticalFK.P1487Step
import CriticalFK.P1616Point
import CriticalFK.P489Only

/-! P2009: one drawn step read in the disk alone. The parts of a step are pieces of the disk (`S48.Attach`), so they do not depend
on the sphere in which the step is drawn; a part which is a point lies at a corner which is known in the disk (`markC`, `markE`).
Darts with one corner in the sphere are darts at one vertex of the disk (`Faith`); this is inherited by both parts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open I01 S03 S08 P490 P506

/-- The dart at the corner of the detached part if that is a point. -/
def markC (F : S08.Filling) (hp : 0 < F.1) : F14.Step → DiskDart F.2
  | .bridge .left _ => diskFlip F.2 (P489.slot F.2 hp 0)
  | .bridge .right _ => P489.slot F.2 hp 0
  | .face _ _ => diskNext F.2 (diskNext F.2 (diskFlip F.2 (P489.slot F.2 hp 0)))

/-- The dart at the corner of the next polygon if that is a point. -/
def markE (F : S08.Filling) (hp : 0 < F.1) : F14.Step → DiskDart F.2
  | .bridge .left _ => P489.slot F.2 hp 0
  | .bridge .right _ => diskFlip F.2 (P489.slot F.2 hp 0)
  | .face _ _ => P489.slot F.2 hp 0

variable {n : ℕ+} {M : ST1.Decorated n}

/-- Darts which start at one point of the sphere start at one vertex of the disk. -/
def Faith (T : EmbeddedDisk M) : Prop :=
  ∀ a b, sideOrigin M (T.dart a) = sideOrigin M (T.dart b) → diskVertex T.filling.2 a = diskVertex T.filling.2 b

theorem join_label {T : EmbeddedDisk M} {α β : Type} (hT : Faith T) {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart T.filling.2} (h : S48.IsJoin T.filling flip next crossed root e) (v : α → β)
    (hv : ∀ a, v (next (flip a)) = v a) {a b : α}
    (hab : sideOrigin M (T.dart (e a)) = sideOrigin M (T.dart (e b))) : v a = v b := by
  have := P487.vertex_factor T.filling.2 (fun a => v (e.symm a)) (fun a => by
    obtain ⟨y, rfl⟩ := e.surjective a
    rw [← h.1, ← h.2.1, e.symm_apply_apply, e.symm_apply_apply, hv]) (hT _ _ hab)
  simpa only [e.symm_apply_apply] using this

/-- A step in the sphere is a step of the disk. -/
structure StepData (T : EmbeddedDisk M) (g : F14.Step) (C E : EmbeddedDisk M) (κ : DiskDart C.filling.2 → DiskDart T.filling.2)
    (l : DiskDart E.filling.2 → DiskDart T.filling.2) : Prop where
  child : ∀ a, C.dart a = T.dart (κ a)
  next : ∀ a, E.dart a = T.dart (l a)
  attach : S48.Attach T.filling g ⟨C.filling, κ⟩ ⟨E.filling, l⟩
  pointC : C.filling.1 = 0 → ∀ hp, C.point = sideOrigin M (T.dart (markC T.filling hp g))
  pointE : E.filling.1 = 0 → ∀ hp, E.point = sideOrigin M (T.dart (markE T.filling hp g))
  blueE : E.blue = T.blue
  blueC : C.blue = match g with | .bridge _ _ => T.blue | .face _ _ => !T.blue
  faithC : Faith T → Faith C
  faithE : Faith T → Faith E

theorem root_slot {T : S08.Filling} {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart T.2} (h : S48.IsJoin T flip next crossed root e) (hp : 0 < T.1) : P489.slot T.2 hp 0 = e root :=
  P489.slot_of hp (h.2.2.2 0 hp)

theorem reroot_refl' (E : S08.Filling) : S48.IsReroot E E 0 (Equiv.refl _) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by simp [Nat.mod_eq_of_lt hm]⟩

/-- The rerooting of a polygon, also of a point. -/
theorem reroot_data {D E : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot D E i) :
    ∃ r : DiskDart E.filling.2 ≃ DiskDart D.filling.2, S48.IsReroot E.filling D.filling i r ∧ (∀ a, E.dart a = D.dart (r a)) ∧
      E.blue = D.blue ∧ (E.filling.1 = 0 → E.point = D.point ∧ D.filling.1 = 0) ∧ (Faith D → Faith E) := by
  by_cases h0 : D.filling.1 = 0
  · have he := h.2.2.2
    rw [ite_eq_left h0] at he
    subst he
    refine ⟨Equiv.refl _, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by omega⟩, fun _ => rfl, rfl, fun _ => ⟨rfl, h0⟩, id⟩
  · obtain ⟨r, hr, hd⟩ := P1284.embedded_reroot_isReroot h h0
    refine ⟨r, hr, hd, h.2.2.1, fun hz => absurd (h.1.symm.trans hz) h0, fun hF a b hab => ?_⟩
    rw [hd, hd] at hab
    have h1 := hF _ _ hab
    have := P487.vertex_factor D.filling.2 (fun a => diskVertex E.filling.2 (r.symm a)) (fun a => by
      obtain ⟨y, rfl⟩ := r.surjective a
      rw [← hr.2.1, ← hr.2.2.1, r.symm_apply_apply, r.symm_apply_apply, P487.vertex_step]) h1
    simpa only [r.symm_apply_apply] using this

theorem bridge_data {T D E : EmbeddedDisk M} (hT : DiskGeometry T) (h : EmbeddedBridge T.rootState D E) :
    ∃ e : BridgeDart D.filling.2 E.filling.2 ≃ DiskDart T.filling.2,
      S48.IsJoin T.filling (bridgeFlip D.filling.2 E.filling.2) (bridgeNext D.filling.2 E.filling.2)
        (bridgeCrossed D.filling.2 E.filling.2) (.inr false) e ∧ D.filling.1 + E.filling.1 + 2 = T.filling.1 ∧
      (∀ a, D.dart a = T.dart (e (.inl (.inl a)))) ∧ (∀ a, E.dart a = T.dart (e (.inl (.inr a)))) ∧ D.blue = T.blue ∧ E.blue = T.blue ∧
      (D.filling.1 = 0 → ∀ hp, D.point = sideOrigin M (T.dart (diskFlip T.filling.2 (P489.slot T.filling.2 hp 0)))) ∧
      (E.filling.1 = 0 → ∀ hp, E.point = sideOrigin M (T.dart (P489.slot T.filling.2 hp 0))) ∧
      (Faith T → Faith D ∧ Faith E) := by
  obtain ⟨e, hj, hd, he, hb1, hb2, hdp, hep⟩ := h
  have hj' := P1284.active_join (T := T) hT.injective hj
  refine ⟨e, hj', P1487.bridge_per hj', hd, he, hb1, hb2, fun hz hp => ?_, fun hz hp => ?_, fun hF => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · rw [root_slot hj' hp, ← hj'.1]; exact hdp hz
  · rw [root_slot hj' hp]; exact hep hz
  · rw [hd, hd] at hab
    exact Sum.inl.inj (join_label hF hj' (P487.bLabel D.filling.2 E.filling.2) P487.bLabel_turn hab)
  · rw [he, he] at hab
    exact Sum.inr.inj (join_label hF hj' (P487.bLabel D.filling.2 E.filling.2) P487.bLabel_turn hab)

theorem fin_loop {m : ℕ} {β : Type*} (f : Fin m → β) (h : ∀ i, f (cyclicPrev i) = f i) (i j : Fin m) : f i = f j := by
  have key : ∀ (k : ℕ) (hk : k < m), f ⟨k, hk⟩ = f ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← h ⟨k+1, hk⟩]
      congr 1
      apply Fin.ext
      change (k + 1 + m - 1) % m = k
      rw [show k + 1 + m - 1 = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact (key i i.isLt).trans (key j j.isLt).symm

theorem face_data {T C E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (hp2 : 2 ≤ T.filling.1)
    (h : EmbeddedFaceModel T C E s runs) :
    0 < runs.length ∧ C.filling.1 = runs.sum ∧ E.filling.1 + 2 = T.filling.1 + runs.length ∧
    ∃ e : FaceDart C.filling.2 E.filling.2 (runWord s runs).length ≃ DiskDart T.filling.2,
      S48.IsJoin T.filling (faceFlip C.filling.2 E.filling.2) (faceNext C.filling.2 E.filling.2 (runWord s runs))
        (faceCrossed C.filling.2 E.filling.2) (.inl (.inr false)) e ∧
      (∀ a, C.dart a = T.dart (e (.inl (.inl (.inl a))))) ∧ (∀ a, E.dart a = T.dart (e (.inl (.inl (.inr a))))) ∧
      C.blue = !T.blue ∧ E.blue = T.blue ∧
      (C.filling.1 = 0 → ∀ hp, C.point = sideOrigin M (T.dart (markC T.filling hp (.face s runs)))) ∧
      (E.filling.1 = 0 → ∀ hp, E.point = sideOrigin M (T.dart (P489.slot T.filling.2 hp 0))) ∧
      (Faith T → Faith C ∧ Faith E) := by
  have hcut := (P1487.face_cut hT h).1
  obtain ⟨hk, hsum, hper, e, hj, hd, he, hb1, hb2, hep, i, t, ht, hdp⟩ := h
  have hj' := P1284.active_join (T := T) hT.injective hj
  have H := P490.run_RW C.filling.2 E.filling.2 s hk hsum.symm (by omega)
  have H' := P487.run_RW C.filling.2 E.filling.2 s hk hsum.symm (by omega)
  refine ⟨hk, hsum.symm, hper, e, hj', hd, he, hb1, hb2, fun hz hp => ?_, fun hz hp => ?_, fun hF => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
  · -- all links are outer ones
    have hw : ∀ j : Fin (runWord s runs).length, (runWord s runs)[j] = true := fun j => by
      by_contra hj
      have := P490.ct_lt (b := false) (i := j) (by simpa using hj)
      rw [H.inner, hz] at this; omega
    have hloop := fin_loop (fun j => sideOrigin M (T.dart (e (.inr (j, false))))) (fun j => by
      have h1 := hT.turn (e (.inr (j, false)))
      rw [← hj'.1, ← hj'.2.1] at h1
      rw [← h1]
      change _ = sideOrigin M (T.dart (e (faceNext _ _ _ (.inr (cyclicPrev j, true)))))
      rw [P490.next_ring, hw]; simp)
    have hm : markC T.filling hp (.face s runs) = e (.inr (⟨0, H.pos⟩, false)) := by
      change diskNext _ (diskNext _ (diskFlip _ (P489.slot _ hp 0))) = _
      obtain ⟨j, h1, h2, h3⟩ := H.next_flipRoot
      have hj0 : j = ⟨0, H.pos⟩ := by
        apply Fin.ext
        by_contra h0
        have := H.ct_pos (Nat.pos_of_ne_zero h0); omega
      rw [root_slot hj' hp, ← hj'.1, ← hj'.2.1]
      change diskNext _ (e (faceNext _ _ _ (.inl (.inr true)))) = _
      rw [h3, ← hj'.2.1, P490.next_ring, hw, hj0]; simp
    rw [hm, hloop _ (cyclicNext i)]
    rw [hw] at ht
    have hf : T.dart (e (.inr (cyclicNext i, false))) = tutteFlip M (.inl t) := by
      rw [← ht, ← hT.flip, ← hj'.1]; rfl
    have hcol : P70.sideColor M (.inl t) = E.blue := by
      have h0 := H.ct_pos (Nat.succ_pos i.val)
      have h2 := H.outer
      have h3 := P490.ct_mono (runWord s runs) true i.isLt
      obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 (by omega) (P490.ct (runWord s runs) true (i.val+1) - 1)
      have h1 := P490.link_inv' (fun y => P70.sideColor M (T.dart (e y))) H (fun y => by
        have := (P1284.geometry_placed hT).color (e y)
        rw [← hj'.1, ← hj'.2.1] at this; exact this) i ha
      rw [ht, ← he] at h1
      rw [h1]; exact P1284.geometry_rim hcut.gE ⟨_, ha⟩
    obtain ⟨a, ha, hac, hao⟩ := P1616.flag_origin M t C.blue
    rw [hf, hdp hz, ← hao]
    rcases ha with rfl | rfl
    · rw [hcol, hb2, hb1] at hac
      revert hac; cases T.blue <;> simp
    · rfl
  · rw [root_slot hj' hp]; exact hep hz
  · rw [hd, hd] at hab
    exact Option.some.inj (join_label hF hj' (P1999.iLabel C.filling.2 E.filling.2 (runWord s runs)) (P1999.iLabel_turn H) hab)
  · rw [he, he] at hab
    exact Option.some.inj (join_label hF hj' (P487.oLabel C.filling.2 E.filling.2 (runWord s runs)) (P487.oLabel_turn H') hab)

/-- **One drawn step is one step of the disk.** -/
theorem step_data {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (hp2 : 2 ≤ T.filling.1) (h : EmbeddedStep T g C E) :
    ∃ κ l, StepData T g C E κ l := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, h⟩ := h
    obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := bridge_data hT h
    exact ⟨_, _, h3, h4, ⟨hj.symm, E.filling, Equiv.refl _, e, reroot_refl' _, h2, h1, fun _ => rfl, fun _ => rfl⟩, h7, h8, h6, h5,
      fun h => (h9 h).1, fun h => (h9 h).2⟩
  · obtain ⟨hj, D, hr, h⟩ := h
    obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := bridge_data hT h
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := reroot_data hr
    refine ⟨fun a => e (.inl (.inr a)), fun a => e (.inl (.inl (r a))), h4, fun a => (r2 a).trans (h3 _),
      ⟨hj.symm, D.filling, r, e, ?_, h2, h1, fun _ => rfl, fun _ => rfl⟩, h8, fun hz hp => (r4 hz).1.trans (h7 (r4 hz).2 hp),
      r3.trans h5, h6, fun h => (h9 h).2, fun h => r5 (h9 h).1⟩
    change S48.IsReroot _ _ (D.filling.1 - 1) r
    rw [← hr.1]; exact r1
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨h1, h2, h3, e, h4, h5, h6, h7, h8, h9, h10, h11⟩ := face_data hT hp2 h
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := reroot_data hr
    refine ⟨fun a => e (.inl (.inl (.inl a))), fun a => e (.inl (.inl (.inr (r a)))), h5, fun a => (r2 a).trans (h6 _),
      ⟨h1, h2, D.filling, r, e, ?_, h3, h4, fun _ => rfl, fun _ => rfl⟩, h9, fun hz hp => (r4 hz).1.trans (h10 (r4 hz).2 hp),
      r3.trans h8, h7, fun h => (h11 h).1, fun h => r5 (h11 h).2⟩
    have : S48.newRoot D.filling.1 (.face s runs) = ringRoot s runs.length E.filling.1 := by
      rw [hr.1]; cases s <;> rfl
    rw [this]; exact r1

end CriticalFK.P2009
#print axioms CriticalFK.P2009.step_data
