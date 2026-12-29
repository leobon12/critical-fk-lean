import CriticalFK.P491Flags

/-! Incidence and cell estimates for the pieces of a finite exploration. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma attach_crossed {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) :
    (∀ a, S03.diskCrossed D.2 (C.dart a) ↔ S03.diskCrossed C.filling.2 a) ∧
    (∀ a, S03.diskCrossed D.2 (E.dart a) ↔ S03.diskCrossed E.filling.2 a) := by
  cases s with
  | bridge side k =>
    cases side <;> obtain ⟨_, E₀, r, e, hr, _, hj, hC, hE⟩ := h
    · constructor
      · intro a
        rw [hC]
        exact (hj.2.2.1 _).symm
      · intro a
        rw [hE]
        exact (hj.2.2.1 _).symm.trans (hr.2.2.2.1 a).symm
    · constructor
      · intro a
        rw [hC]
        exact (hj.2.2.1 _).symm
      · intro a
        rw [hE]
        exact (hj.2.2.1 _).symm.trans (hr.2.2.2.1 a).symm
  | face side runs =>
    obtain ⟨_, _, E₀, r, e, hr, _, hj, hC, hE⟩ := h
    constructor
    · intro a
      rw [hC]
      exact (hj.2.2.1 _).symm
    · intro a
      rw [hE]
      exact (hj.2.2.1 _).symm.trans (hr.2.2.2.1 a).symm

lemma run_crossed {D : S08.Filling} {E : Piece D} {b w l}
    (h : Run D E b w l) :
    (∀ a, S03.diskCrossed D.2 (E.dart a) ↔ S03.diskCrossed E.filling.2 a) →
    ∀ P ∈ l, ∀ a, S03.diskCrossed D.2 (P.dart a) ↔ S03.diskCrossed P.filling.2 a := by
  induction h with
  | stop E b h =>
    intro hE P hP
    obtain rfl := List.mem_singleton.mp hP
    exact hE
  | step E b c s w l C R hE hc hC hA hR ih =>
    intro hE P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · intro a
      exact (hE (C.dart a)).trans ((attach_crossed hA).1 a)
    · exact ih (fun a => (hE (R.dart a)).trans ((attach_crossed hA).2 a)) P hP

lemma explores_crossed {x : FDisk} {b w l} (h : Explores x b w l)
    {P : Piece x.1} (hP : P ∈ l) (a : S03.DiskDart P.filling.2) :
    S03.diskCrossed x.1.2 (P.dart a) ↔ S03.diskCrossed P.filling.2 a :=
  run_crossed h.2.2.1 (fun _ => Iff.rfl) P hP a

lemma inverse_flag_iff {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2)
    (hJ : J.Exact) (a : S03.DiskDart D.2) :
    (∃ t, J.darts.symm (.inl (.inl a)) = .inl t) ↔ S03.diskCrossed D.2 a := by
  simpa only [Equiv.apply_symm_apply, S03.ringCrossed] using
    hJ.2.2.2.1 (J.darts.symm (.inl (.inl a)))

lemma cell_match {D : S08.Filling} {P : Piece D}
    (hP : ∀ a, S03.diskCrossed D.2 (P.dart a) ↔ S03.diskCrossed P.filling.2 a)
    (H : Frame D) (F : Frame P.filling) (a : S03.DiskDart P.filling.2)
    {z : Cap H.cap} (hz : z ∈ dartCell H.cap (P.dart a)) :
    (∃ t t' p, SameFlag H.cap P F.cap t t' ∧
      z = spot H.cap t' (samePoint t t' p) ∧ spot F.cap t p ∈ dartCell F.cap a) ∨
      z = origin H.cap (P.dart a) := by
  cases he : H.cap.darts.symm (.inl (.inl (P.dart a))) with
  | inl t' =>
    have hc := (hP a).1 ((inverse_flag_iff H.cap H.exact _).1 ⟨t', he⟩)
    obtain ⟨t, ht⟩ := (inverse_flag_iff F.cap F.exact a).2 hc
    have ht' : H.cap.darts (.inl t') = .inl (.inl (P.dart a)) :=
      ((Equiv.symm_apply_eq H.cap.darts).1 he).symm
    have ht : F.cap.darts (.inl t) = .inl (.inl a) :=
      ((Equiv.symm_apply_eq F.cap.darts).1 ht).symm
    simp only [dartCell, he] at hz
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := samePoint_surj t t' p
    exact Or.inl ⟨t, t', q, ⟨a, ht, ht'⟩, rfl, flag_cell _ ht q⟩
  | inr q =>
    right
    simpa only [dartCell, origin, he, mem_singleton_iff] using hz

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma child_cells_agree (hL : Level T ω L) (F : ChildFrames L)
    (H : ∀ n, Frame (L.x n).1)
    (hH : ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)))
    {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      ∀ a, ∀ z ∈ (H n).place '' dartCell (H n).cap (P.dart a),
        ∃ u ∈ (F n _ P h hp).place '' dartCell (F n _ P h hp).cap a,
          dist (plane z) (T.map ω j (plane u)) < ε := by
  filter_upwards [hH j hj ε hε] with n hn P h hp a z hz
  obtain ⟨z, hz, rfl⟩ := hz
  have hP := explores_crossed (hL.2.1 n) (List.mem_of_getElem? h)
  rcases cell_match hP (H n) (F n _ P h hp) a hz with
    ⟨t, t', p, htt, rfl, hcell⟩ | rfl
  · exact ⟨_, ⟨_, hcell, rfl⟩, (hn P h hp).1 t t' htt p⟩
  · exact ⟨_, ⟨_, origin_cell _ _, rfl⟩, (hn P h hp).2 a⟩

end CriticalFK.P491
