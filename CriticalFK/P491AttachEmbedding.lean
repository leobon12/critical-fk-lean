import CriticalFK.P491DiskEmbedding

/-! Both pieces in a peeling step embed with their interior incidences. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S03 S48

lemma reroot_embedding {D E : S08.Filling} {i : ℕ}
    {r : DiskDart D.2 ≃ DiskDart E.2} (hr : IsReroot D E i r) :
    DiskEmbedding D E r :=
  ⟨r.injective, hr.2.1, hr.2.2.2.1, fun a _ => hr.2.2.1 a⟩

lemma embedding_join {D E : S08.Filling} {α : Type}
    {flip next : α → α} {cross : α → Prop} {root : α} {e : α ≃ DiskDart E.2}
    (he : IsJoin E flip next cross root e) (f : DiskDart D.2 → α)
    (hi : Function.Injective f) (hf : ∀ a, f (diskFlip D.2 a) = flip (f a))
    (hc : ∀ a, diskCrossed D.2 a ↔ cross (f a))
    (hn : ∀ a, InnerDart D.2 a → f (diskNext D.2 a) = next (f a)) :
    DiskEmbedding D E (e ∘ f) :=
  ⟨e.injective.comp hi, fun a => (congrArg e (hf a)).trans (he.1 _),
    fun a => (hc a).trans (he.2.2.1 _),
    fun a ha => (congrArg e (hn a ha)).trans (he.2.1 _)⟩

lemma bridge_left_embedding {D E B : S08.Filling}
    {e : I01.BridgeDart D.2 E.2 ≃ DiskDart B.2}
    (he : IsJoin B (I01.bridgeFlip D.2 E.2) (I01.bridgeNext D.2 E.2)
      (I01.bridgeCrossed D.2 E.2) (.inr false) e) :
    DiskEmbedding D B (fun a => e (.inl (.inl a))) := by
  apply embedding_join he (fun a => .inl (.inl a))
  · exact Sum.inl_injective.comp Sum.inl_injective
  · intro a; rfl
  · intro a; rfl
  · intro a ha
    simp only [I01.bridgeNext, ite_eq_right (inner_not_boundary ha _)]

lemma bridge_right_embedding {D E B : S08.Filling}
    {e : I01.BridgeDart D.2 E.2 ≃ DiskDart B.2}
    (he : IsJoin B (I01.bridgeFlip D.2 E.2) (I01.bridgeNext D.2 E.2)
      (I01.bridgeCrossed D.2 E.2) (.inr false) e) :
    DiskEmbedding E B (fun a => e (.inl (.inr a))) := by
  apply embedding_join he (fun a => .inl (.inr a))
  · exact Sum.inl_injective.comp Sum.inr_injective
  · intro a; rfl
  · intro a; rfl
  · intro a ha
    simp only [I01.bridgeNext, ite_eq_right (inner_not_boundary ha _)]

lemma face_base_not_left {p q : ℕ} {D : Disk p} {E : Disk q} {a : DiskDart D}
    (ha : InnerDart D a) (w : List Bool) (i : Fin w.length) :
    I01.faceBase D E w i ≠ some (.inl (.inl (.inl a))) := by
  intro he
  unfold I01.faceBase at he
  dsimp only at he
  split_ifs at he
  · cases he
  · obtain ⟨b, _, he⟩ := Option.map_eq_some_iff.mp he
    cases he
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp he
    obtain rfl := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj he))
    exact inner_not_boundary ha _ hb

lemma face_base_not_right {p q : ℕ} {D : Disk p} {E : Disk q} {a : DiskDart E}
    (ha : InnerDart E a) (w : List Bool) (i : Fin w.length) :
    I01.faceBase D E w i ≠ some (.inl (.inl (.inr a))) := by
  intro he
  unfold I01.faceBase at he
  dsimp only at he
  split_ifs at he
  · cases he
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp he
    obtain rfl := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he))
    exact inner_not_boundary ha _ hb
  · obtain ⟨b, _, he⟩ := Option.map_eq_some_iff.mp he
    cases he

lemma face_left_embedding {D E B : S08.Filling} {w : List Bool}
    {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
    (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
      (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e) :
    DiskEmbedding D B (fun a => e (.inl (.inl (.inl a)))) := by
  apply embedding_join he (fun a => .inl (.inl (.inl a)))
  · exact Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  · intro a; rfl
  · intro a; rfl
  · intro a ha
    have hn : ¬ ∃ i, I01.faceBase D.2 E.2 w i = some (.inl (.inl (.inl a))) :=
      fun ⟨i, hi⟩ => face_base_not_left ha w i hi
    simp only [I01.faceNext, dite_eq_right hn]

lemma face_right_embedding {D E B : S08.Filling} {w : List Bool}
    {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
    (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
      (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e) :
    DiskEmbedding E B (fun a => e (.inl (.inl (.inr a)))) := by
  apply embedding_join he (fun a => .inl (.inl (.inr a)))
  · exact Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
  · intro a; rfl
  · intro a; rfl
  · intro a ha
    have hn : ¬ ∃ i, I01.faceBase D.2 E.2 w i = some (.inl (.inl (.inr a))) :=
      fun ⟨i, hi⟩ => face_base_not_right ha w i hi
    simp only [I01.faceNext, dite_eq_right hn, ite_eq_right (inner_not_boundary ha _)]

lemma attach_embedding {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) : DiskEmbedding C.filling D C.dart ∧ DiskEmbedding E.filling D E.dart := by
  cases s with
  | bridge side j =>
    cases side <;> obtain ⟨_, E₀, r, e, hr, _, hj, hC, hE⟩ := h
    · rw [show C.dart = fun a => e (.inl (.inl a)) from funext hC,
        show E.dart = fun a => e (.inl (.inr (r a))) from funext hE]
      exact ⟨bridge_left_embedding hj, (reroot_embedding hr).comp (bridge_right_embedding hj)⟩
    · rw [show C.dart = fun a => e (.inl (.inr a)) from funext hC,
        show E.dart = fun a => e (.inl (.inl (r a))) from funext hE]
      exact ⟨bridge_right_embedding hj, (reroot_embedding hr).comp (bridge_left_embedding hj)⟩
  | face side runs =>
    obtain ⟨_, _, E₀, r, e, hr, _, hj, hC, hE⟩ := h
    rw [show C.dart = fun a => e (.inl (.inl (.inl a))) from funext hC,
      show E.dart = fun a => e (.inl (.inl (.inr (r a)))) from funext hE]
    exact ⟨face_left_embedding hj, (reroot_embedding hr).comp (face_right_embedding hj)⟩

lemma run_embedding {D : S08.Filling} {E : Piece D} {b w l} (hr : Run D E b w l) :
    DiskEmbedding E.filling D E.dart → ∀ P ∈ l, DiskEmbedding P.filling D P.dart := by
  induction hr with
  | stop E b h =>
    intro hE P hP
    obtain rfl := List.mem_singleton.mp hP
    exact hE
  | step E b c a w l C R hE hc hC hA hR ih =>
    intro hE P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact (attach_embedding hA).1.comp hE
    · exact ih ((attach_embedding hA).2.comp hE) P hP

lemma explores_embedding {x : FDisk} {b w l} (hx : Explores x b w l)
    {P : Piece x.1} (hP : P ∈ l) : DiskEmbedding P.filling x.1 P.dart :=
  run_embedding hx.2.2.1 ⟨Function.injective_id, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩ P hP

end CriticalFK.P491
