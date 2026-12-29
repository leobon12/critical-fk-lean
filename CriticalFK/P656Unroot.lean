import CriticalFK.P656EventPlaced

/-! P656: transfer an event from the active-rooted model to its original disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

variable {k : ℕ} {x : FiniteSample k}
variable {z : PeelState (ST1.representative x.1.1)} {E : Filling} {i : ℕ}
variable {r : DiskDart E.2 ≃ DiskDart z.disk.filling.2}

theorem active_unroot (hr : IsReroot E z.disk.filling i r)
    {α : Type} {f g : α → α} {c : α → Prop} {root : α} {e : α ≃ DiskDart E.2}
    (h : ActiveModel ⟨atRoot z.disk E r,z.frame⟩ f g c root e) :
    ActiveModel z f g c root (e.trans r) := by
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro a
    change r (e (f a))=diskFlip _ (r (e a))
    exact (congrArg r (h.1 a)).trans (hr.2.1 (e a))
  · intro a
    change r (e (g a))=diskNext _ (r (e a))
    exact (congrArg r (h.2.1 a)).trans (hr.2.2.1 (e a))
  · intro a
    exact (h.2.2.1 a).trans (hr.2.2.2.1 (e a))

theorem bridge_unroot (hr : IsReroot E z.disk.filling i r) {A B}
    (h : EmbeddedBridge ⟨atRoot z.disk E r,z.frame⟩ A B) : EmbeddedBridge z A B := by
  obtain ⟨e,he,hA,hB,ha,hb,ht,hu⟩ := h
  exact ⟨e.trans r,active_unroot hr he,hA,hB,ha,hb,ht,hu⟩

theorem face_unroot (hr : IsReroot E z.disk.filling i r) {s runs A B}
    (h : EmbeddedFace x ⟨atRoot z.disk E r,z.frame⟩ s runs A B) : EmbeddedFace x z s runs A B := by
  obtain ⟨hk,hs,hp,e,he,hA,hB,ha,hb,j,t,hjt,hd,ht⟩ := h
  refine ⟨hk,hs,?_,e.trans r,active_unroot hr he,hA,hB,ha,hb,j,t,hjt,hd,ht⟩
  change B.filling.1+2=E.1+runs.length at hp
  rwa [hr.1] at hp

theorem event_unroot (hz : z.Valid) (hr : IsReroot E z.disk.filling i r)
    {a : PeelEvent (ST1.representative x.1.1)}
    (h : IsPeelEvent x ⟨atRoot z.disk E r,z.frame⟩ a) : IsPeelEvent x z a := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨_,hZ,hs,hl,hm⟩ := h
  refine ⟨hz,hZ,hs,hl,?_⟩
  dsimp only at hm ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl,rfl,hj,hm,d,hd,hp⟩ := hm
      refine ⟨rfl,rfl,hj,?_,r d,hd,?_⟩
      · cases s <;> exact bridge_unroot hr hm
      · change DiskDart E.2 at d
        change sideNumber (z.disk.dart (r (diskFlip E.2 d)))=p at hp
        rwa [hr.2.1] at hp
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement co =>
      obtain ⟨rfl,rfl,hm,hfresh,hco⟩ := hm
      refine ⟨rfl,rfl,face_unroot hr hm,?_,?_⟩
      · intro v hv
        refine ⟨(hfresh v hv).1,?_⟩
        have hh := (hfresh v hv).2
        rw [atRoot_boundary _ hr,List.mem_rotate] at hh
        exact hh
      · rw [hco]
        constructor
        · rintro ⟨d,hd,hv⟩
          change DiskDart E.2 at d
          refine ⟨r d,hd,?_⟩
          change sideOrigin _ (z.disk.dart (r d))=sideOrigin _ (z.disk.dart (r (diskFlip E.2 d))) at hv
          rwa [hr.2.1] at hv
        · rintro ⟨d,hd,hv⟩
          obtain ⟨a,rfl⟩ := r.surjective d
          refine ⟨a,hd,?_⟩
          change sideOrigin _ (z.disk.dart (r a))=sideOrigin _ (z.disk.dart (r (diskFlip E.2 a)))
          rwa [hr.2.1]

end CriticalFK.P656
