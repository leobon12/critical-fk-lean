import CriticalFK.P656PlacedJoin
import CriticalFK.P656Event
import CriticalFK.P656Initial

/-! P656: every event preserves the embedded vertex and colour data. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490

variable {k : ℕ} {x : FiniteSample k}

theorem valid_rooted {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) :
    ∃ E r, Rooted z E r := by
  obtain ⟨i,hi⟩ := valid_frameRim hz
  obtain ⟨E,r,hr⟩ := P480.rer_exists i z.disk.filling
  refine ⟨E,r,⟨i,hr⟩,?_⟩
  rw [atRoot_boundary _ hr,hi]
  rfl

theorem inPiece_eq {n : ℕ+} {M : ST1.Decorated n} {D C : EmbeddedDisk M}
    {f : DiskDart C.filling.2 → DiskDart D.filling.2} {b : Bool}
    (hf : ∀ a, D.dart (f a)=C.dart a) (hb : b=C.blue) :
    inPiece D ⟨C.filling,f⟩ C.anchor b=C := by
  cases C
  dsimp [inPiece] at *
  congr 1
  · exact funext hf

theorem event_placed {z : PeelState (ST1.representative x.1.1)} (h : Placed z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Placed a.child ∧ Placed a.after.disk := by
  obtain ⟨E,r,hr⟩ := valid_rooted ha.1
  have hroot := h.reroot hr.1.choose_spec
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hp : E.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have hq := valid_perimeter hZ
  have hpos : 0 < E.1 := by rw [hp]; simp [SideLengths.perimeter]
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl,rfl,hj,hm,_⟩ := hm
      have hh := P480.step_perimeter hl
      have hper : C.filling.1+Z.disk.filling.1+2=E.1 := by
        dsimp only at hj hh hq
        rw [← hj,hq,hp]
        omega
      cases s with
      | left =>
        obtain ⟨e,he,hC,hR,hCb,hRb,_⟩ := hm
        have hJ := hr.join hz.1 he
        have h1 := placed_bridge_left hroot hJ hper C.anchor
        have h2 := placed_bridge_right hroot hJ hper Z.disk.anchor
        have hc := inPiece_eq (D := atRoot z.disk E r) (C := C)
          (f := fun a => (e.trans r.symm) (.inl (.inl a)))
          (fun a => by simpa [atRoot] using (hC a).symm) hCb.symm
        have hR' := inPiece_eq (D := atRoot z.disk E r) (C := Z.disk)
          (f := fun a => (e.trans r.symm) (.inl (.inr a)))
          (fun a => by simpa [atRoot] using (hR a).symm) hRb.symm
        exact ⟨hc ▸ h1,hR' ▸ h2⟩
      | right =>
        obtain ⟨e,he,hR,hC,hRb,hCb,_⟩ := hm
        have hJ := hr.join hz.1 he
        have hper' : Z.disk.filling.1+C.filling.1+2=E.1 := by omega
        have h1 := placed_bridge_left hroot hJ hper' Z.disk.anchor
        have h2 := placed_bridge_right hroot hJ hper' C.anchor
        have hc := inPiece_eq (D := atRoot z.disk E r) (C := C)
          (f := fun a => (e.trans r.symm) (.inl (.inr a)))
          (fun a => by simpa [atRoot] using (hC a).symm) hCb.symm
        have hR' := inPiece_eq (D := atRoot z.disk E r) (C := Z.disk)
          (f := fun a => (e.trans r.symm) (.inl (.inl a)))
          (fun a => by simpa [atRoot] using (hR a).symm) hRb.symm
        exact ⟨hc ▸ h2,hR' ▸ h1⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl,rfl,hm,_⟩ := hm
      obtain ⟨hk,hsum,hper,e,he,hC,hR,hCb,hRb,_⟩ := hm
      have hJ := hr.join hz.1 he
      have hper' : Z.disk.filling.1+2=E.1+ct (runWord s runs) true (runWord s runs).length := by
        rw [run_true,hr.per]; exact hper
      have H := run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm (by
        rw [valid_perimeter hz] at hper
        dsimp [SlotFrame.lengths,SideLengths.perimeter] at hper
        omega)
      have h1 := placed_face_inner hroot H hJ hper' hpos C.anchor
      have h2 := placed_face_outer hroot H hJ hper' hpos Z.disk.anchor
      have hc := inPiece_eq (D := atRoot z.disk E r) (C := C)
        (f := fun a => (e.trans r.symm) (.inl (.inl (.inl a))))
        (fun a => by simpa [atRoot] using (hC a).symm) hCb.symm
      have hR' := inPiece_eq (D := atRoot z.disk E r) (C := Z.disk)
        (f := fun a => (e.trans r.symm) (.inl (.inl (.inr a))))
        (fun a => by simpa [atRoot] using (hR a).symm) hRb.symm
      exact ⟨hc ▸ h1,hR' ▸ h2⟩

theorem trace_placed (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)}
    (h : Placed z.disk) {a} (ha : a ∈ peelTrace x fuel z) :
    Placed a.child ∧ Placed a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some a' =>
      have hh := event_placed h (nextPeel_some hn)
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hh
      · exact ih hh.2 ha

theorem caller_trace_placed {c : FanCaller (ST1.representative x.1.1)}
    (h : Placed c.disk) {a} (ha : a ∈ callerTrace x c) :
    Placed a.child ∧ Placed a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_placed _ h ha

end CriticalFK.P656
