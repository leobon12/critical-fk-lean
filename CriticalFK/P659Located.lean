import CriticalFK.P659Placement
import CriticalFK.P656EventPlaced

/-! P659: the triangle embedding invariant needed for physical peeling coins. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P490 P656

structure Located {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Prop
    extends Placed D where
  next : ∀ a, ¬ Slot D.filling.2 a →
    D.dart (diskNext D.filling.2 a)=tutteNext M (D.dart a)

theorem Located.reroot {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}
    (h : Located D) {E : Filling} {i : ℕ} {r} (hr : IsReroot E D.filling i r) :
    Located (atRoot D E r) := by
  refine ⟨h.toPlaced.reroot hr,?_⟩
  intro a ha
  change DiskDart E.2 at a
  change ¬ Slot E.2 a at ha
  change D.dart (r (diskNext E.2 a))=tutteNext M (D.dart (r a))
  rw [hr.2.2.1]
  exact h.next _ fun hh => ha ((reroot_slot hr).1 hh)

theorem located_of_sub {n : ℕ+} {M : ST1.Decorated n} {D C : EmbeddedDisk M}
    (h : Located D) (hc : Placed C) {f : DiskDart C.filling.2 → DiskDart D.filling.2}
    (hf : Sub D.filling ⟨C.filling,f⟩) (he : ∀ a, C.dart a=D.dart (f a)) :
    Located C := by
  refine ⟨hc,?_⟩
  intro a ha
  have hn : f (diskNext C.filling.2 a)=diskNext D.filling.2 (f a) := (hf.next a ha).1
  rw [he,he,hn,h.next _ (hf.next a ha).2]

theorem cap_located {D : Filling} {J : JoinedDisk D.1 D.2} (hJ : J.Exact) :
    Located J.interior := by
  refine ⟨cap_placed hJ,?_⟩
  intro a ha
  have hx : J.darts (J.interior.dart a)=.inl (.inl a) := J.darts.apply_symm_apply _
  rcases darts_next hJ hx with ⟨i,hi,_⟩ | ⟨_,hn⟩
  · exact (ha ⟨_,hi⟩).elim
  · apply J.darts.injective
    exact (J.darts.apply_symm_apply _).trans hn.symm

theorem cut_located {n : ℕ+} {p : ℕ} {M : ST1.Decorated n} {D : Disk p}
    {R I : Type} [Finite I] {G : P84.RingData R I} {s : Bool}
    (C : P486.CutOn s M D G) (t : ST1.Flag n) : Located (cutEmbedded C t) :=
  ⟨cutEmbedded_placed C t,cutEmbedded_next C t⟩

theorem event_sub {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    (∃ f : DiskDart a.child.filling.2 → DiskDart z.disk.filling.2,
      Sub z.disk.filling ⟨a.child.filling,f⟩ ∧ ∀ b, a.child.dart b=z.disk.dart (f b)) ∧
    (∃ f : DiskDart a.after.disk.filling.2 → DiskDart z.disk.filling.2,
      Sub z.disk.filling ⟨a.after.disk.filling,f⟩ ∧ ∀ b, a.after.disk.dart b=z.disk.dart (f b)) := by
  obtain ⟨E,r,hr⟩ := valid_rooted ha.1
  have hroot : Sub z.disk.filling ⟨E,r⟩ := (Sub.whole z.disk.filling).reroot hr.1.choose_spec
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hp : E.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have hq := valid_perimeter hZ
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
        obtain ⟨e,he,hC,hR,_⟩ := hm
        have hJ := hr.join hz.1 he
        have hc := hroot.under (bridge_sub_left hJ hper)
        have hR' := hroot.under (bridge_sub_right hJ hper)
        refine ⟨⟨fun a => e (.inl (.inl a)),?_,hC⟩,
          ⟨fun a => e (.inl (.inr a)),?_,hR⟩⟩
        · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hc
        · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hR'
      | right =>
        obtain ⟨e,he,hR,hC,_⟩ := hm
        have hJ := hr.join hz.1 he
        have hper' : Z.disk.filling.1+C.filling.1+2=E.1 := by omega
        have hc := hroot.under (bridge_sub_right hJ hper')
        have hR' := hroot.under (bridge_sub_left hJ hper')
        refine ⟨⟨fun a => e (.inl (.inr a)),?_,hC⟩,
          ⟨fun a => e (.inl (.inl a)),?_,hR⟩⟩
        · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hc
        · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hR'
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl,rfl,hm,_⟩ := hm
      obtain ⟨hk,hsum,hper,e,he,hC,hR,_⟩ := hm
      have hJ := hr.join hz.1 he
      have hper' : Z.disk.filling.1+2=E.1+ct (runWord s runs) true (runWord s runs).length := by
        rw [run_true,hr.per]; exact hper
      have H := run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm (by
        rw [valid_perimeter hz] at hper
        dsimp [SlotFrame.lengths,SideLengths.perimeter] at hper
        omega)
      have hc := hroot.under (face_sub_inner H hJ hper')
      have hR' := hroot.under (face_sub_outer H hJ hper')
      refine ⟨⟨fun a => e (.inl (.inl (.inl a))),?_,hC⟩,
        ⟨fun a => e (.inl (.inl (.inr a))),?_,hR⟩⟩
      · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hc
      · simpa only [Piece.under,Function.comp_def,Equiv.trans_apply,Equiv.apply_symm_apply] using hR'

theorem event_located {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    (h : Located z.disk) {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Located a.child ∧ Located a.after.disk := by
  obtain ⟨⟨f,hf,he⟩,⟨g,hg,hg'⟩⟩ := event_sub ha
  obtain ⟨hc,hr⟩ := event_placed h.toPlaced ha
  exact ⟨located_of_sub h hc hf he,located_of_sub h hr hg hg'⟩

#print axioms event_located
end CriticalFK.P659
