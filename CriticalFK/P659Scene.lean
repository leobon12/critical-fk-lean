import CriticalFK.P659RootCoin
import CriticalFK.P659FrameUnique

/-! P659: change of ambient map for one deterministic peeling step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656 F14

structure Across {k l : ℕ} (x : FiniteSample k) (y : FiniteSample l) where
  rel : TutteSide (ST1.representative x.1.1) → TutteSide (ST1.representative y.1.1) → Prop
  names : Equiv.Perm ℕ
  number : ∀ a b, rel a b → sideNumber b=names (sideNumber a)
  coin : ∀ a b, rel a b → sideCoin x a=sideCoin y b

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} (S : Across x y)

def StateRel (z : PeelState (ST1.representative x.1.1))
    (z' : PeelState (ST1.representative y.1.1)) : Prop :=
  DiskRel S.rel z.disk z'.disk ∧ z'.frame=frameMap S.names z.frame

theorem paired_root {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (h : StateRel S z z')
    {D : Filling} {r} (hr : Rooted z D r) :
    ∃ r' : DiskDart D.2 ≃ DiskDart z'.disk.filling.2,
      Rooted z' D r' ∧ ∀ a, S.rel (z.disk.dart (r a)) (z'.disk.dart (r' a)) := by
  obtain ⟨hf,hd⟩ := h.1
  obtain ⟨r',hr',he⟩ := rooted_transfer hf (DiskRel.boundary S.number ⟨hf,hd⟩) hr
  refine ⟨r',?_,fun a => ?_⟩
  · change Rooted ⟨z'.disk,z'.frame⟩ D r'
    rw [h.2]; exact hr'
  · rw [he]; exact hd (r a)

theorem paired_coin {D : Filling}
    {f : DiskDart D.2 → TutteSide (ST1.representative x.1.1)}
    {g : DiskDart D.2 → TutteSide (ST1.representative y.1.1)}
    {t u b c} (h : ∀ a, S.rel (f a) (g a)) :
    rootCoin x ⟨D,f,t,b⟩=rootCoin y ⟨D,g,u,c⟩ := by
  unfold rootCoin
  cases hd : boundaryDart D.2 0 with
  | none => rfl
  | some a => exact S.coin _ _ (h _)

theorem pieces_related {T : Filling}
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)}
    {f : DiskDart D.filling.2 → DiskDart T.2} {g : DiskDart E.filling.2 → DiskDart T.2}
    (hp : (⟨D.filling,f⟩ : Piece T)=⟨E.filling,g⟩)
    {F : DiskDart T.2 → TutteSide (ST1.representative x.1.1)}
    {G : DiskDart T.2 → TutteSide (ST1.representative y.1.1)}
    (hFG : ∀ a, S.rel (F a) (G a))
    (hD : ∀ a, F (f a)=D.dart a) (hE : ∀ a, G (g a)=E.dart a) : DiskRel S.rel D E := by
  rcases D with ⟨D,d,t,b⟩; rcases E with ⟨E,e,u,c⟩
  dsimp only at hp hD hE
  have hDE : D=E := congrArg Piece.filling hp
  subst E
  have hfg : f=g := by cases hp; rfl
  refine ⟨rfl,fun a => ?_⟩
  change S.rel (d a) (e a)
  rw [← hD,← hE,← hfg]
  exact hFG _

theorem events_related {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (hz : Located z.disk) (hz' : Located z'.disk)
    (h : StateRel S z z') {a : PeelEvent (ST1.representative x.1.1)}
    {a' : PeelEvent (ST1.representative y.1.1)}
    (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a') :
    a.step=a'.step ∧ DiskRel S.rel a.child a'.child ∧ StateRel S a.after a'.after := by
  obtain ⟨D,r,hr⟩ := valid_rooted ha.1
  obtain ⟨r',hr',hrr⟩ := paired_root S h hr
  have hcoin := paired_coin S (t:=z.disk.anchor) (u:=z'.disk.anchor)
    (b:=z.disk.blue) (c:=z'.disk.blue) hrr
  change rootCoin x (atRoot z.disk D r)=rootCoin y (atRoot z'.disk D r') at hcoin
  obtain ⟨f,g,hraw,hf,hg⟩ := event_raw hr ha
  obtain ⟨f',g',hraw',hf',hg'⟩ := event_raw hr' ha'
  have hlen : z'.frame.lengths=z.frame.lengths := by rw [h.2,frameMap_lengths]
  have hs := event_fits_root hz hr ha
  have hs' := event_fits_root hz' hr' ha'
  rw [← hcoin] at hs'
  have haL := ha.2.2.2.1
  have haL' := ha'.2.2.2.1
  rw [hlen] at haL'
  obtain ⟨hstep,hchild,hrest⟩ := Raw.step_unique
    (hr.per.trans (valid_perimeter ha.1)) hraw hraw' hs hs'
    (by simp [haL]) (by simp [haL'])
  have hc := pieces_related S hchild hrr hf hf'
  have hR := pieces_related S hrest hrr hg hg'
  refine ⟨hstep,hc,hR,?_⟩
  apply valid_frame_transport ha.2.1 ha'.2.1 S.names (hR.boundary S.number)
  · have ht := applySlot_target ha.2.2.1
    have ht' := applySlot_target ha'.2.2.1
    rw [ht',ht,h.2]
    rfl
  · rw [hstep,haL'] at haL
    exact Option.some.inj haL

theorem event_exists_transfer {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (hz : Located z.disk)
    (hz' : Placed z'.disk) (hv' : z'.Valid) (h : StateRel S z z')
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    ∃ a', IsPeelEvent y z' a' := by
  obtain ⟨D,r,hr⟩ := valid_rooted ha.1
  obtain ⟨r',hr',hrr⟩ := paired_root S h hr
  have hcoin := paired_coin S (t:=z.disk.anchor) (u:=z'.disk.anchor)
    (b:=z.disk.blue) (c:=z'.disk.blue) hrr
  change rootCoin x (atRoot z.disk D r)=rootCoin y (atRoot z'.disk D r') at hcoin
  obtain ⟨f,g,hraw,_,_⟩ := event_raw hr ha
  apply raw_complete hv' hz' hr' hraw
  · rw [← hcoin]; exact event_fits_root hz hr ha
  · rw [h.2,frameMap_lengths,ha.2.2.2.1]; simp

#print axioms events_related
#print axioms event_exists_transfer
end CriticalFK.P659
