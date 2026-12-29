import CriticalFK.P659Scene

/-! P659: the complete finite traces correspond, independently of the fuel guard. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656 F14

theorem DiskRel.symm {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {R : TutteSide M → TutteSide N → Prop} {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : DiskRel R D E) : DiskRel (fun b a => R a b) E D := by
  rcases D with ⟨D,f,t,b⟩; rcases E with ⟨E,g,u,c⟩
  obtain ⟨h,hd⟩ := h
  dsimp only at h
  subst E
  exact ⟨rfl,hd⟩

def Across.symm {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} (S : Across x y) : Across y x where
  rel a b := S.rel b a
  names := S.names.symm
  number a b h := by rw [S.number b a h,S.names.symm_apply_apply]
  coin a b h := (S.coin b a h).symm

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} (S : Across x y)

theorem StateRel.symm {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (h : StateRel S z z') : StateRel S.symm z' z := by
  refine ⟨h.1.symm,?_⟩
  rw [h.2]
  cases z.frame
  simp [Across.symm,frameMap,List.map_map,Function.comp_def]

def stepBlue : Step → Bool → Bool
  | .bridge _ _,b => b
  | .face _ _,b => !b

theorem event_colors {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) :
    a.child.blue=stepBlue a.step z.disk.blue ∧ a.after.disk.blue=z.disk.blue := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨_,_,_,_,hm⟩ := ha
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' paired =>
      obtain ⟨_,_,_,hm,_⟩ := hm
      cases s
      · obtain ⟨_,_,_,_,hc,hr,_⟩ := hm
        exact ⟨hc,hr⟩
      · obtain ⟨_,_,_,_,hr,hc,_⟩ := hm
        exact ⟨hc,hr⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement co =>
      obtain ⟨_,_,hm,_⟩ := hm
      obtain ⟨_,_,_,_,_,_,_,hc,hr,_⟩ := hm
      exact ⟨hc,hr⟩

def EventRel (twist : Bool) (a : PeelEvent (ST1.representative x.1.1))
    (a' : PeelEvent (ST1.representative y.1.1)) : Prop :=
  a.step=a'.step ∧ DiskRel S.rel a.child a'.child ∧ StateRel S a.after a'.after ∧
    a'.child.blue=(twist ^^ a.child.blue) ∧ a'.after.disk.blue=(twist ^^ a.after.disk.blue)

theorem events_color_related {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (hz : Located z.disk) (hz' : Located z'.disk)
    (h : StateRel S z z') {twist : Bool} (hb : z'.disk.blue=(twist ^^ z.disk.blue))
    {a : PeelEvent (ST1.representative x.1.1)} {a' : PeelEvent (ST1.representative y.1.1)}
    (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a') : EventRel S twist a a' := by
  obtain ⟨hs,hc,hr⟩ := events_related S hz hz' h ha ha'
  obtain ⟨hC,hR⟩ := event_colors ha
  obtain ⟨hC',hR'⟩ := event_colors ha'
  refine ⟨hs,hc,hr,?_,?_⟩
  · rw [hC',hC,← hs,hb]
    cases a.step <;> cases twist <;> cases z.disk.blue <;> rfl
  · rw [hR',hR,hb]

theorem traces_related (fuel : ℕ) :
    ∀ (fuel' : ℕ) (z : PeelState (ST1.representative x.1.1))
      (z' : PeelState (ST1.representative y.1.1)), z.Valid → z'.Valid →
      Located z.disk → Located z'.disk → StateRel S z z' →
      ∀ twist, z'.disk.blue=(twist ^^ z.disk.blue) →
      Fintype.card (DiskDart z.disk.filling.2)<fuel →
      Fintype.card (DiskDart z'.disk.filling.2)<fuel' →
      List.Forall₂ (EventRel S twist) (peelTrace x fuel z) (peelTrace y fuel' z') := by
  induction fuel with
  | zero => intro fuel' z z' hv hv' hz hz' h twist hb hf hf'; omega
  | succ fuel ih =>
    intro fuel' z z' hv hv' hz hz' h twist hb hf hf'
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      cases hn : nextPeel x z with
      | none =>
        cases hn' : nextPeel y z' with
        | none => simp [peelTrace,hn,hn']
        | some a' =>
          exact (nextPeel_none hn (event_exists_transfer S.symm hz' hz.toPlaced hv
            (h.symm S) (nextPeel_some hn'))).elim
      | some a =>
        have ha := nextPeel_some hn
        cases hn' : nextPeel y z' with
        | none =>
          exact (nextPeel_none hn' (event_exists_transfer S hz hz'.toPlaced hv' h ha)).elim
        | some a' =>
          have ha' := nextPeel_some hn'
          have he := events_color_related S hz hz' h hb ha ha'
          simp only [peelTrace,hn,hn']
          refine List.Forall₂.cons he ?_
          exact ih fuel' a.after a'.after ha.2.1 ha'.2.1
            (event_located hz ha).2 (event_located hz' ha').2 he.2.2.1 twist he.2.2.2.2
            (by have := event_smaller ha; omega) (by have := event_smaller ha'; omega)

#print axioms traces_related
end CriticalFK.P659
