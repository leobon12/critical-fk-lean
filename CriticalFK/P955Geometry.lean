import CriticalFK.P659Scene
import CriticalFK.P800Readout

/-! P955: the exploration reads only loop coins which miss all detached disks. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P955
open I01 S03 S08 S48 P490 P656 P659

/-- Interfaces do not cross the boundary of a located disk. -/
theorem loop_closed {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D)
    {t t' : ST1.Flag n} (ht : ∃ a, D.dart a = .inl t)
    (he : physicalLoopKey M t = physicalLoopKey M t') : ∃ a, D.dart a = .inl t' := by
  let Q : ST1.Flag n → Prop := fun t => ∃ a, D.dart a = .inl t
  have q1 : ∀ t, Q t → Q (ST1.across M.1.val 1 t) := by
    rintro t ⟨a,ha⟩
    exact ⟨diskFlip _ a,by rw [h.flip,ha]; rfl⟩
  have q2 : ∀ t, Q t → Q (seam M t) := by
    rintro t ⟨a,ha⟩
    have hs : ¬ Slot D.filling.2 a := fun hs => hs.uncrossed ((h.cross a).2 ⟨t,ha⟩)
    have hn := h.next a hs
    rw [ha] at hn
    rcases P84.next_cases M t with ⟨h1,_⟩ | ⟨h1,h2⟩
    · exact ⟨_,hn.trans h1⟩
    · refine ⟨diskNext _ (diskNext _ a),?_⟩
      rw [h.next _ (fun hh => hs (slot_of_next hh)),hn,h1,h2]
  have h2 : ∀ a, Q (ST1.across M.1.val 1 a) = Q a := fun a => propext
    ⟨fun h => by have := q1 _ h; rwa [P70.across_involutive] at this, q1 a⟩
  have h3 : ∀ a, Q (seam M a) = Q a := fun a => propext
    ⟨fun h => by have := q2 _ h; rwa [P70.seam_involutive] at this, q2 a⟩
  have h1 := P70.reachable_invariant (ST1.interfaceGraph M.1.val M.2) Q (fun a b hab => ?_)
    (SimpleGraph.ConnectedComponent.exact ((loopKey_iff M t t').1 he))
  · change Q t'
    rw [← h1]
    exact ht
  · rcases hab.2 with (h | h) | (h | h)
    · rw [← h, h2]
    · rw [← h]; exact (h3 a).symm
    · rw [← h, h2]
    · rw [← h]; exact h3 b

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

/-- The two directions agree at every flag of `z` outside both new pieces. -/
def RingAgree (u v : Seeds) (z : PeelState (ST1.representative y.1))
    (a : PeelEvent (ST1.representative y.1)) : Prop :=
  ∀ t, (∃ b, z.disk.dart b = .inl t) → (∀ b, a.child.dart b ≠ .inl t) →
    (∀ b, a.after.disk.dart b ≠ .inl t) →
    physicalDirection (y,u) t = physicalDirection (y,v) t

theorem event_transfer {u v : Seeds} {z : PeelState (ST1.representative y.1)}
    {a : PeelEvent (ST1.representative y.1)} (ha : IsPeelEvent (y,u) z a)
    (h : RingAgree y u v z a) : IsPeelEvent (y,v) z a := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  refine ⟨hz,hZ,hs,hl,?_⟩
  cases step with
  | bridge s j => cases inst <;> exact hm
  | face s runs =>
    cases inst with
    | bridge => exact hm
    | face s' degree xs coin =>
      obtain ⟨h1,h2,⟨hk,hsum,hper,e,he,hC,hR,hc,hr,i,t,ht,hs,hp⟩,h3⟩ := hm
      refine ⟨h1,h2,⟨hk,hsum,hper,e,he,hC,hR,hc,hr,i,t,ht,?_,hp⟩,h3⟩
      have hd : physicalDirection (y,u) t = physicalDirection (y,v) t := by
        refine h t ⟨_,ht⟩ (fun b hb => ?_) (fun b hb => ?_)
        · have hh := e.injective (hz.1 ((hC b).symm.trans (hb.trans ht.symm)))
          simp at hh
        · have hh := e.injective (hz.1 ((hR b).symm.trans (hb.trans ht.symm)))
          simp at hh
      rw [← hd]
      exact hs

def sameAcross (x : FiniteSample k) : Across x x where
  rel := Eq
  names := Equiv.refl _
  number := by rintro a _ rfl; rfl
  coin := by rintro a _ rfl; rfl

theorem range_eq {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M}
    (h : DiskRel Eq D E) (s : TutteSide M) :
    (∀ b, D.dart b ≠ s) ↔ ∀ b, E.dart b ≠ s := by
  obtain ⟨hf,hd⟩ := h
  rcases D with ⟨D,f,t,b⟩; rcases E with ⟨E,g,u,c⟩
  dsimp only at hf
  subst hf
  refine forall_congr' fun a => ?_
  have ha : f a = g a := hd a
  change f a ≠ s ↔ g a ≠ s
  rw [ha]

theorem ringAgree_of {u v x : Seeds} {z : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) {a a' : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (y,x) z a) (ha' : IsPeelEvent (y,x) z a')
    (h : RingAgree y u v z a) : RingAgree y u v z a' := by
  have hr := events_related (sameAcross (y,x)) hz hz
    (z:=z) (z':=z) ⟨⟨rfl,fun _ => rfl⟩,by simp [sameAcross,frameMap]⟩ ha ha'
  intro t ht hc hR
  exact h t ht ((range_eq hr.2.1 _).2 hc) ((range_eq hr.2.2.1 _).2 hR)

theorem event_iff {u v : Seeds} {z : PeelState (ST1.representative y.1)}
    (hz : Located z.disk) {a : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (y,u) z a) (h : RingAgree y u v z a) :
    IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := by
  have hv := event_transfer y ha h
  funext a'
  apply propext
  refine ⟨fun ha' => event_transfer y ha' (ringAgree_of y hz ha ha' h),fun ha' => ?_⟩
  have hh := ringAgree_of y hz hv ha' h
  exact event_transfer y ha' fun t h1 h2 h3 => (hh t h1 h2 h3).symm

/-- The child and the survivor have no common dart. -/
theorem event_disjoint {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    ∀ b c, a.child.dart b ≠ a.after.disk.dart c := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hm ⊢
  intro b c hbc
  cases step with
  | bridge s j =>
    cases inst with
    | face => exact hm
    | bridge s' j' p =>
      obtain ⟨_,_,_,hB,_⟩ := hm
      cases s
      · obtain ⟨e,_,hC,hR,_⟩ := hB
        rw [hC,hR] at hbc
        simpa using e.injective (hz.1 hbc)
      · obtain ⟨e,_,hR,hC,_⟩ := hB
        rw [hC,hR] at hbc
        simpa using e.injective (hz.1 hbc)
  | face s runs =>
    cases inst with
    | bridge => exact hm
    | face s' degree xs coin =>
      obtain ⟨_,_,⟨_,_,_,e,_,hC,hR,_⟩,_⟩ := hm
      rw [hC,hR] at hbc
      simpa using e.injective (hz.1 hbc)

theorem trace_located {x : FiniteSample k} (fuel : ℕ)
    {z : PeelState (ST1.representative x.1.1)} (h : Located z.disk) :
    ∀ a ∈ peelTrace x fuel z, Located a.child ∧ ∀ b, ∃ c, a.child.dart b = z.disk.dart c := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    intro a ha
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some a' =>
      have he := nextPeel_some hn
      obtain ⟨⟨f,_,hf⟩,⟨g,_,hg⟩⟩ := event_sub he
      have hl := event_located h he
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨hl.1,fun b => ⟨f b,hf b⟩⟩
      · obtain ⟨h1,h2⟩ := ih hl.2 a ha
        refine ⟨h1,fun b => ?_⟩
        obtain ⟨c,hc⟩ := h2 b
        exact ⟨g c,hc.trans (hg c)⟩

/-- Changing coins inside detached disks does not change the finite trace. -/
theorem trace_transfer {u v : Seeds} (fuel : ℕ)
    {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    (h : ∀ t, (∃ b, z.disk.dart b = .inl t) →
      (∀ a ∈ peelTrace (y,u) fuel z, ∀ b, a.child.dart b ≠ .inl t) →
      physicalDirection (y,u) t = physicalDirection (y,v) t) :
    peelTrace (y,u) fuel z = peelTrace (y,v) fuel z := by
  induction fuel generalizing z with
  | zero => rfl
  | succ fuel ih =>
    cases hn : nextPeel (y,u) z with
    | none =>
      have hv : nextPeel (y,v) z = none := by
        cases hv : nextPeel (y,v) z with
        | none => rfl
        | some a =>
          refine (nextPeel_none hn ⟨a,event_transfer y (nextPeel_some hv) ?_⟩).elim
          exact fun t ht _ _ => (h t ht (by simp [peelTrace,hn])).symm
      simp only [peelTrace,hn,hv]
    | some a =>
      have ha := nextPeel_some hn
      have hl := event_located hz ha
      have hd := event_disjoint ha
      have htr : peelTrace (y,u) (fuel+1) z = a :: peelTrace (y,u) fuel a.after := by
        simp only [peelTrace,hn]
      have hr : RingAgree y u v z a := by
        intro t ht hc hR
        refine h t ht fun a' ha' b hb => ?_
        rw [htr] at ha'
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact hc b hb
        · obtain ⟨c,hc'⟩ := (trace_located fuel hl.2 a' ha').2 b
          exact hR c (hc'.symm.trans hb)
      have hv : nextPeel (y,v) z = some a := by
        rw [← hn]
        unfold nextPeel
        rw [event_iff y hz ha hr]
      have hi : peelTrace (y,u) fuel a.after = peelTrace (y,v) fuel a.after := by
        apply ih hl.2
        rintro t ⟨b,hb⟩ hc
        obtain ⟨g,_,hg⟩ := (event_sub ha).2
        refine h t ⟨g b,(hg b).symm.trans hb⟩ fun a' ha' c hc' => ?_
        rw [htr] at ha'
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact hd c b (hc'.trans hb.symm)
        · exact hc a' ha' c hc'
      simp only [peelTrace,hn,hv,hi]

end CriticalFK.P955

#print axioms CriticalFK.P955.trace_transfer
