import CriticalFK.P952Halt
import CriticalFK.P952Fresh
import CriticalFK.P952Tape
import CriticalFK.P798Measurable

/-! P952: every word of the physical trace of a fixed disk is at most as likely as under independent coins. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P952
open I01 S03 S08 S48 P490 P656 P659 F14

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u : Seeds}

theorem event_agree {u u' : Seeds} {z : PeelState (ST1.representative y.1)}
    (h : ∀ d t, z.disk.dart d=.inl t →
      u (0,[],physicalLoopKey (ST1.representative y.1) t)=
        u' (0,[],physicalLoopKey (ST1.representative y.1) t))
    {a} (ha : IsPeelEvent (k:=k) (y,u) z a) : IsPeelEvent (k:=k) (y,u') z a := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hv,h1,h2,h3,hm⟩ := ha
  refine ⟨hv,h1,h2,h3,?_⟩
  dsimp only at hm ⊢
  cases step with
  | bridge s j => cases inst <;> exact hm
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement co =>
      obtain ⟨g1,g2,⟨hk,hsum,hper,e,he,hC,hR,hb,hb',i,t,hi,hs,hp⟩,g4⟩ := hm
      refine ⟨g1,g2,⟨hk,hsum,hper,e,he,hC,hR,hb,hb',i,t,hi,?_,hp⟩,g4⟩
      have hd : physicalDirection (k:=k) (y,u') t=physicalDirection (k:=k) (y,u) t := by
        change decide (u' _ < 1/2)=decide (u _ < 1/2)
        rw [h _ _ hi]
      rw [hd]
      exact hs

theorem nextPeel_of_iff {u u' : Seeds} {z : PeelState (ST1.representative y.1)}
    (h : ∀ a, IsPeelEvent (k:=k) (y,u) z a ↔ IsPeelEvent (k:=k) (y,u') z a) :
    nextPeel (k:=k) (y,u) z=nextPeel (k:=k) (y,u') z := by
  have he : IsPeelEvent (k:=k) (y,u) z=IsPeelEvent (k:=k) (y,u') z :=
    funext fun a => propext (h a)
  unfold nextPeel
  rw [he]

/-- The trace reads only the loops which have a dart in the current disk. -/
theorem trace_agree {u u' : Seeds} (fuel : ℕ) : ∀ z : PeelState (ST1.representative y.1),
    (∀ d t, z.disk.dart d=.inl t →
      u (0,[],physicalLoopKey (ST1.representative y.1) t)=
        u' (0,[],physicalLoopKey (ST1.representative y.1) t)) →
    peelTrace (k:=k) (y,u) fuel z=peelTrace (k:=k) (y,u') fuel z := by
  induction fuel with
  | zero => intro z _; rfl
  | succ fuel ih =>
    intro z h
    have hn : nextPeel (k:=k) (y,u) z=nextPeel (k:=k) (y,u') z := nextPeel_of_iff fun a =>
      ⟨event_agree h,event_agree fun d t ht => (h d t ht).symm⟩
    simp only [peelTrace,← hn]
    cases hc : nextPeel (k:=k) (y,u) z with
    | none => rfl
    | some a =>
      obtain ⟨f,_,hf⟩ := (event_sub (nextPeel_some hc)).2
      exact congrArg (List.cons a) (ih a.after fun d t ht => h (f d) t ((hf d).symm.trans ht))

theorem trace_measurable (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (w : List Step) :
    MeasurableSet {u : Seeds | (peelTrace (k:=k) (y,u) fuel z).map (·.step)=w} := by
  have hm : Measurable fun u : Seeds => (peelTrace (k:=k) (y,u) fuel z).map (·.step) := by
    apply P798.measurable_fibres _ (measurable_pi_iff.2 (P798.physicalDirection_measurable y))
    intro u v h
    exact congrArg (List.map (·.step)) (P798.peelTrace_congr y u v (congrFun h) _ _)
  exact hm (measurableSet_singleton w)

/-- The coordinate of the coin beside the root. -/
theorem dirOf_eq (u : Seeds) (K : ℕ) : dirOf u K=sideOf (u (0,[],K)) := rfl

/-- Two events of one state with the same step make the next event the same. -/
theorem nextPeel_same {u u' : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk)
    {D : Filling} {r} (hr : Rooted z D r) {e e' : PeelEvent (ST1.representative y.1)}
    (h : nextPeel (k:=k) (y,u) z=some e) (h' : nextPeel (k:=k) (y,u') z=some e')
    (hs : e.step=e'.step) : e=e' := by
  have key : ∀ {v v' : Seeds} {f f' : PeelEvent (ST1.representative y.1)},
      IsPeelEvent (k:=k) (y,v) z f → IsPeelEvent (k:=k) (y,v') z f' → f.step=f'.step →
      ∀ a, IsPeelEvent (k:=k) (y,v) z a → IsPeelEvent (k:=k) (y,v') z a := by
    intro v v' f f' hf hf' hff a ha
    obtain ⟨L⟩ := event_lift hr ha
    obtain ⟨L'⟩ := event_lift hr hf
    have hp : D.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter ha.1)
    have hstep : a.step=f.step := (P480.FAttach.unique hp ⟨_,_,rfl,rfl,L.attach⟩
      ⟨_,_,rfl,rfl,L'.attach⟩ (event_fits hz hr ha) (event_fits hz hr hf)
      (by rw [ha.2.2.2.1]; exact Option.some_ne_none _)
      (by rw [hf.2.2.2.1]; exact Option.some_ne_none _)).1
    exact event_transfer hz hr ha (by rw [hstep,hff]; exact event_fits hz hr hf')
  have he := nextPeel_some h
  have he' := nextPeel_some h'
  have hn := nextPeel_of_iff fun a => ⟨key he he' hs a,key he' he hs.symm a⟩
  exact Option.some.inj (h.symm.trans (hn.trans h'))

/-- **The comparison.** -/
theorem word_le (fuel : ℕ) : ∀ z : PeelState (ST1.representative y.1), z.Valid → Located z.disk →
    Fintype.card (DiskDart z.disk.filling.2)<fuel →
    ∀ (D : Filling) (r : DiskDart D.2 ≃ DiskDart z.disk.filling.2), Rooted z D r → ∀ w,
    seedsLaw {u : Seeds | (peelTrace (k:=k) (y,u) fuel z).map (·.step)=w} ≤
      tapeMass z.frame.lengths D w := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  induction fuel with
  | zero => intro z _ _ hf; omega
  | succ fuel ih =>
    intro z hv hz hf D r hr w
    have hp : D.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hv)
    set K := rootKey (atRoot z.disk D r) with hK
    cases w with
    | nil =>
      let F : Set ℝ := {c | sideOf c ∈ {s | P480.HaltS s z.frame.lengths D}}
      have hF : MeasurableSet F := sideOf_measurable .of_discrete
      have h1 := fresh_coordinate (0,[],K) hF MeasurableSet.univ (fun _ _ _ => Iff.rfl)
      rw [measure_univ,mul_one] at h1
      refine le_trans ?_ (tapeMass_nil hp)
      refine le_trans ?_ (h1.trans (side_fair _)).le
      apply measure_mono
      intro u hu
      refine ⟨?_,trivial⟩
      change P480.HaltS (dirOf u K) _ _
      apply halt_dir (x:=(y,u)) hv hz.toPlaced hr
      cases hn : nextPeel (k:=k) (y,u) z with
      | none => rfl
      | some a => simp [peelTrace,hn] at hu
    | cons a w =>
      by_cases hne : ∃ u₀ : Seeds, (peelTrace (k:=k) (y,u₀) (fuel+1) z).map (·.step)=a::w
      swap
      · rw [show {u : Seeds | (peelTrace (k:=k) (y,u) (fuel+1) z).map (·.step)=a::w}=∅ from
          eq_empty_of_forall_notMem fun u hu => hne ⟨u,hu⟩,measure_empty]
        exact bot_le
      obtain ⟨u₀,h₀⟩ := hne
      have hex : ∀ u : Seeds, (peelTrace (k:=k) (y,u) (fuel+1) z).map (·.step)=a::w →
          ∃ e, nextPeel (k:=k) (y,u) z=some e ∧ e.step=a ∧
            (peelTrace (k:=k) (y,u) fuel e.after).map (·.step)=w := by
        intro u hu
        cases hn : nextPeel (k:=k) (y,u) z with
        | none => simp [peelTrace,hn] at hu
        | some e =>
          simp only [peelTrace,hn,List.map_cons,List.cons.injEq] at hu
          exact ⟨e,rfl,hu⟩
      obtain ⟨e,he,rfl,-⟩ := hex u₀ h₀
      have hev := nextPeel_some he
      obtain ⟨L⟩ := event_lift hr hev
      have hA : P480.FAttach D e.step e.child.filling L.filling := ⟨_,_,rfl,rfl,L.attach⟩
      have hsmall : Fintype.card (DiskDart e.after.disk.filling.2)<fuel := by
        have := event_smaller hev
        omega
      have hrec := ih e.after hev.2.1 (event_located hz hev).2 hsmall _ _ L.rooted w
      let A : Set Seeds := {u | (peelTrace (k:=k) (y,u) fuel e.after).map (·.step)=w}
      let F : Set ℝ := {c | sideOf c ∈ {s | P480.Fits s e.step}}
      have hF : MeasurableSet F := sideOf_measurable .of_discrete
      have hfair : seedLaw F=(volume : Measure unitInterval) (P480.fitSet e.step) := side_fair _
      have hsub : {u : Seeds | (peelTrace (k:=k) (y,u) (fuel+1) z).map (·.step)=e.step::w} ⊆
          {u | u (0,[],K) ∈ F} ∩ A := by
        intro u hu
        obtain ⟨e',he',hs,hw⟩ := hex u hu
        obtain rfl := nextPeel_same hz hr he' he hs
        exact ⟨event_fits hz hr (nextPeel_some he'),hw⟩
      refine le_trans (measure_mono hsub) (le_trans ?_ (tapeMass_cons hp hev.2.2.2.1 hA w))
      rw [← hfair]
      refine le_trans ?_ (mul_le_mul_right hrec _)
      cases hstep : e.step with
      | bridge s j =>
        have h1 : seedLaw F=1 := by rw [hfair,hstep]; exact P480.fit_bridge s j
        rw [h1,one_mul]
        exact measure_mono inter_subset_right
      | face s runs =>
        refine (fresh_coordinate (0,[],K) hF (trace_measurable fuel e.after w) ?_).le
        intro v v' hvv
        have ht : peelTrace (k:=k) (y,v) fuel e.after=peelTrace (k:=k) (y,v') fuel e.after := by
          refine trace_agree fuel e.after fun d t hd => hvv _ ?_
          intro hq
          exact face_fresh hz hr hev hstep d t hd (congrArg (fun q : SeedKey => q.2.2) hq)
        exact iff_of_eq (congrArg
          (fun q : List (PeelEvent (ST1.representative y.1)) => q.map (·.step)=w) ht)

end CriticalFK.P952
