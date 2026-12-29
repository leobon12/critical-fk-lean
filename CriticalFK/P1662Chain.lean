import CriticalFK.P959Mass
import CriticalFK.P955Geometry
import CriticalFK.P912Seeds

/-! P1662: the finite trace as a chain of events. The first events do not read the coins of a detached disk or
of the survivor, and the steps determine the events. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P659 F14 P959

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- `l` is the list of the first events from `z`, and `z'` the state behind them. -/
def Chain (y : ST1.Sample (ST4.size k)) (u : Seeds) : PeelState (ST1.representative y.1) →
    List (PeelEvent (ST1.representative y.1)) → PeelState (ST1.representative y.1) → Prop
  | z, [], z' => z = z'
  | z, a :: l, z' => nextPeel (y,u) z = some a ∧ Chain y u a.after l z'

theorem trace_of_chain {u : Seeds} : ∀ {l : List (PeelEvent (ST1.representative y.1))} {z z'}, Chain y u z l z' →
    nextPeel (y,u) z' = none → ∀ fuel, Fintype.card (DiskDart z.disk.filling.2) < fuel →
      peelTrace (y,u) fuel z = l
  | [], z, _, rfl, hn, fuel, hf => by
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    simp only [peelTrace,hn]
  | a :: l, z, z', ⟨ha,h⟩, hn, fuel, hf => by
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    have := event_smaller (nextPeel_some ha)
    simp only [peelTrace,ha]
    rw [trace_of_chain h hn n (by omega)]

theorem chain_of_trace {u : Seeds} : ∀ (fuel : ℕ) (z : PeelState (ST1.representative y.1)),
    Chain y u z (peelTrace (y,u) fuel z) (finalState (y,u) fuel z)
  | 0, z => rfl
  | fuel+1, z => by
    cases hn : nextPeel (y,u) z with
    | none => simp only [peelTrace,hn,Chain,finalState]; rfl
    | some a =>
      rw [finalState_succ _ _ _ hn]
      simp only [peelTrace,hn]
      exact ⟨hn,chain_of_trace fuel a.after⟩

theorem chain_measurable (l : List (PeelEvent (ST1.representative y.1))) : ∀ (z z' : PeelState (ST1.representative y.1)),
    MeasurableSet {u : Seeds | Chain y u z l z'} := by
  induction l with
  | nil => exact fun z z' => MeasurableSet.const _
  | cons a l ih =>
    intro z z'
    have h : MeasurableSet {u : Seeds | nextPeel (y,u) z = some a} := by
      let _ : MeasurableSpace (Option (PeelEvent (ST1.representative y.1))) := ⊤
      have hm : Measurable (fun u : Seeds => decide (nextPeel (y,u) z = some a)) := by
        apply P912.measurable_fibres _
          (show Measurable (fun u : Seeds => fun t => physicalDirection (y,u) t) from
            Measurable.of_eval (P912.physicalDirection_measurable y))
        intro u v h
        simp only [P912.nextPeel_congr y u v (congrFun h) z]
      have h2 := hm (measurableSet_singleton true)
      simpa only [preimage,mem_singleton_iff,decide_eq_true_eq] using h2
    exact h.inter (ih a.after z')

theorem chain_event {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    ∀ a ∈ l, ∃ x, IsPeelEvent (y,u) x a := by
  induction l with
  | nil => intro _ _ _ b hb; simp at hb
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩ b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_,nextPeel_some ha⟩
    · exact ih h b hb

theorem chain_located {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    Located z.disk → z.Valid → Located z'.disk ∧ z'.Valid ∧ ∀ a ∈ l, Located a.child := by
  induction l with
  | nil => rintro z z' rfl hz hv; exact ⟨hz,hv,by simp⟩
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩ hz hv
    have he := nextPeel_some ha
    have hl := event_located hz he
    obtain ⟨h1,h2,h3⟩ := ih h hl.2 he.2.1
    refine ⟨h1,h2,fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hl.1
    · exact h3 b hb

/-- All darts of `E` are darts of `D`. -/
def Within {n : ℕ+} {M : ST1.Decorated n} (E D : EmbeddedDisk M) : Prop := ∀ b, ∃ c, E.dart b = D.dart c

theorem Within.trans {n : ℕ+} {M : ST1.Decorated n} {E D F : EmbeddedDisk M} (h : Within E D) (h' : Within D F) : Within E F :=
  fun b => by
    obtain ⟨c,hc⟩ := h b
    obtain ⟨d,hd⟩ := h' c
    exact ⟨d,hc.trans hd⟩

theorem event_within {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a}
    (h : IsPeelEvent x z a) : Within a.child z.disk ∧ Within a.after.disk z.disk := by
  obtain ⟨⟨f,_,hf⟩,⟨g,_,hg⟩⟩ := event_sub h
  exact ⟨fun b => ⟨f b,hf b⟩,fun b => ⟨g b,hg b⟩⟩

/-- The detached disks of a chain, and the disk behind it. -/
def Piece (l : List (PeelEvent (ST1.representative y.1))) (z' : PeelState (ST1.representative y.1))
    (E : EmbeddedDisk (ST1.representative y.1)) : Prop := (∃ a ∈ l, E = a.child) ∨ E = z'.disk

theorem chain_within {u : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    ∀ {E}, Piece l z' E → Within E z.disk := by
  induction l with
  | nil =>
    rintro z z' rfl E (⟨a,ha,_⟩ | rfl)
    · simp at ha
    · exact fun b => ⟨b,rfl⟩
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩ E hE
    have he := event_within (nextPeel_some ha)
    rcases hE with ⟨b,hb,rfl⟩ | hE
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact he.1
      · exact (ih h (.inl ⟨b,hb,rfl⟩)).trans he.2
    · exact (ih h (.inr hE)).trans he.2

theorem next_congr {u v : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk) {a}
    (ha : nextPeel (y,u) z = some a) (h : P955.RingAgree y u v z a) : nextPeel (y,v) z = some a := by
  rw [← ha]
  unfold nextPeel
  rw [P955.event_iff y hz (nextPeel_some ha) h]

/-- **The chain does not read the coins of its pieces**, nor those of a disk which is disjoint from it. -/
theorem chain_congr {u v : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'}, Chain y u z l z' →
    Located z.disk → ∀ {E}, (Piece l z' E ∨ ∀ b c, E.dart b ≠ z.disk.dart c) →
    (∀ t, (∀ b, E.dart b ≠ .inl t) → physicalDirection (y,u) t = physicalDirection (y,v) t) → Chain y v z l z' := by
  induction l with
  | nil => exact fun h _ _ _ _ => h
  | cons a l ih =>
    rintro z z' ⟨ha,h⟩ hz E hE hd
    have he := nextPeel_some ha
    have hsub := (event_within he).2
    have hnew : Piece l z' E ∨ ∀ b c, E.dart b ≠ a.after.disk.dart c := by
      rcases hE with (⟨e,he',rfl⟩ | hE) | hE
      · rcases List.mem_cons.1 he' with rfl | he'
        · exact .inr (P955.event_disjoint he)
        · exact .inl (.inl ⟨e,he',rfl⟩)
      · exact .inl (.inr hE)
      · refine .inr fun b c hbc => ?_
        obtain ⟨c',hc'⟩ := hsub c
        exact hE b c' (hbc.trans hc')
    refine ⟨next_congr hz ha fun t ht hc hR => hd t fun b hb => ?_,ih h (event_located hz he).2 hnew hd⟩
    rcases hE with (⟨e,he',rfl⟩ | hE) | hE
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact hc b hb
      · obtain ⟨c,hc'⟩ := chain_within h (.inl ⟨e,he',rfl⟩) b
        exact hR c (hc'.symm.trans hb)
    · obtain ⟨c,hc'⟩ := chain_within h (.inr hE) b
      exact hR c (hc'.symm.trans hb)
    · obtain ⟨c,hc'⟩ := ht
      exact hE b c (hb.trans hc'.symm)

/-- Two first events with the same step are equal. -/
theorem next_unique {u v : Seeds} {z : PeelState (ST1.representative y.1)} (hz : Located z.disk) (hv : z.Valid)
    {a b} (ha : nextPeel (y,u) z = some a) (hb : nextPeel (y,v) z = some b) (h : a.step = b.step) : a = b := by
  obtain ⟨E,r,hr⟩ := valid_rooted (x := (y,u)) hv
  obtain ⟨d,hd⟩ := active_dart hr
  have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hv)
  have key : ∀ {u v : Seeds} {a b : PeelEvent (ST1.representative y.1)}, IsPeelEvent (y,u) z a → IsPeelEvent (y,v) z b →
      a.step = b.step → ∀ e, IsPeelEvent (y,u) z e → IsPeelEvent (y,v) z e := by
    intro u v a b ha hb h e he
    obtain ⟨F,_,_,a1,a2,a3⟩ := event_step hz hr hd ha
    obtain ⟨F',_,_,b1,b2,b3⟩ := event_step hz hr hd hb
    obtain ⟨F₁,_,_,e1,e2,e3⟩ := event_step hz hr hd he
    have hst := (P480.FAttach.unique hp e1 a1 e3 a3 (by simp [e2]) (by simp [a2])).1
    refine event_same_sign hz hv hd (fun s runs hs => ?_) he
    have h1 : a.step = .face s runs := hst ▸ hs
    rw [h1] at a3
    rw [← h,h1] at b3
    exact sd_injective ((show s = _ from a3).symm.trans b3)
  have hh : IsPeelEvent (y,u) z = IsPeelEvent (y,v) z := funext fun e => propext
    ⟨key (nextPeel_some ha) (nextPeel_some hb) h e,key (nextPeel_some hb) (nextPeel_some ha) h.symm e⟩
  have : nextPeel (y,u) z = nextPeel (y,v) z := by unfold nextPeel; rw [hh]
  rw [this,hb] at ha
  exact (Option.some.inj ha).symm

/-- **The steps determine the events.** -/
theorem chain_unique {u v : Seeds} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {l' z z' z''}, Chain y u z l z' →
    Chain y v z l' z'' → Located z.disk → z.Valid → l.map (·.step) = l'.map (·.step) → l = l' ∧ z' = z'' := by
  induction l with
  | nil =>
    intro l' z z' z'' h h' _ _ hs
    obtain rfl : l' = [] := by simpa using hs.symm
    exact ⟨rfl,(show z = z' from h).symm.trans h'⟩
  | cons a l ih =>
    rintro (_ | ⟨b,l'⟩) z z' z'' ⟨ha,h⟩ h' hz hv hs
    · simp at hs
    obtain ⟨hb,h'⟩ := h'
    simp only [List.map_cons,List.cons.injEq] at hs
    obtain rfl := next_unique hz hv ha hb hs.1
    have he := nextPeel_some ha
    obtain ⟨rfl,rfl⟩ := ih h h' (event_located hz he).2 he.2.1 hs.2
    exact ⟨rfl,rfl⟩

end CriticalFK.P1662
