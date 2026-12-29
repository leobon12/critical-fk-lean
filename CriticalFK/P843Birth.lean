import CriticalFK.P843Plan

/-! P843: every exposed child loses a boundary occurrence of the initial disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P843
open I01 S03 S48 P656 P659

def Avoids {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (t : ℕ) : Prop :=
  ∀ a, sideNumber (D.dart a) ≠ t

def Lost {n : ℕ+} {M : ST1.Decorated n} (D E : EmbeddedDisk M) : Prop :=
  ∃ t ∈ D.boundary, Avoids E t

theorem event_avoids {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (ha : IsPeelEvent x z a) {t : ℕ} (h : Avoids z.disk t) :
    Avoids a.child t ∧ Avoids a.after.disk t := by
  obtain ⟨⟨f,_,hf⟩,⟨g,_,hg⟩⟩ := event_sub ha
  exact ⟨fun b => by rw [hf]; exact h _,fun b => by rw [hg]; exact h _⟩

theorem event_removes {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (ha : IsPeelEvent x z a) :
    Avoids a.child z.frame.active ∧ Avoids a.after.disk z.frame.active := by
  obtain ⟨hz,_,_,_,hm⟩ := ha
  rcases a with ⟨step,inst,C,E⟩
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' paired =>
      obtain ⟨_,_,_,hB,_⟩ := hm
      cases s
      · obtain ⟨e,he,hC,hR,_⟩ := hB
        constructor
        · intro b hb
          rw [hC,← he.2.2.2] at hb
          have := e.injective (hz.1 (sideNumber_injective hb))
          cases this
        · intro b hb
          rw [hR,← he.2.2.2] at hb
          have := e.injective (hz.1 (sideNumber_injective hb))
          cases this
      · obtain ⟨e,he,hR,hC,_⟩ := hB
        constructor
        · intro b hb
          rw [hC,← he.2.2.2] at hb
          have := e.injective (hz.1 (sideNumber_injective hb))
          cases this
        · intro b hb
          rw [hR,← he.2.2.2] at hb
          have := e.injective (hz.1 (sideNumber_injective hb))
          cases this
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨_,_,hF,_⟩ := hm
      obtain ⟨_,_,_,e,he,hC,hR,_⟩ := hF
      constructor
      · intro b hb
        rw [hC,← he.2.2.2] at hb
        have := e.injective (hz.1 (sideNumber_injective hb))
        cases this
      · intro b hb
        rw [hR,← he.2.2.2] at hb
        have := e.injective (hz.1 (sideNumber_injective hb))
        cases this

theorem event_lost {k : ℕ} {x : FiniteSample k}
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (ha : IsPeelEvent x z a) (h : z.disk = D ∨ Lost D z.disk) :
    Lost D a.child ∧ Lost D a.after.disk := by
  rcases h with h | ⟨t,ht,havoid⟩
  · have hrem := event_removes ha
    have ht : z.frame.active ∈ D.boundary := h ▸ valid_active ha.1
    exact ⟨⟨_,ht,hrem.1⟩,⟨_,ht,hrem.2⟩⟩
  · have hrem := event_avoids ha havoid
    exact ⟨⟨_,ht,hrem.1⟩,⟨_,ht,hrem.2⟩⟩

theorem trace_lost {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {z : PeelState (ST1.representative x.1.1)} {a}
    (h : z.disk = D ∨ Lost D z.disk) (ha : a ∈ peelTrace x fuel z) :
    Lost D a.child ∧ Lost D a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some b =>
      have hl := event_lost (nextPeel_some hn) h
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hl
      · exact ih (.inr hl.2) ha

theorem caller_trace_lost {k : ℕ} {x : FiniteSample k}
    {D : EmbeddedDisk (ST1.representative x.1.1)} {c : FanCaller _} {a}
    (h : c.disk = D ∨ Lost D c.disk) (ha : a ∈ callerTrace x c) :
    Lost D a.child ∧ Lost D a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_lost _ h ha

theorem child_lost {k : ℕ} {x : FiniteSample k}
    {D : EmbeddedDisk (ST1.representative x.1.1)} {c e : FanCaller _}
    (h : c.disk = D ∨ Lost D c.disk) (he : e ∈ callerChildren x c) :
    e.disk = D ∨ Lost D e.disk := by
  simp only [callerChildren,List.mem_mergeSort,List.mem_append,List.mem_map,
    Option.mem_toList] at he
  rcases he with ⟨a,ha,rfl⟩ | he
  · have hh := (caller_trace_lost h ha).1
    unfold detachedCaller
    cases a.step
    · dsimp only; split_ifs <;> exact .inr hh
    · exact .inr hh
  · unfold terminalCaller at he
    cases ht : c.target x with
    | none => simp [ht] at he
    | some t =>
      simp only [ht,bind,Option.bind] at he
      cases hl : (callerTrace x c).getLast? with
      | none =>
        simp only [hl,Option.map_none,Option.getD_none] at he
        split_ifs at he; cases he; exact h
      | some a =>
        simp only [hl,Option.map_some,Option.getD_some] at he
        split_ifs at he; cases he
        exact .inr (caller_trace_lost h (last_event hl)).2

theorem descend_lost {k : ℕ} {x : FiniteSample k}
    (c : FanCaller (ST1.representative x.1.1)) (a : List ℕ) {e}
    (he : descendCaller x c a = some e) : e.disk = c.disk ∨ Lost c.disk e.disk := by
  suffices ∀ (d : FanCaller (ST1.representative x.1.1)),
      (d.disk = c.disk ∨ Lost c.disk d.disk) →
      descendCaller x d a = some e → e.disk = c.disk ∨ Lost c.disk e.disk from
    this c (.inl rfl) he
  clear he
  induction a with
  | nil => intro d hd he; cases he; exact hd
  | cons i a ih =>
    intro d hd he
    simp only [descendCaller,Option.bind_eq_some_iff] at he
    obtain ⟨f,hf,he⟩ := he
    exact ih f (child_lost hd (List.mem_of_getElem? hf)) he

theorem Lost.key_ne {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M}
    (h : Lost D E) : E.key ≠ D.key := by
  obtain ⟨t,ht,havoid⟩ := h
  intro he
  have hb := congrArg (List.drop 2) he
  simp only [EmbeddedDisk.key,List.drop_succ_cons,List.drop_zero] at hb
  have hm : t ∈ E.boundary := by
    rw [← List.mem_mergeSort (le := (· ≤ ·)),hb,List.mem_mergeSort]
    exact ht
  obtain ⟨i,hi,a,ha,ht⟩ := (boundary_mem E).mp hm
  exact havoid a ht

theorem Gap3_of : Gap3 := by
  intro k x c _ _ a e he ev hev _
  exact (caller_trace_lost (descend_lost c a he) hev).1.key_ne

end CriticalFK.P843

#print axioms CriticalFK.P843.Gap3_of
