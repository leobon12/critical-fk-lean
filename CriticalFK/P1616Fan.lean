import CriticalFK.P1616Children

/-! P1616: the descent along an address in two maps with the same outside, symmetry, and the position of D. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-! Symmetry. -/

theorem forall₂_flip {α β : Type*} {R : α → β → Prop} {S : β → α → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) (hRS : ∀ a b, R a b → S b a) : List.Forall₂ S b a := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hRS _ _ h) ih

theorem lab_symm {i i' : ℕ} (h : Lab ρ i i') : Lab (x := x') (x' := x) (fun a b => ρ b a) i' i := by
  obtain ⟨a, a', h1, h2, h3⟩ := h
  exact ⟨a', a, h1, h3, h2⟩

theorem diskLift_symm {E : ED x} {E' : ED x'} (h : DiskLift D D' ρ E E') :
    DiskLift D' D (fun a b => ρ b a) E' E where
  per := h.per.symm
  blue := h.blue.symm
  slots i b b' h1 h2 := h.slots i b' b h2 h1
  mem a a' h1 := (h.mem a' a h1).symm
  cases := by
    rcases h.cases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine .inl ⟨h2, h1, h3.symm, ?_⟩
      have : ∀ {F G : S08.Filling} (hf : F = G) (u : DiskDart G.2), P659.castDart hf (P659.castDart hf.symm u) = u := by
        rintro F _ rfl u; rfl
      intro a
      have h5 := h4 (P659.castDart h3.symm a)
      rwa [this] at h5
    · exact .inr ⟨h2, h1, h3.symm⟩

theorem eventLift_symm {e e'} (h : EventLift D D' ρ e e') : EventLift D' D (fun a b => ρ b a) e' e :=
  ⟨h.step.symm, diskLift_symm h.child, diskLift_symm h.after, lab_symm h.frame.1, lab_symm h.frame.2.1,
    forall₂_flip h.frame.2.2.1 fun _ _ => lab_symm, forall₂_flip h.frame.2.2.2 fun _ _ => lab_symm⟩

theorem callerLift_symm {c : FC x} {c' : FC x'} (h : CallerLift D D' ρ c c') :
    CallerLift D' D (fun a b => ρ b a) c' c :=
  ⟨diskLift_symm h.disk, h.source.symm, h.fresh.symm, h.positive.symm, forall₂_flip h.rim fun _ _ => lab_symm,
    forall₂_flip h.eligible fun _ _ => lab_symm, fun hp => (h.pool (h.disk.per ▸ hp)).symm,
    fun hp => (h.rimless (h.disk.per ▸ hp)).symm, h.direction.symm⟩

/-! The position of D. -/

theorem disk_nonempty (hp : 0 < D.filling.1) : (rg D).Nonempty := by
  obtain ⟨b, -⟩ := P490.bd_exists D.filling.2 hp 0
  exact ⟨_, b, rfl⟩

theorem core_range {E F : ED x} (h : core E = core F) : rg E = rg F :=
  congrArg (fun q : Core x => Set.range q.1.2) h

/-- D is apart from the caller, or it is cut off at or below it. -/
def St (D : ED x) (c : FC x) : Prop := Disjoint (rg c.disk) (rg D) ∨ CutBelow D c

theorem child_state {c d : FC x} (h : St D c) {i : ℕ} (hd : (callerChildren x.2.1 c)[i]? = some d) :
    St D d ∨ core d.disk = core D := by
  have hsub := (P913.children_split c).2 d (List.mem_of_getElem? hd)
  rcases h with h | ⟨a, g, hg, e, he, hc⟩
  · exact .inl (.inl (h.mono_left hsub))
  rcases a with _ | ⟨j, a⟩
  · obtain rfl : c = g := Option.some.inj hg
    have hm : detachedCaller x.2.1 c e ∈ callerChildren x.2.1 c := by
      simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
      exact .inl ⟨e, he, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    have hr : core (detachedCaller x.2.1 c e).disk = core D := by rw [P505.detachedCaller_disk]; exact hc
    by_cases hij : i = j
    · subst hij
      obtain rfl := Option.some.inj (hd.symm.trans hj)
      exact .inr hr
    · have h1 := P913.children_apart hij hd hj
      unfold P913.Apart at h1
      refine .inl (.inl ?_)
      rw [← core_range hr]; exact h1
  · simp only [descendCaller, Option.bind_eq_some_iff] at hg
    obtain ⟨f, hf, hg⟩ := hg
    by_cases hij : i = j
    · subst hij
      obtain rfl := Option.some.inj (hd.symm.trans hf)
      exact .inl (.inr ⟨a, g, hg, e, he, hc⟩)
    · refine .inl (.inl ((P913.children_apart hij hd hf).mono_right ?_))
      have h1 : rg e.child ⊆ rg g.disk := by
        have hm : detachedCaller x.2.1 g e ∈ callerChildren x.2.1 g := by
          simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
          exact .inl ⟨e, he, rfl⟩
        have := (P913.children_split g).2 _ hm
        rwa [P505.detachedCaller_disk] at this
      rw [← core_range hc]
      exact h1.trans (P913.descend_subset (x := x.2.1) a hg)

theorem det_child {k : ℕ} {y : FiniteSample k} {g : FanCaller (ST1.representative y.1.1)}
    {e : PeelEvent (ST1.representative y.1.1)} (he : e ∈ callerTrace y g) :
    ∃ i : ℕ, (callerChildren y g)[i]? = some (detachedCaller y g e) := by
  refine List.mem_iff_getElem?.1 ?_
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
  exact .inl ⟨e, he, rfl⟩

/-- An event of a route, with the state before it. -/
theorem trace_state {k : ℕ} {y : FiniteSample k} (fuel : ℕ) {z : PeelState (ST1.representative y.1.1)}
    (hz : P659.Located z.disk) {a} (ha : a ∈ peelTrace y fuel z) :
    ∃ z', P659.Located z'.disk ∧ IsPeelEvent y z' a ∧ range z'.disk.dart ⊆ range z.disk.dart := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel y z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      have hb := P656.nextPeel_some hn
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨z, hz, hb, subset_rfl⟩
      · obtain ⟨z', h1, h2, h3⟩ := ih (P659.event_located hz hb).2 ha
        exact ⟨z', h1, h2, h3.trans (P913.event_split hb).2.1⟩

theorem caller_state {k : ℕ} {y : FiniteSample k} {c : FanCaller (ST1.representative y.1.1)}
    (hc : P659.Located c.disk) {a} (ha : a ∈ callerTrace y c) :
    ∃ z, P659.Located z.disk ∧ IsPeelEvent y z a ∧ range z.disk.dart ⊆ range c.disk.dart := by
  unfold callerTrace at ha
  cases ht : c.target y with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_state _ hc ha

/-- The active dart does not lie in the child. -/
theorem child_smaller {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {a}
    (h : IsPeelEvent y z a) : ¬ range z.disk.dart ⊆ range a.child.dart := by
  intro hs
  obtain ⟨hz, -, -, -, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  dsimp only at hs h
  have bridge : ∀ {A B : EmbeddedDisk (ST1.representative y.1.1)}, EmbeddedBridge z A B →
      ¬ range z.disk.dart ⊆ range A.dart ∧ ¬ range z.disk.dart ⊆ range B.dart := by
    rintro A B ⟨e, -, hA, hB, -⟩
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨u, hu⟩ := hs ⟨e (.inr false), rfl⟩
      rw [hA] at hu
      cases e.injective (hz.1 hu)
    · obtain ⟨u, hu⟩ := hs ⟨e (.inr false), rfl⟩
      rw [hB] at hu
      cases e.injective (hz.1 hu)
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB
    · exact (bridge hB).1 hs
    · exact (bridge hB).2 hs
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, -, hD, -⟩ := hF
    obtain ⟨u, hu⟩ := hs ⟨e (.inl (.inr false)), rfl⟩
    have hu' := (hD u).symm.trans hu
    cases e.injective (hz.1 hu')

theorem det_smaller {k : ℕ} {y : FiniteSample k} {c : FanCaller (ST1.representative y.1.1)}
    (hc : P659.Located c.disk) {a} (ha : a ∈ callerTrace y c) : ¬ range c.disk.dart ⊆ range a.child.dart := by
  obtain ⟨z, -, hz, hs⟩ := caller_state hc ha
  exact fun h => child_smaller hz (hs.trans h)

/-! The descent. -/

/-- Everything which is carried down an address. -/
structure Pair (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (c : FC x) (c' : FC x') : Prop where
  lift : CallerLift D D' ρ c c'
  valid : CallerValid (x := x.2.1) c
  valid' : CallerValid (x := x'.2.1) c'
  loc : P659.Located c.disk
  loc' : P659.Located c'.disk

theorem Pair.trace {c : FC x} {c' : FC x'} (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ)
    (hp : Pair D D' ρ c c') (hs : St D c) :
    List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c') :=
  T x x' D D' ρ h ht c c' hp.valid hp.valid' hp.loc hp.loc' hp.lift hs

theorem children_pair {c : FC x} {c' : FC x'} (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ)
    (hp : Pair D D' ρ c c') (hs : St D c) (i : ℕ) :
    Option.Rel (fun d d' => (Pair D D' ρ d d' ∧ (St D d ∨ core d.disk = core D)) ∧ (IsDet x.2.1 c d ↔ IsDet x'.2.1 c' d'))
      (callerChildren x.2.1 c)[i]? (callerChildren x'.2.1 c')[i]? := by
  refine P659.option_rel_enrich (P659.forall₂_get (children_lift h ht hp.lift hp.valid hp.valid' hp.loc hp.loc'
    (hp.trace T h ht hs)) i) fun d d' hd hd' hr => ⟨⟨⟨hr.1, ?_, ?_, ?_, ?_⟩, child_state hs hd⟩, hr.2⟩
  · exact child_valid hp.valid (List.mem_of_getElem? hd)
  · exact child_valid hp.valid' (List.mem_of_getElem? hd')
  · exact P659.child_located hp.loc (List.mem_of_getElem? hd)
  · exact P659.child_located hp.loc' (List.mem_of_getElem? hd')

/-- Along an address on which D itself is not met before the end. -/
theorem descend_pair (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (a : List ℕ) :
    ∀ {c : FC x} {c' : FC x'}, Pair D D' ρ c c' → (St D c ∨ core c.disk = core D) →
      (∀ b, b <+: a → b ≠ a → ∀ d, descendCaller x.2.1 c b = some d → core d.disk ≠ core D) →
      Option.Rel (fun d d' => Pair D D' ρ d d' ∧ (St D d ∨ core d.disk = core D))
        (descendCaller x.2.1 c a) (descendCaller x'.2.1 c' a) := by
  induction a with
  | nil => exact fun hp hs _ => .some ⟨hp, hs⟩
  | cons i a ih =>
    intro c c' hp hs hn
    have hs := hs.resolve_right (hn [] List.nil_prefix (by simp) c rfl)
    have hr := children_pair T h ht hp hs i
    simp only [descendCaller]
    cases hd : (callerChildren x.2.1 c)[i]? with
    | none =>
      cases hd' : (callerChildren x'.2.1 c')[i]? with
      | none => exact .none
      | some d' => rw [hd, hd'] at hr; cases hr
    | some d =>
      cases hd' : (callerChildren x'.2.1 c')[i]? with
      | none => rw [hd, hd'] at hr; cases hr
      | some d' =>
        rw [hd, hd'] at hr
        cases hr with
        | some hr =>
          refine ih hr.1.1 hr.1.2 fun b hb hne g hg => ?_
          refine hn (i :: b) (List.cons_prefix_cons.2 ⟨rfl, hb⟩) (by simpa using hne) g ?_
          simp only [descendCaller, hd, Option.bind_some]
          exact hg

theorem palm_steps {l : List (PeelEvent (ST1.representative x.2.1.1.1))}
    {l' : List (PeelEvent (ST1.representative x'.2.1.1.1))} (hr : List.Forall₂ (EventLift D D' ρ) l l') (i : ℕ) :
    ((l'[i]?).map (·.step) : Option F14.Step) = (l[i]?).map (·.step) := by
  have := P659.forall₂_get hr i
  cases h1 : l[i]? <;> cases h2 : l'[i]? <;> rw [h1, h2] at this <;> cases this
  · rfl
  · rename_i h; simp [h.step]

/-- Mosaic addresses, outside of D. -/
theorem mosaic_pair (T : TraceLift) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hP : palmBlue x' = palmBlue x)
    (a : List ℕ) : ∀ {c : FC x} {c' : FC x'}, Pair D D' ρ c c' → (St D c ∨ core c.disk = core D) →
      ∀ d, descendMosaicCaller x c a = some d → ¬ rg d.disk ⊆ rg D →
        ∃ d', descendMosaicCaller x' c' a = some d' ∧ Pair D D' ρ d d' ∧ St D d := by
  have sub : ∀ (a : List ℕ) {c d : FC x}, descendMosaicCaller x c a = some d → rg d.disk ⊆ rg c.disk := by
    intro a
    induction a with
    | nil => rintro c d h; cases h; exact subset_rfl
    | cons i a ih =>
      intro c d hd
      simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff] at hd
      obtain ⟨⟨f, q, r⟩, -, hd⟩ := hd
      split_ifs at hd
      simp only [Option.bind_eq_some_iff] at hd
      obtain ⟨j, -, e, he, hd⟩ := hd
      obtain ⟨i', hi'⟩ := det_child (List.mem_of_getElem? he)
      exact (ih hd).trans ((P913.children_split c).2 _ (List.mem_of_getElem? hi'))
  induction a with
  | nil =>
    rintro c c' hp hs d hd hn
    cases hd
    exact ⟨c', rfl, hp, hs.resolve_right fun h => hn (core_range h).subset⟩
  | cons i a ih =>
    intro c c' hp hs d hd hn
    have hs := hs.resolve_right fun h => hn ((sub _ hd).trans (core_range h).subset)
    have hr := hp.trace T h ht hs
    simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff] at hd
    obtain ⟨⟨f, q, r⟩, hdec, hd⟩ := hd
    split_ifs at hd with hq
    simp only [Option.bind_eq_some_iff] at hd
    obtain ⟨j, hj, e, he, hd⟩ := hd
    obtain ⟨e', he', hee⟩ : ∃ e', (callerTrace x'.2.1 c')[j]? = some e' ∧ EventLift D D' ρ e e' := by
      have := P659.forall₂_get hr j
      rw [he] at this
      cases h2 : (callerTrace x'.2.1 c')[j]? with
      | none => rw [h2] at this; cases this
      | some e' => rw [h2] at this; cases this with | some h => exact ⟨e', rfl, h⟩
    have hm := List.mem_of_getElem? he
    have hm' := List.mem_of_getElem? he'
    obtain ⟨i1, hi1⟩ := det_child hm
    obtain ⟨i2, hi2⟩ := det_child hm'
    have hp2 : Pair D D' ρ (detachedCaller x.2.1 c e) (detachedCaller x'.2.1 c' e') :=
      ⟨detached_lift h ht hp.lift hp.valid hp.loc hp.loc' hm hm' hee, detached_valid hm, detached_valid hm',
        P659.child_located hp.loc (List.mem_of_getElem? hi1), P659.child_located hp.loc' (List.mem_of_getElem? hi2)⟩
    obtain ⟨d', hd', hrest⟩ := ih hp2 (child_state hs hi1) d hd hn
    refine ⟨d', ?_, hrest⟩
    simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff]
    refine ⟨⟨f, q, r⟩, hdec, ?_⟩
    rw [ite_eq_right hq]
    simp only [Option.bind_eq_some_iff]
    refine ⟨j, ?_, e', he', hd'⟩
    rw [← hj, ← hr.length_eq, hP]
    simp only [palm_steps hr]

end CriticalFK.P1616
