import CriticalFK.P1595Tree

/-! P1595: different callers of one tree read different seeds: sources, rings and list entries. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952
open P1302 (CallerCode codeOf stepCaller targetIndex)

/-- Two different addresses: one is below the other, or they split. -/
theorem address_cases (a : List ℕ) : ∀ b, a ≠ b → (∃ i c, b = a ++ i :: c) ∨ (∃ i c, a = b ++ i :: c) ∨
    ∃ c i j a' b', i ≠ j ∧ a = c ++ i :: a' ∧ b = c ++ j :: b' := by
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => exact (h rfl).elim
    | cons i c => exact .inl ⟨i, c, rfl⟩
  | cons i a ih =>
    intro b h
    cases b with
    | nil => exact .inr (.inl ⟨i, a, rfl⟩)
    | cons j b =>
      by_cases hij : i = j
      · subst hij
        rcases ih b (fun hh => h (by rw [hh])) with ⟨m, c, rfl⟩ | ⟨m, c, rfl⟩ | ⟨c, m, m', a', b', hm, rfl, rfl⟩
        · exact .inl ⟨m, c, rfl⟩
        · exact .inr (.inl ⟨m, c, rfl⟩)
        · exact .inr (.inr ⟨i :: c, m, m', a', b', hm, rfl, rfl⟩)
      · exact .inr (.inr ⟨[], i, j, a, b, hij, rfl, rfl⟩)

variable {k : ℕ} {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt : List ℕ → Bool}
  {o : List ℕ → CallerCode} {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)}
  {d : List ℕ → FanCaller (ST1.representative x.1.1)}

theorem child_range {c : FanCaller (ST1.representative x.1.1)} {e} (he : e ∈ callerTrace x c) :
    range e.child.dart ⊆ range c.disk.dart := by
  rintro _ ⟨b, rfl⟩
  unfold callerTrace at he
  cases ht : c.target x with
  | none => simp [ht] at he
  | some t =>
    rw [ht] at he
    obtain ⟨v, hv⟩ := P804.trace_child_sub _ he b
    exact ⟨v, hv.symm⟩

theorem Good.below (hA : IsTree A En L) (h : Good A En L src tgt o x R d) (a : List ℕ) (i : ℕ) : ∀ b,
    a ++ i :: b ∈ A → ∃ e, ((callerTrace x (d a)).take (L a))[i]? = some e ∧
      range (d (a ++ i :: b)).disk.dart ⊆ range e.child.dart := by
  intro b
  induction b using List.reverseRecOn with
  | nil =>
    intro ha
    obtain ⟨e, -, he, -, hd⟩ := h.event hA ha
    exact ⟨e, he, by rw [hd]⟩
  | append_singleton b j ih =>
    intro ha
    have ha' : (a ++ i :: b) ++ [j] ∈ A := by simpa using ha
    obtain ⟨e, he, hr⟩ := ih (hA.parent ha')
    obtain ⟨e', he', -, -, hd⟩ := h.event hA ha'
    refine ⟨e, he, ?_⟩
    rw [show a ++ i :: (b ++ [j]) = (a ++ i :: b) ++ [j] by simp, hd]
    exact (child_range (List.mem_of_getElem? he')).trans hr

/-- b is below a. -/
def Below (x : FiniteSample k) (d : List ℕ → FanCaller (ST1.representative x.1.1)) (L : List ℕ → ℕ) (a b : List ℕ) : Prop :=
  ∃ e ∈ (callerTrace x (d a)).take (L a), range (d b).disk.dart ⊆ range e.child.dart

theorem Good.sep (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a b : List ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) : Below x d L a b ∨ Below x d L b a ∨
      ∃ S, Whole S ∧ range (d a).disk.dart ⊆ S ∧ Disjoint S (range (d b).disk.dart) := by
  rcases address_cases a b hab with ⟨i, c, rfl⟩ | ⟨i, c, rfl⟩ | ⟨c, i, j, a', b', hij, rfl, rfl⟩
  · obtain ⟨e, he, hr⟩ := h.below hA a i c hb
    exact .inl ⟨e, List.mem_of_getElem? he, hr⟩
  · obtain ⟨e, he, hr⟩ := h.below hA b i c ha
    exact .inr (.inl ⟨e, List.mem_of_getElem? he, hr⟩)
  · obtain ⟨e, he, hr⟩ := h.below hA c i a' ha
    obtain ⟨e', he', hr'⟩ := h.below hA c j b' hb
    have hc := hA.prefix c _ ha
    refine .inr (.inr ⟨range e.child.dart, ?_, hr, ?_⟩)
    · exact located_wholeSet (caller_trace_located (h.valid hA c hc).2
        (List.mem_of_mem_take (List.mem_of_getElem? he))).1
    · refine Set.disjoint_of_subset_right hr' ?_
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have hp := (P804.caller_disjoint x (d c)).sublist (List.take_sublist (L c) _)
      exact P804.pairwise_darts hp he he' hij u v hv.symm

theorem Good.keys (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a b : List ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hpa : 0 < (d a).disk.filling.1) (hpb : 0 < (d b).disk.filling.1) :
    (d a).disk.key ≠ (d b).disk.key := by
  have hdir : ∀ {a b}, Below x d L a b → (d b).disk.key ≠ (d a).disk.key := by
    rintro a b ⟨e, he, hr⟩
    obtain ⟨t, ht, hm⟩ := P804.caller_misses (List.mem_of_mem_take he)
    refine P843.Lost.key_ne ⟨t, ht, fun v hv => ?_⟩
    obtain ⟨u, hu⟩ := hr ⟨v, rfl⟩
    exact hm u (by rw [hu]; exact hv)
  rcases h.sep hA ha hb hab with hh | hh | ⟨S, -, h1, h2⟩
  · exact (hdir hh).symm
  · exact hdir hh
  · refine Ne.symm (P843.Lost.key_ne ⟨_, List.mem_of_getElem? (boundary_get (d a).disk hpa), fun v hv => ?_⟩)
    exact Set.disjoint_left.1 h2 (h1 ⟨_, rfl⟩) ⟨v, sideNumber_injective hv⟩

/-- The birth to which the list of a caller belongs. -/
theorem Good.birth (hA : IsTree A En L) (h : Good A En L src tgt o x R d) : ∀ a ∈ A, 0 < (d a).disk.filling.1 →
    ∃ b ∈ A, 0 < (d b).disk.filling.1 ∧ (d a).poolKey = (d b).disk.key ∧
      (d a).originalRim = (d b).disk.boundary.rotate (d b).sourceIndex := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro ha hp; exact ⟨[], ha, hp, by rw [h.root]; rfl, by rw [h.root]; rfl⟩
  | append_singleton a i ih =>
    intro ha hp
    obtain ⟨e, he, -, hd, -⟩ := h.event hA ha
    rcases detached_cases (x := x) (d a) e with ⟨b, hb⟩ | hb
    · exact ⟨_, ha, hp, by rw [hd, hb]; rfl, by rw [hd, hb]; rfl⟩
    · have hpa := hA.parent ha
      have ht : ((d a).target x).isSome := by
        cases ht : (d a).target x with
        | none => simp [callerTrace, ht] at he
        | some t => rfl
      have := target_perimeter (h.valid hA a hpa).1 ht
      obtain ⟨b, h1, h2, h3, h4⟩ := ih hpa (by omega)
      exact ⟨b, h1, h2, by rw [hd, hb]; exact h3, by rw [hd, hb]; exact h4⟩

theorem target_eq (c : FanCaller (ST1.representative x.1.1)) {j : ℕ} (h : targetIndex x c = some j) :
    ∃ t, c.targetAt x j = some t ∧ c.target x = some t := by
  unfold targetIndex at h
  split_ifs at h with he
  cases h
  obtain ⟨t, ht, -⟩ := Nat.find_spec he
  refine ⟨t, ht, ?_⟩
  rw [FanCaller.target, dite_eq_left he]
  exact ht

/-- Two callers with one list stop at different entries. -/
theorem Good.entries (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a b : List ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) {i j : ℕ} (hi : targetIndex x (d a) = some i) (hj : targetIndex x (d b) = some j) :
    (d a).poolKey ≠ (d b).poolKey ∨ i ≠ j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hk, rfl⟩ := hcon
  obtain ⟨t, h1, h2⟩ := target_eq _ hi
  obtain ⟨t', h1', h2'⟩ := target_eq _ hj
  have hva := h.valid hA a ha
  have hvb := h.valid hA b hb
  have hpa := target_perimeter hva.1 (by simp [h2])
  have hpb := target_perimeter hvb.1 (by simp [h2'])
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h.birth hA a ha (by omega)
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := h.birth hA b hb (by omega)
  have hpq : p = q := by
    by_contra hne
    exact h.keys hA hp1 hq1 hne hp2 hq2 (hp3.symm.trans (hk.trans hq3))
  have htt : t = t' := by
    have : (d a).targetAt x i = (d b).targetAt x i := by
      unfold FanCaller.targetAt
      rw [hk, hp4, hq4, hpq]
    rw [h1, h1'] at this
    exact Option.some.inj this
  subst htt
  obtain ⟨_, -, u, -, hu⟩ := (boundary_mem _).1 (hva.1.2.1 t (target_spec h2).1)
  obtain ⟨_, -, v, -, hv⟩ := (boundary_mem _).1 (hvb.1.2.1 t (target_spec h2').1)
  have huv : (d a).disk.dart u = (d b).disk.dart v := sideNumber_injective (hu.trans hv.symm)
  rcases h.sep hA ha hb hab with ⟨e, he, hr⟩ | ⟨e, he, hr⟩ | ⟨S, -, h3, h4⟩
  · obtain ⟨m, hm⟩ := hr ⟨v, rfl⟩
    exact caller_misses_target hva.1 h2 (List.mem_of_mem_take he) m (by rw [hm, hv])
  · obtain ⟨m, hm⟩ := hr ⟨u, rfl⟩
    exact caller_misses_target hvb.1 h2' (List.mem_of_mem_take he) m (by rw [hm, hu])
  · exact Set.disjoint_left.1 h4 (h3 ⟨u, rfl⟩) ⟨v, huv.symm⟩

/-- The chain of the caller a. -/
def links (x : FiniteSample k) (d : List ℕ → FanCaller (ST1.representative x.1.1)) (o : List ℕ → CallerCode) (a : List ℕ) :
    List (Pict (ST1.representative x.1.1) × Pict (ST1.representative x.1.1)) :=
  chain x (d a) ((o a).steps.map Prod.fst)

/-- A flag on the ring of a face step. -/
theorem Good.flag (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a : List ℕ} (ha : a ∈ A) {i : ℕ} {p}
    (hp : (links x d o a)[i]? = some p) {s runs} (hs : ((o a).steps.map Prod.fst)[i]? = some (Step.face s runs)) :
    ∃ t, loopAt p.1 = physicalLoopKey (ST1.representative x.1.1) t ∧ Sum.inl t ∈ rng p.1 ∧
      Sum.inl t ∈ range (d a).disk.dart ∧
      (∀ e ∈ (callerTrace x (d a)).take (L a), Sum.inl t ∉ range e.child.dart) ∧
      ∀ j q, i < j → (links x d o a)[j]? = some q → Sum.inl t ∉ rng q.1 := by
  obtain ⟨hv, hl⟩ := h.valid hA a ha
  obtain ⟨Q, h1, h2, -, -, h5, h6, h7⟩ := caller_chain hv hl (L a)
  rw [links, h.steps ha] at hp
  rw [h.steps ha] at hs
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := h1.ring h6 (fun p hp => (h5 p hp).2.2) i p s runs hp hs
  refine ⟨t, ht1, ht2, ?_, ?_, ?_⟩
  · rw [← h7]; exact (h1.sub h6 p (List.mem_of_getElem? hp)).1 ht2
  · intro e he
    have hm : pictOf e.child ∈ (chain x (d a) (stepsOf x (d a) (L a))).map (·.2) := by
      rw [h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
    have := ht3 q hq
    rwa [hqe] at this
  · intro j q hj hq
    rw [links, h.steps ha] at hq
    exact ht4 j q hj hq

theorem Good.rings (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a b : List ℕ} (ha : a ∈ A) (hb : b ∈ A)
    {i j : ℕ} (hij : (a, i) ≠ (b, j)) {p q} (hp : (links x d o a)[i]? = some p) (hq : (links x d o b)[j]? = some q)
    {s runs s' runs'} (hs : ((o a).steps.map Prod.fst)[i]? = some (Step.face s runs))
    (hs' : ((o b).steps.map Prod.fst)[j]? = some (Step.face s' runs')) : loopAt p.1 ≠ loopAt q.1 := by
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := h.flag hA ha hp hs
  obtain ⟨t', h1', h2', h3', h4', h5'⟩ := h.flag hA hb hq hs'
  rw [h1, h1']
  intro he
  have hdir : ∀ {a b : List ℕ} {t t' : ST1.Flag (ST4.size k)}, a ∈ A → Below x d L a b →
      (∀ e ∈ (callerTrace x (d a)).take (L a), Sum.inl t ∉ range e.child.dart) →
      Sum.inl t' ∈ range (d b).disk.dart →
      physicalLoopKey (ST1.representative x.1.1) t' = physicalLoopKey (ST1.representative x.1.1) t → False := by
    rintro a b t t' ha ⟨e, he, hr⟩ hn hm hk
    exact hn e he (located_wholeSet (caller_trace_located (h.valid hA a ha).2 (List.mem_of_mem_take he)).1 t' t (hr hm) hk)
  by_cases hab : a = b
  · subst hab
    have hne : i ≠ j := fun hh => hij (by rw [hh])
    obtain ⟨hv, hl⟩ := h.valid hA a ha
    obtain ⟨Q, -, -, -, -, h6, -⟩ := caller_chain hv hl (L a)
    rw [← h.steps ha] at h6
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h5 j q hlt hq ((h6 q (List.mem_of_getElem? hq)).1 t' t h2' he.symm)
    · exact h5' i p hlt hp ((h6 p (List.mem_of_getElem? hp)).1 t t' h2 he)
  · rcases h.sep hA ha hb hab with hh | hh | ⟨S, hS, h6, h7⟩
    · exact hdir ha hh h4 h3' he.symm
    · exact hdir hb hh h4' h3 he
    · exact Set.disjoint_left.1 h7 (hS t t' (h6 h3) he) h3'

end CriticalFK.P1595
