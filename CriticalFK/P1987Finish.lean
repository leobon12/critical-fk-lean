import CriticalFK.P1987Flow

/-! P1987: THE LAST ENTRIES (one blueprint, no sequences). Given a blueprint whose walks are legal and in which every reader finds its entry, append to
the lists one entry for each loose caller and choose the rests which are free: the blueprint is legal. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

theorem disk_exists (n : ℕ) : Nonempty (S03.Disk n) := by
  have : IsProbabilityMeasure (S03.criticalDisk n) := inferInstance
  exact nonempty_of_isProbabilityMeasure (S03.criticalDisk n)

/-- B'' continues B: same steps and sources, longer lists, the same rests at the callers in E. -/
structure Agree (c : FiniteChartCode) (E : S12.Address → Prop) (B B'' : Blueprint) : Prop where
  runs : B''.runs = B.runs
  born : B''.born = B.born
  steps : ∀ a ∈ callers c, (B''.sheet a).steps = (B.sheet a).steps
  source : ∀ a ∈ callers c, (B''.sheet a).source = (B.sheet a).source
  list : ∀ a ∈ callers c, ∀ (j v : ℕ), (B.sheet a).list[j]? = some v → (B''.sheet a).list[j]? = some v
  rest : ∀ a ∈ callers c, E a → (B''.sheet a).rest = (B.sheet a).rest

/-- The frames of a caller: from its boundary, source and target along its steps. -/
def frameOf (B : Blueprint) (V : S12.Address → List ℕ) (τ : S12.Address → ℕ) (a : S12.Address) (t : ℕ) : SlotFrame :=
  runF (frameAt (V a) (B.sheet a).source (τ a)) (((B.sheet a).steps.map Prod.fst).take t)

/-- All but the entries of the loose callers and the free rests. V boundary, β birth, τ target, ι entry of a reader. -/
structure Ready (c : FiniteChartCode) (E : S12.Address → Prop) (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint)
    (V : S12.Address → List ℕ) (τ : S12.Address → ℕ) : Prop where
  ring : 0 < B.runs.length
  root : V [] = rimView B.runs.length (B.sheet []).source ∧ β [] = []
  root' : V [0] = rimView B.runs.sum (B.sheet [0]).source ∧ β [0] = [0]
  place : ∀ a ∈ callers c, (B.sheet a).source < (V a).length
  idle : ∀ a ∈ callers c, ¬ readsTarget c a → (B.sheet a).steps = []
  heir : ∀ a ∈ callers c, β a ≠ a → (B.sheet a).source = 0 ∧ (B.sheet a).list = []
  target : ∀ a ∈ callers c, readsTarget c a → τ a ≠ (B.sheet a).source ∧ ∃ v : ℕ, (B.sheet (β a)).list[ι a]? = some v ∧ (V a)[τ a]? = some (v + 1) ∧
    ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, (B.sheet (β a)).list[i']? = some v' → v' ≠ 0 → ∀ r : ℕ, (V a)[r]? = some (v' + 1) → r = (B.sheet a).source
  blank : ∀ b ∈ callers c, ∀ j v : ℕ, (B.sheet b).list[j]? = some v → v = 0 ∨ ∃ a ∈ callers c, readsTarget c a ∧ β a = b ∧ ι a = j
  walk : ∀ a ∈ callers c, ∀ (t : ℕ) (e : F14.Step × S08.Filling), (B.sheet a).steps[t]? = some e → (lengthStep (frameOf B V τ a t).lengths e.1).isSome ∧
    if t ∈ enteredOf c B a then e.2 = ⟨0, S03.pointDisk⟩ else e.2.1 = e.1.child
  kids : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ e : F14.Step × S08.Filling, (B.sheet b.dropLast).steps[B.born b]? = some e ∧
    match e.1 with
    | .face _ runs => V b = rimView runs.sum (B.sheet b).source ∧ β b = b
    | .bridge s j => if ∃ v ∈ cutView (frameOf B V τ b.dropLast (B.born b)) s j, v ≠ 0
        then V b = cutView (frameOf B V τ b.dropLast (B.born b)) s j ∧ β b = β b.dropLast
        else V b = rimView j (B.sheet b).source ∧ β b = b
  apart : ∀ b ∈ callers c, ∀ b' ∈ callers c, b ≠ [] → b ≠ [0] → b' ≠ [] → b' ≠ [0] → b.dropLast = b'.dropLast → B.born b = B.born b' → b = b'
  loose : ∀ a ∈ callers c, ¬ readsTarget c a → β a ≠ a → ∃ r w : ℕ, 0 < r ∧ (V a)[r]? = some (w + 1)
  kept : ∀ a ∈ callers c, E a → (B.sheet a).rest.1 = if (B.sheet a).steps = [] then (V a).length else (frameOf B V τ a (B.sheet a).steps.length).perimeter

variable {c : FiniteChartCode} {E : S12.Address → Prop} {β : S12.Address → S12.Address} {ι : S12.Address → ℕ} {B : Blueprint}
  {V : S12.Address → List ℕ} {τ : S12.Address → ℕ}

theorem frame_step {a : S12.Address} {t : ℕ} {e : F14.Step × S08.Filling} (he : (B.sheet a).steps[t]? = some e) :
    frameOf B V τ a (t + 1) = survivor (frameOf B V τ a t) e.1 := by
  have h : ((B.sheet a).steps.map Prod.fst)[t]? = some e.1 := by rw [List.getElem?_map, he]; rfl
  rw [frameOf, frameOf, List.take_add_one, h, Option.toList_some, runF_snoc]

/-- Places and labels on the rim of a new caller. -/
theorem rim_label {p i v : ℕ} (h : v + 1 ∈ rimView p i) : v < p := by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h
  have := Nat.mod_lt (r + p - i) (show 0 < p by have := List.mem_range.1 hr; omega)
  omega

theorem Ready.flow (H : Ready c E β ι B V τ) (σ : S12.Address → ℕ) (hσ : ∀ a ∈ callers c, readsTarget c a → σ a = τ a) :
    Flow c B ⟨V, β, σ, frameOf B V σ⟩ := by
  have hr : ∀ a ∈ callers c, (B.sheet a).steps ≠ [] → readsTarget c a := fun a ha h => by by_contra hn; exact h (H.idle a ha hn)
  have hf : ∀ a ∈ callers c, (B.sheet a).steps ≠ [] → frameOf B V σ a = frameOf B V τ a := fun a ha h => by
    funext t; rw [frameOf, frameOf, hσ a ha (hr a ha h)]
  refine ⟨H.root, H.root', H.place, fun a ha hs => ?_, fun a _ => ?_, fun a ha t e he => ?_, fun b hb h1 h2 => ?_, H.apart⟩
  · obtain ⟨h1, v, -, h2, -⟩ := H.target a ha (hr a ha hs)
    simp only [hσ a ha (hr a ha hs)]
    exact ⟨(List.getElem?_eq_some_iff.1 h2).1, h1⟩
  · simp [frameOf, runF]
  · refine ⟨?_, frame_step he⟩
    simp only [hf a ha (List.ne_nil_of_mem (List.mem_of_getElem? he))]; exact (H.walk a ha t e he).1
  · obtain ⟨e, he, h⟩ := H.kids b hb h1 h2
    refine ⟨e, he, ?_⟩
    simp only [hf _ (P1596.drop_mem hb h1 h2) (List.ne_nil_of_mem (List.mem_of_getElem? he))]; exact h

/-- The boundary of a birth is a new rim. -/
theorem Ready.rim (H : Ready c E β ι B V τ) {b : S12.Address} (hb : b ∈ callers c) (h : β b = b) : V b = rimView (V b).length (B.sheet b).source := by
  have key : ∀ {p i : ℕ}, V b = rimView p i → V b = rimView (V b).length i := fun {p i} h => by
    have : (V b).length = p := by rw [h, rimView, List.length_map, List.length_range]
    rw [this]; exact h
  by_cases h1 : b = []
  · subst h1; exact key H.root.1
  by_cases h2 : b = [0]
  · subst h2; exact key H.root'.1
  obtain ⟨p, hp⟩ := (((H.flow τ fun _ _ _ => rfl).child hb h1 h2).resolve_right fun hn => by
    have := (((H.flow τ fun _ _ _ => rfl).birth_prefix _ _ rfl (P1596.drop_mem hb h1 h2)).1).length_le
    have h3 : b = β b.dropLast := h.symm.trans hn.1
    have h4 := List.length_pos_iff.2 h1
    change (β b.dropLast).length ≤ _ at this
    rw [← h3, List.length_dropLast] at this; omega).2
  exact key hp

/-- **The blueprint can be finished.** -/
theorem Ready.finish (H : Ready c E β ι B V τ) : ∃ B'' W'', Agree c E B B'' ∧ Legal c B'' W'' ∧ (∀ a ∈ callers c, W''.birth a = β a) ∧
    ∀ a ∈ callers c, readsTarget c a → ∃ v : ℕ, (B''.sheet (β a)).list[ι a]? = some v ∧ (W''.view a)[W''.target a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, (B''.sheet (β a)).list[i']? = some v' → ∀ r : ℕ, (W''.view a)[r]? = some (v' + 1) → r = (B''.sheet a).source := by
  let isL : S12.Address → Prop := fun a => a ∈ callers c ∧ ¬ readsTarget c a ∧ β a ≠ a
  have hl : ∀ a, ∃ r w : ℕ, isL a → 0 < r ∧ (V a)[r]? = some (w + 1) := fun a => by
    by_cases h : isL a
    · obtain ⟨r, w, h'⟩ := H.loose a h.1 h.2.1 h.2.2; exact ⟨r, w, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose ρ w hw using hl
  let σ : S12.Address → ℕ := fun a => if readsTarget c a then τ a else ρ a
  have hσ : ∀ a ∈ callers c, readsTarget c a → σ a = τ a := fun a _ h => ite_eq_left h
  have F := H.flow σ hσ
  have hr : ∀ a ∈ callers c, (B.sheet a).steps ≠ [] → readsTarget c a := fun a ha h => by by_contra hn; exact h (H.idle a ha hn)
  have hf : ∀ a ∈ callers c, (B.sheet a).steps ≠ [] → frameOf B V σ a = frameOf B V τ a := fun a ha h => by
    funext t; rw [frameOf, frameOf, hσ a ha (hr a ha h)]
  let ex : S12.Address → List ℕ := fun b => (callers c).filterMap fun a => if isL a ∧ β a = b then some (w a) else none
  let per : S12.Address → ℕ := fun a => if (B.sheet a).steps = [] then (V a).length else (frameOf B V σ a (B.sheet a).steps.length).perimeter
  let B'' : Blueprint := ⟨B.runs, B.born, fun a => ⟨(B.sheet a).source, if β a = a then (B.sheet a).list ++ ex a else (B.sheet a).list, (B.sheet a).steps,
    if E a then (B.sheet a).rest else ⟨per a, (disk_exists (per a)).some⟩⟩⟩
  have hlist : ∀ a ∈ callers c, (B''.sheet (β a)).list = (B.sheet (β a)).list ++ ex (β a) := fun a ha => ite_eq_left (F.birth_self _ a rfl ha).2
  have hold : ∀ a : S12.Address, ∀ (j v : ℕ), (B.sheet a).list[j]? = some v → (B''.sheet a).list[j]? = some v := fun a j v h => by
    change (if β a = a then (B.sheet a).list ++ ex a else (B.sheet a).list)[j]? = _
    split_ifs
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    · exact h
  -- the label of the slot 0 of a birth stays at its source
  have hone : ∀ a ∈ callers c, ∀ r : ℕ, (V a)[r]? = some 1 → r = (B.sheet a).source := by
    intro a ha r h
    have hb := F.birth_self _ a rfl ha
    have hrim : V (β a) = rimView (V (β a)).length (B.sheet (β a)).source := H.rim hb.1 hb.2
    by_cases he : β a = a
    · rw [he] at hrim
      rw [hrim] at h
      exact rim_zero (H.place a ha) h
    · exfalso
      have h1 := F.descend _ a rfl ha _ hb.1 (F.birth_prefix _ a rfl ha).1 he hb.2 1 (List.mem_of_getElem? h) one_ne_zero
      refine h1.2.2 ?_
      change (V (β a))[(B.sheet (β a)).source]? = some 1
      have hp := H.place _ hb.1
      change _ < (V (β a)).length at hp
      rw [hrim, rimView, List.getElem?_map, List.getElem?_range hp, Option.map_some]
      change some (((B.sheet (β a)).source + (V (β a)).length - (B.sheet (β a)).source) % (V (β a)).length + 1) = _
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
  -- a loose caller has no callers below it
  have hleaf : ∀ a, isL a → ∀ b ∈ callers c, a <+: b → a = b := by
    intro a ha b hb hp
    by_contra hne
    have key : ∀ (n : ℕ) (b : S12.Address), b.length = n → b ∈ callers c → a <+: b → a ≠ b → False := by
      intro n
      induction n with
      | zero =>
        intro b hbn _ hp hne
        obtain rfl := List.length_eq_zero_iff.1 hbn
        exact hne (List.prefix_nil.1 hp)
      | succ n ih =>
        intro b hbn hb hp hne
        have h1 : b ≠ [] := by rintro rfl; simp at hbn
        have hlt : a.length < b.length := lt_of_le_of_ne hp.length_le fun h => hne (hp.eq_of_length h)
        have h2 : b ≠ [0] := by
          rintro rfl
          have : a = [] := List.length_eq_zero_iff.1 (by simpa using hlt)
          subst this
          exact ha.2.2 H.root.2
        have hd := P1596.drop_mem hb h1 h2
        have hp' : a <+: b.dropLast := List.prefix_of_prefix_length_le hp (List.dropLast_prefix b) (by simp; omega)
        by_cases he : a = b.dropLast
        · exact F.steps_ne hb h1 h2 (he ▸ H.idle a ha.1 ha.2.1)
        · exact ih _ (by simp [hbn]) hd hp' he
    exact key _ b rfl hb hp hne
  have hmemL : ∀ a, isL a → w a + 1 ∈ V a := fun a ha => List.mem_of_getElem? (hw a ha).2
  -- an old entry of the list is not seen by a loose caller
  have hold' : ∀ a, isL a → ∀ (j v : ℕ), (B.sheet (β a)).list[j]? = some v → v + 1 ∈ V a → False := by
    intro a ha j v hv hm
    have hb := F.birth_self _ a rfl ha.1
    rcases H.blank _ hb.1 j v hv with rfl | ⟨a', ha', hr', hb', rfl⟩
    · obtain ⟨r, hrr, e⟩ := List.getElem_of_mem hm
      have h1 := F.descend _ a rfl ha.1 _ hb.1 (F.birth_prefix _ a rfl ha.1).1 ha.2.2 hb.2 1 hm one_ne_zero
      obtain ⟨r', hr', e'⟩ := List.getElem_of_mem h1.1
      refine h1.2.2 ?_
      have := hone _ hb.1 r' (by rw [List.getElem?_eq_getElem hr', e'])
      rw [← this, List.getElem?_eq_getElem hr', e']
    · obtain ⟨-, v', h1, h2, -⟩ := H.target a' ha' hr'
      have h1 : (B.sheet (β a')).list[ι a']? = some v' := h1
      rw [hb', hv, Option.some.injEq] at h1
      subst h1
      have hm' : v + 1 ∈ V a' := List.mem_of_getElem? h2
      rcases F.nested _ a a' rfl ha.1 ha' hb'.symm _ hm hm' (Nat.succ_ne_zero _) with h | h
      · exact ha.2.1 (hleaf a ha a' ha' h ▸ hr')
      · by_cases he : a' = a
        · exact ha.2.1 (he ▸ hr')
        · refine (F.descend _ a rfl ha.1 a' ha' h he hb' _ hm (Nat.succ_ne_zero _)).2.1 ?_
          change (V a')[σ a']? = _
          rw [hσ a' ha' hr']; exact h2
  refine ⟨B'', ⟨V, β, σ, frameOf B V σ⟩, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun a _ => hold a, fun a _ h => ite_eq_left h⟩, ?_, fun _ _ => rfl, ?_⟩
  swap
  · intro a ha hra
    obtain ⟨-, v, h2, h3, h4⟩ := H.target a ha hra
    refine ⟨v, hold _ _ _ h2, ?_, fun i' hi' v' hv' r hrr => ?_⟩
    · change (V a)[σ a]? = _; rw [hσ a ha hra]; exact h3
    · have hv'' : (B.sheet (β a)).list[i']? = some v' := by
        rw [hlist a ha, List.getElem?_append_left (hi'.trans (List.getElem?_eq_some_iff.1 h2).1)] at hv'; exact hv'
      by_cases h0 : v' = 0
      · subst h0; exact hone a ha r hrr
      · exact h4 i' hi' v' hv'' h0 r hrr
  refine ⟨H.ring, ⟨H.root.1, H.root.2, H.root'.1, H.root'.2⟩, fun a ha => ⟨Nat.zero_lt_of_lt (H.place a ha), fun hb => ⟨H.place a ha, ?_⟩, fun hb => ?_⟩, ?_,
    F.start, fun a ha t e he => ?_, fun a ha => ?_, F.kids, F.apart⟩
  · -- the entries are slots of the rim
    intro v hv
    have hb : β a = a := hb
    change v ∈ (if β a = a then (B.sheet a).list ++ ex a else (B.sheet a).list) at hv
    rw [ite_eq_left hb] at hv
    have rimlt : ∀ a' ∈ callers c, β a' = a → v + 1 ∈ V a' → v < (V a).length := fun a' ha' hb' hm => by
      have h1 : v + 1 ∈ V (β a') := F.in_birth ha' hm (Nat.succ_ne_zero _)
      rw [hb', H.rim ha hb] at h1
      exact rim_label h1
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hv
      have hj' : (B.sheet a).list[j]? = some v := by rw [List.getElem?_eq_getElem hj, e]
      rcases H.blank a ha j v hj' with rfl | ⟨a', ha', hr', hb', rfl⟩
      · exact Nat.zero_lt_of_lt (H.place a ha)
      · obtain ⟨-, v', h1, h2, -⟩ := H.target a' ha' hr'
        rw [hb', hj', Option.some.injEq] at h1
        subst h1
        exact rimlt a' ha' hb' (List.mem_of_getElem? h2)
    · obtain ⟨a', ha', h1⟩ := List.mem_filterMap.1 hv
      split_ifs at h1 with h2
      rw [Option.some.injEq] at h1
      subst h1
      exact rimlt a' ha' h2.2 (hmemL a' h2.1)
  · have hb : β a ≠ a := hb
    refine ⟨(H.heir a ha hb).1, ?_⟩
    change (if β a = a then (B.sheet a).list ++ ex a else (B.sheet a).list) = []
    rw [ite_eq_right hb]; exact (H.heir a ha hb).2
  · -- the first entry which a caller may take
    intro a ha hs
    by_cases hra : readsTarget c a
    · obtain ⟨h1, v, h2, h3, h4⟩ := H.target a ha hra
      refine ⟨?_, ι a, v, hold _ _ _ h2, ?_, fun i' hi' v' hv' r hrr => ?_⟩
      · change σ a ≠ _; rw [hσ a ha hra]; exact h1
      · change (V a)[σ a]? = _; rw [hσ a ha hra]; exact h3
      · have hv'' : (B.sheet (β a)).list[i']? = some v' := by
          change (B''.sheet (β a)).list[i']? = _ at hv'
          rw [hlist a ha, List.getElem?_append_left (hi'.trans (List.getElem?_eq_some_iff.1 h2).1)] at hv'; exact hv'
        by_cases h0 : v' = 0
        · subst h0; exact hone a ha r hrr
        · exact h4 i' hi' v' hv'' h0 r hrr
    · have hLa : isL a := by
        refine ⟨ha, hra, fun hb => ?_⟩
        rcases hs with hs | hs | hs
        · exact hs (H.idle a ha hra)
        · exact hra hs
        · exact hs hb.symm
      have hs0 : (B.sheet a).source = 0 := (H.heir a ha hLa.2.2).1
      have hσa : σ a = ρ a := ite_eq_right hra
      have hex : ∃ i : ℕ, (B''.sheet (β a)).list[i]? = some (w a) := by
        have : w a ∈ (B''.sheet (β a)).list := by
          rw [hlist a ha]
          exact List.mem_append_right _ (List.mem_filterMap.2 ⟨a, ha, ite_eq_left ⟨hLa, rfl⟩⟩)
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem this
        exact ⟨i, by rw [List.getElem?_eq_getElem hi, e]⟩
      refine ⟨?_, Nat.find hex, w a, Nat.find_spec hex, ?_, fun i' hi' v' hv' r hrr => ?_⟩
      · change σ a ≠ (B.sheet a).source; rw [hσa, hs0]; exact (hw a hLa).1.ne'
      · change (V a)[σ a]? = _; rw [hσa]; exact (hw a hLa).2
      · exfalso
        have hne := Nat.find_min hex hi'
        have hm : v' + 1 ∈ V a := List.mem_of_getElem? hrr
        change (B''.sheet (β a)).list[i']? = _ at hv'
        have hmem := List.mem_of_getElem? hv'
        rw [hlist a ha] at hmem
        rcases List.mem_append.1 hmem with h1 | h1
        · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h1
          exact hold' a hLa j v' (by rw [List.getElem?_eq_getElem hj, e]) hm
        · obtain ⟨a', ha', h2⟩ := List.mem_filterMap.1 h1
          split_ifs at h2 with h3
          rw [Option.some.injEq] at h2
          have hm' : v' + 1 ∈ V a' := h2 ▸ hmemL a' h3.1
          have he : a = a' := by
            rcases F.nested _ a a' rfl ha ha' h3.2.symm _ hm hm' (Nat.succ_ne_zero _) with h | h
            · exact hleaf a hLa a' ha' h
            · exact (hleaf a' h3.1 a ha h).symm
          subst he
          exact hne (h2 ▸ hv')
  · refine ⟨(F.walk a ha t e he).1, (F.walk a ha t e he).2, (H.walk a ha t e he).2⟩
  · change (if E a then (B.sheet a).rest else (⟨per a, _⟩ : S08.Filling)).1 = per a
    split_ifs with h
    · rw [H.kept a ha h]
      by_cases h0 : (B.sheet a).steps = []
      · simp only [per, h0, ite_true]
      · simp only [per, h0, ite_false]; rw [hf a ha h0]
    · rfl

end CriticalFK.P1987
