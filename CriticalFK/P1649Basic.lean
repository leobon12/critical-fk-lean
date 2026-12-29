import CriticalFK.P965Signature

/-! P1649: properties whose truth is eventually constant, and the place of an end from orders of ends. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 P965

/-- True from some size on, or false from some size on. -/
def Settles (p : ℕ → Prop) : Prop := (∀ᶠ j in atTop, p j) ∨ ∀ᶠ j in atTop, ¬ p j

theorem Settles.of_ev {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) : Settles p := .inl h
theorem Settles.of_not {p : ℕ → Prop} (h : ∀ᶠ j in atTop, ¬ p j) : Settles p := .inr h
theorem Settles.const (a : Prop) : Settles fun _ => a := by
  by_cases h : a
  · exact .inl (.of_forall fun _ => h)
  · exact .inr (.of_forall fun _ => h)

theorem Settles.congr {p q : ℕ → Prop} (h : Settles p) (e : ∀ᶠ j in atTop, (q j ↔ p j)) : Settles q :=
  h.imp (fun h => (h.and e).mono fun _ h => h.2.2 h.1) fun h => (h.and e).mono fun _ h k => h.1 (h.2.1 k)

theorem Settles.not {p : ℕ → Prop} (h : Settles p) : Settles fun j => ¬ p j :=
  h.symm.imp id fun h => h.mono fun _ h k => k h

theorem Settles.and {p q : ℕ → Prop} (h : Settles p) (k : Settles q) : Settles fun j => p j ∧ q j := by
  rcases h with h | h
  · rcases k with k | k
    · exact .inl (h.and k)
    · exact .inr (k.mono fun _ k h => k h.2)
  · exact .inr (h.mono fun _ h k => h k.1)

theorem Settles.or {p q : ℕ → Prop} (h : Settles p) (k : Settles q) : Settles fun j => p j ∨ q j :=
  ((h.not.and k.not).not).congr (.of_forall fun j => by tauto)

/-- Settle a property in each of two settled cases. -/
theorem Settles.cases {c p : ℕ → Prop} (hc : Settles c) (h1 : (∀ᶠ j in atTop, c j) → Settles p)
    (h2 : (∀ᶠ j in atTop, ¬ c j) → Settles p) : Settles p := hc.elim h1 h2

theorem Settles.fixed {p : ℕ → Prop} (h : Settles p) : Fixed p :=
  h.elim (fun h => ⟨True, h.mono fun _ h => eq_true h⟩) fun h => ⟨False, h.mono fun _ h => eq_false h⟩

theorem Settles.of_fixed {p : ℕ → Prop} (h : Fixed p) : Settles p := by
  obtain ⟨t, h⟩ := h
  by_cases ht : t
  · exact .inl (h.mono fun j hj => by rw [hj]; exact ht)
  · exact .inr (h.mono fun j hj => by rw [hj]; exact ht)

theorem Settles.of_frequently {p : ℕ → Prop} (h : Settles p) (hf : ∃ᶠ j in atTop, p j) : ∀ᶠ j in atTop, p j :=
  h.resolve_right fun k => hf k

theorem Settles.finset {ι : Type*} (S : Finset ι) {p : ι → ℕ → Prop} (h : ∀ i ∈ S, Settles (p i)) :
    Settles fun j => ∀ i ∈ S, p i j := by
  induction S using Finset.induction_on with
  | empty => exact .inl (.of_forall fun _ _ h => absurd h (Finset.notMem_empty _))
  | insert a S _ ih =>
    refine ((h a (Finset.mem_insert_self _ _)).and (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      (.of_forall fun j => by simp)

/-! The place of an end. -/

/-- `z` stands before `z'` in the list `l`. -/
def Before (l : List ℕ) (z z' : ℕ) : Prop := z ∈ l ∧ z' ∈ l ∧ l.idxOf z < l.idxOf z'

/-- In a list without repetitions the number of an entry among the entries with a property is the number of such entries before it. -/
theorem idxOf_filter {p : ℕ → Prop} [DecidablePred p] : ∀ {l : List ℕ}, l.Nodup → ∀ {z : ℕ}, z ∈ l → p z →
    (l.filter (fun a => p a)).idxOf z = ((l.filter fun a => p a).toFinset.filter fun a => l.idxOf a < l.idxOf z).card
  | [], _, z, hz, _ => by simp at hz
  | b :: l, hl, z, hz, hp => by
    obtain ⟨hb, hl'⟩ := List.nodup_cons.1 hl
    by_cases hbz : b = z
    · subst hbz
      simp [hp]
    · have hzl : z ∈ l := (List.mem_cons.1 hz).resolve_left fun h => hbz h.symm
      have ih := idxOf_filter hl' hzl hp
      have e : ∀ a ∈ l, (b :: l).idxOf a = l.idxOf a + 1 := fun a ha =>
        List.idxOf_cons_ne _ fun h => hb (h ▸ ha)
      by_cases hpb : p b
      · have h1 : (b :: l).filter (fun a => p a) = b :: l.filter (fun a => p a) := by simp [hpb]
        rw [h1, List.idxOf_cons_ne _ hbz, ih, List.toFinset_cons, Finset.filter_insert, ite_eq_left (by
          rw [List.idxOf_cons_self, e z hzl]; exact Nat.succ_pos _), Finset.card_insert_of_notMem (by simp [hb])]
        congr 2
        refine Finset.filter_congr fun a ha => ?_
        have ha' : a ∈ l := (List.mem_filter.1 (List.mem_toFinset.1 ha)).1
        rw [e a ha', e z hzl]; omega
      · have h1 : (b :: l).filter (fun a => p a) = l.filter (fun a => p a) := by simp [hpb]
        rw [h1, ih]
        congr 1
        refine Finset.filter_congr fun a ha => ?_
        have ha' : a ∈ l := (List.mem_filter.1 (List.mem_toFinset.1 ha)).1
        rw [e a ha', e z hzl]; omega

/-- The number of values of a family on a finite set depends only on the coincidences. -/
theorem card_image_congr {σ : Type*} [DecidableEq σ] {f f' : σ → ℕ} : ∀ S : Finset σ,
    (∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ f' a = f' b) → (S.image f).card = (S.image f').card := by
  intro S h
  refine Finset.card_bij' (fun v _ => if hv : ∃ a ∈ S, f a = v then f' hv.choose else 0)
    (fun v _ => if hv : ∃ a ∈ S, f' a = v then f hv.choose else 0) ?_ ?_ ?_ ?_
  · intro v hv
    have h1 : ∃ a ∈ S, f a = v := by simpa using hv
    rw [dite_eq_left h1]
    exact Finset.mem_image_of_mem _ h1.choose_spec.1
  · intro v hv
    have h1 : ∃ a ∈ S, f' a = v := by simpa using hv
    rw [dite_eq_left h1]
    exact Finset.mem_image_of_mem _ h1.choose_spec.1
  · intro v hv
    have h1 : ∃ a ∈ S, f a = v := by simpa using hv
    simp only [dite_eq_left h1]
    have h2 : ∃ a ∈ S, f' a = f' h1.choose := ⟨_, h1.choose_spec.1, rfl⟩
    rw [dite_eq_left h2, (h _ h2.choose_spec.1 _ h1.choose_spec.1).2 h2.choose_spec.2, h1.choose_spec.2]
  · intro v hv
    have h1 : ∃ a ∈ S, f' a = v := by simpa using hv
    simp only [dite_eq_left h1]
    have h2 : ∃ a ∈ S, f a = f h1.choose := ⟨_, h1.choose_spec.1, rfl⟩
    rw [dite_eq_left h2, (h _ h2.choose_spec.1 _ h1.choose_spec.1).1 h2.choose_spec.2, h1.choose_spec.2]

/-- The end `s` exists. -/
def Has (bs : List (List ℕ)) (s : ℕ × Bool) : Prop := (endOf (bs[s.1]?.getD []) s.2).isSome

theorem place_card {bs : List (List ℕ)} {r q : ℕ} {b : Bool} (hd : (bs[r]?.getD []).Nodup) (m1 : (q, b) ∈ slotsOf bs) :
    (valueOf bs (q, b) ∉ bs[r]?.getD [] → place bs r q b = none) ∧
    (valueOf bs (q, b) ∈ bs[r]?.getD [] → ∃ A : Finset (ℕ × Bool),
      (∀ s, s ∈ A ↔ s ∈ slotsOf bs ∧ Before (bs[r]?.getD []) (valueOf bs s) (valueOf bs (q, b))) ∧
        place bs r q b = some (A.image (valueOf bs)).card) := by
  have k1 := entry_place m1 r
  dsimp only at k1
  rw [← k1]
  have hf : valueOf bs (q, b) ∈ (bs[r]?.getD []).filter (· ∈ allEnds bs) ↔ valueOf bs (q, b) ∈ bs[r]?.getD [] := by
    simp [(value_mem m1).2.2]
  refine ⟨fun hm => by rw [entry, ite_eq_right fun h => hm (hf.1 h)], fun hm => ?_⟩
  have e1 := idxOf_filter (p := (· ∈ allEnds bs)) hd hm (value_mem m1).2.2
  refine ⟨(slotsOf bs).toFinset.filter fun s => Before (bs[r]?.getD []) (valueOf bs s) (valueOf bs (q, b)),
    fun s => by rw [Finset.mem_filter, List.mem_toFinset], ?_⟩
  rw [entry, ite_eq_left (hf.2 hm)]
  refine congrArg some (Eq.trans (by congr!) (e1.trans (congrArg Finset.card ?_)))
  ext a
  rw [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, allEnds_eq,
    List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨⟨h1, s, h2, rfl⟩, h3⟩
    exact ⟨s, Finset.mem_filter.2 ⟨List.mem_toFinset.2 h2, h1, hm, h3⟩, rfl⟩
  · rintro ⟨s, h, rfl⟩
    obtain ⟨h2, h1, -, h3⟩ := Finset.mem_filter.1 h
    exact ⟨⟨h1, s, List.mem_toFinset.1 h2, rfl⟩, h3⟩

/-- The place of an end in one interface, from finitely many answers. -/
theorem place_congr {bs bs' : List (List ℕ)} (hl : bs.length = bs'.length) {r : ℕ}
    (hd : (bs[r]?.getD []).Nodup) (hd' : (bs'[r]?.getD []).Nodup)
    (h1 : ∀ s : ℕ × Bool, s.1 < bs.length → (Has bs s ↔ Has bs' s))
    (h2 : ∀ s : ℕ × Bool, s.1 < bs.length → Has bs s → (valueOf bs s ∈ bs[r]?.getD [] ↔ valueOf bs' s ∈ bs'[r]?.getD []))
    (h3 : ∀ s t : ℕ × Bool, s.1 < bs.length → t.1 < bs.length → Has bs s → Has bs t →
      (Before (bs[r]?.getD []) (valueOf bs s) (valueOf bs t) ↔ Before (bs'[r]?.getD []) (valueOf bs' s) (valueOf bs' t)))
    (q : ℕ) (b : Bool) : place bs r q b = place bs' r q b := by
  by_cases hq : q < bs.length
  swap
  · have e1 : bs[q]?.getD [] = [] := by simp [not_lt.1 hq]
    have e2 : bs'[q]?.getD [] = [] := by simp [hl ▸ not_lt.1 hq]
    cases b <;> simp [place, e1, e2, endOf]
  have hS : slotsOf bs = slotsOf bs' := by
    unfold slotsOf
    rw [← hl]
    refine List.filter_congr fun s hs => ?_
    have hq : s.1 < bs.length := by
      obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> exact List.mem_range.1 h1
    exact Bool.eq_iff_iff.2 (h1 s hq)
  by_cases hs : Has bs (q, b)
  swap
  · have hs' := (not_congr (h1 (q, b) hq)).1 hs
    have e1 : endOf (bs[q]?.getD []) b = none := by simpa [Has] using hs
    have e2 : endOf (bs'[q]?.getD []) b = none := by simpa [Has] using hs'
    simp [place, e1, e2]
  have m1 : (q, b) ∈ slotsOf bs := mem_slots.2 ⟨hq, hs⟩
  have m2 : (q, b) ∈ slotsOf bs' := hS ▸ m1
  have h2' := h2 _ hq hs
  by_cases hm : valueOf bs (q, b) ∈ bs[r]?.getD []
  swap
  · rw [(place_card hd m1).1 hm, (place_card hd' m2).1 fun h => hm (h2'.2 h)]
  obtain ⟨A, hA, e⟩ := (place_card hd m1).2 hm
  obtain ⟨A', hA', e'⟩ := (place_card hd' m2).2 (h2'.1 hm)
  obtain rfl : A = A' := by
    ext s
    rw [hA, hA', ← hS]
    refine and_congr_right fun hs' => ?_
    obtain ⟨a1, a2⟩ := mem_slots.1 hs'
    exact h3 s _ a1 hq a2 hs
  rw [e, e']
  refine congrArg some (card_image_congr _ fun s hs1 t ht1 => ?_)
  obtain ⟨hs1, hs2⟩ := (hA s).1 hs1
  obtain ⟨ht1, ht2⟩ := (hA t).1 ht1
  obtain ⟨a1, a2⟩ := mem_slots.1 hs1
  obtain ⟨b1, b2⟩ := mem_slots.1 ht1
  have g1 := h3 s t a1 b1 a2 b2
  have g2 := h3 t s b1 a1 b2 a2
  have ms' := (h2 s a1 a2).1 hs2.1
  have mt' := (h2 t b1 b2).1 ht2.1
  have eqv : ∀ {l : List ℕ} {u v : ℕ}, u ∈ l → v ∈ l → (u = v ↔ ¬ Before l u v ∧ ¬ Before l v u) := by
    intro l u v hu hv
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · subst h; simp [Before]
    · simp only [Before, hu, hv, true_and, not_lt] at h1 h2
      exact (List.idxOf_inj hu).1 (le_antisymm h2 h1)
  rw [eqv hs2.1 ht2.1, eqv ms' mt', g1, g2]

/-- **The place settles** if existence, membership and order of the ends settle. -/
theorem place_fixed {bs : ℕ → List (List ℕ)} {n : ℕ} (hn : ∀ j, (bs j).length = n) {r : ℕ}
    (hd : ∀ᶠ j in atTop, ((bs j)[r]?.getD []).Nodup)
    (h1 : ∀ s : ℕ × Bool, s.1 < n → Settles fun j => Has (bs j) s)
    (h2 : ∀ s : ℕ × Bool, s.1 < n → (∀ᶠ j in atTop, Has (bs j) s) → Settles fun j => valueOf (bs j) s ∈ (bs j)[r]?.getD [])
    (h3 : ∀ s t : ℕ × Bool, s.1 < n → t.1 < n → (∀ᶠ j in atTop, Has (bs j) s) → (∀ᶠ j in atTop, Has (bs j) t) →
      Settles fun j => Before ((bs j)[r]?.getD []) (valueOf (bs j) s) (valueOf (bs j) t))
    (q : ℕ) (b : Bool) : Fixed fun j => place (bs j) r q b := by
  let F : ℕ × Bool → ℕ → Prop := fun s j => s.1 < n → Has (bs j) s
  have key : ∀ (k : ℕ), Fixed fun j => (List.range k).map fun i => ((Has (bs j) (i, false) ∧ i < n), (Has (bs j) (i, true) ∧ i < n)) := by
    intro k
    refine Fixed.list _ fun i _ => ?_
    by_cases hi : i < n
    · exact (((h1 (i, false) hi).and (.const _)).fixed).prod (((h1 (i, true) hi).and (.const _)).fixed)
    · exact ⟨(False, False), .of_forall fun j => by simp [hi]⟩
  -- all answers at once, as one eventual statement about two stages
  have e1 : ∀ s : ℕ × Bool, ∃ a : Prop, ∀ᶠ j in atTop, s.1 < n → (Has (bs j) s ↔ a) := by
    intro s
    by_cases hs : s.1 < n
    · rcases h1 s hs with h | h
      · exact ⟨True, h.mono fun j h _ => iff_true_intro h⟩
      · exact ⟨False, h.mono fun j h _ => iff_false_intro h⟩
    · exact ⟨True, .of_forall fun j h => absurd h hs⟩
  have e2 : ∀ s : ℕ × Bool, ∃ a : Prop, ∀ᶠ j in atTop, s.1 < n → Has (bs j) s → (valueOf (bs j) s ∈ (bs j)[r]?.getD [] ↔ a) := by
    intro s
    by_cases hs : s.1 < n
    · rcases h1 s hs with h | h
      · rcases h2 s hs h with h | h
        · exact ⟨True, h.mono fun j h _ _ => iff_true_intro h⟩
        · exact ⟨False, h.mono fun j h _ _ => iff_false_intro h⟩
      · exact ⟨True, h.mono fun j h _ h' => absurd h' h⟩
    · exact ⟨True, .of_forall fun j h => absurd h hs⟩
  have e3 : ∀ s t : ℕ × Bool, ∃ a : Prop, ∀ᶠ j in atTop, s.1 < n → t.1 < n → Has (bs j) s → Has (bs j) t →
      (Before ((bs j)[r]?.getD []) (valueOf (bs j) s) (valueOf (bs j) t) ↔ a) := by
    intro s t
    by_cases hs : s.1 < n
    swap
    · exact ⟨True, .of_forall fun j h => absurd h hs⟩
    by_cases ht : t.1 < n
    swap
    · exact ⟨True, .of_forall fun j _ h => absurd h ht⟩
    rcases h1 s hs with h | h
    swap
    · exact ⟨True, h.mono fun j h _ _ h' => absurd h' h⟩
    rcases h1 t ht with k | k
    swap
    · exact ⟨True, k.mono fun j h _ _ _ h' => absurd h' h⟩
    rcases h3 s t hs ht h k with h | h
    · exact ⟨True, h.mono fun j h _ _ _ _ => iff_true_intro h⟩
    · exact ⟨False, h.mono fun j h _ _ _ _ => iff_false_intro h⟩
  choose a1 k1 using e1
  choose a2 k2 using e2
  choose a3 k3 using e3
  let S : Finset (ℕ × Bool) := Finset.range n ×ˢ Finset.univ
  have hS : ∀ {s : ℕ × Bool}, s.1 < n → s ∈ S := fun h => Finset.mem_product.2 ⟨Finset.mem_range.2 h, Finset.mem_univ _⟩
  have all := (hd.and ((Filter.eventually_all_finset S).2 fun s _ => k1 s)).and (((Filter.eventually_all_finset S).2 fun s _ => k2 s).and
    ((Filter.eventually_all_finset S).2 fun s _ => (Filter.eventually_all_finset S).2 fun t _ => k3 s t))
  obtain ⟨j₀, ⟨d0, b1⟩, b2, b3⟩ := all.exists
  refine ⟨place (bs j₀) r q b, all.mono ?_⟩
  rintro j ⟨⟨d, c1⟩, c2, c3⟩
  refine place_congr ((hn j).trans (hn j₀).symm) d d0 (fun s hs => ?_) (fun s hs h => ?_) (fun s t hs ht h h' => ?_) q b
  all_goals rw [hn] at hs
  · exact (c1 s (hS hs) hs).trans (b1 s (hS hs) hs).symm
  · have h0 := (b1 s (hS hs) hs).2 ((c1 s (hS hs) hs).1 h)
    exact (c2 s (hS hs) hs h).trans (b2 s (hS hs) hs h0).symm
  · rw [hn] at ht
    have h0 := (b1 s (hS hs) hs).2 ((c1 s (hS hs) hs).1 h)
    have h0' := (b1 t (hS ht) ht).2 ((c1 t (hS ht) ht).1 h')
    exact (c3 s (hS hs) t (hS ht) hs ht h h').trans (b3 s (hS hs) t (hS ht) hs ht h0 h0').symm

end CriticalFK.P1649
