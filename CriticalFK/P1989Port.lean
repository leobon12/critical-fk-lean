import CriticalFK.P1989All
import CriticalFK.P1649Read

/-! P1989: interfaces on which the places of marked labels settle (`Good`), after `P1649Port`; the places of the ends also settle for a list which
repeats some of its entries at its end (`Thin`, `Okay`): this occurs for a disk which is kept whole and has no allowed target. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

/-- A list without repetitions, followed by entries which it has. -/
def Thin (l : List ℕ) : Prop := ∃ a b, l = a ++ b ∧ a.Nodup ∧ ∀ z ∈ b, z ∈ a

theorem thin_of {l : List ℕ} (h : l.Nodup) : Thin l := ⟨l, [], by simp, h, by simp⟩

theorem thin_filter {p : ℕ → Prop} [DecidablePred p] {l : List ℕ} (hl : Thin l) {z : ℕ} (hz : z ∈ l) (hp : p z) :
    (l.filter (fun a => p a)).idxOf z = ((l.filter fun a => p a).toFinset.filter fun a => l.idxOf a < l.idxOf z).card := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hl
  have mem : ∀ {w}, w ∈ a ++ b → w ∈ a := fun h => (List.mem_append.1 h).elim id (hb _)
  have hz := mem hz
  rw [List.filter_append, List.idxOf_append_of_mem (List.mem_filter.2 ⟨hz, by simpa using hp⟩), P1649.idxOf_filter ha hz hp]
  congr 1
  ext w
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨.inl ⟨h1, h2⟩, by rwa [List.idxOf_append_of_mem h1, List.idxOf_append_of_mem hz]⟩
  · rintro ⟨h1, h3⟩
    have h1 : w ∈ a ∧ p w := h1.elim id fun h => ⟨hb _ h.1, h.2⟩
    rw [List.idxOf_append_of_mem h1.1, List.idxOf_append_of_mem hz] at h3
    exact ⟨h1, h3⟩

theorem place_card {bs : List (List ℕ)} {r q : ℕ} {b : Bool} (hd : Thin (bs[r]?.getD [])) (m1 : (q, b) ∈ slotsOf bs) :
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
  have e1 := thin_filter (p := (· ∈ allEnds bs)) hd hm (value_mem m1).2.2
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
    (hd : Thin (bs[r]?.getD [])) (hd' : Thin (bs'[r]?.getD []))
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
    (hd : ∀ᶠ j in atTop, Thin ((bs j)[r]?.getD []))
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


variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {t : MosaicTime} {v v' : ℕ → ℕ}

/-- What is needed of an interface along the stages. -/
structure Good (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (I : ℕ → List ℕ) : Prop where
  nodup : ∀ᶠ j in atTop, (I j).Nodup
  mem : ∀ v, Tame c Q M X v → Settles fun j => v j ∈ I j
  ord : ∀ v v', Tame c Q M X v → Tame c Q M X v' → Settles fun j => Before (I j) (v j) (v' j)
  ends : ∀ b, (∀ᶠ j in atTop, endOf (I j) b = none) ∨ ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, endOf (I j) b = some (v j)

theorem Good.congr {I J : ℕ → List ℕ} (H : Good c Q M X I) (e : ∀ᶠ j in atTop, J j = I j) : Good c Q M X J :=
  ⟨(H.nodup.and e).mono fun j h => by rw [h.2]; exact h.1, fun v hv => (H.mem v hv).congr (e.mono fun j h => by rw [h]),
    fun v v' hv hv' => (H.ord v v' hv hv').congr (e.mono fun j h => by rw [h]), fun b => (H.ends b).imp
      (fun h => (h.and e).mono fun j h => by rw [h.2]; exact h.1) fun ⟨v, hv, h⟩ => ⟨v, hv, (h.and e).mono fun j h => by rw [h.2]; exact h.1⟩⟩

theorem Good.nil : Good c Q M X fun _ => [] :=
  ⟨.of_forall fun _ => List.nodup_nil, fun _ _ => .inr (.of_forall fun _ => by simp), fun _ _ _ _ => .inr (.of_forall fun _ => by simp [Before]),
    fun b => .inl (.of_forall fun _ => by cases b <;> rfl)⟩

theorem Good.reverse {I : ℕ → List ℕ} (H : Good c Q M X I) : Good c Q M X fun j => (I j).reverse := by
  refine ⟨H.nodup.mono fun _ h => List.nodup_reverse.2 h, fun v hv => (H.mem v hv).congr (.of_forall fun _ => List.mem_reverse),
    fun v v' hv hv' => (H.ord v' v hv' hv).congr (H.nodup.mono fun j hn => ?_), fun b => (H.ends (!b)).imp (fun h => h.mono fun j h => ?_)
      fun ⟨v, hv, h⟩ => ⟨v, hv, h.mono fun j h => ?_⟩⟩
  · have key : ∀ {w}, w ∈ I j → (I j).reverse.idxOf w + (I j).idxOf w + 1 = (I j).length := by
      intro w hw
      have h1 := List.idxOf_lt_length_iff.2 hw
      have h2 : (I j).reverse[(I j).length - 1 - (I j).idxOf w]'(by rw [List.length_reverse]; omega) = w := by
        rw [List.getElem_reverse]
        simp only [show (I j).length - 1 - ((I j).length - 1 - (I j).idxOf w) = (I j).idxOf w by omega]
        exact List.getElem_idxOf h1
      have h3 := (List.nodup_reverse.2 hn).idxOf_getElem ((I j).length - 1 - (I j).idxOf w) (by rw [List.length_reverse]; omega)
      rw [h2] at h3; omega
    simp only [Before, List.mem_reverse]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a, by have := key a; have := key b; omega⟩
    · rintro ⟨b, a, c⟩; exact ⟨a, b, by have := key a; have := key b; omega⟩
  · cases b <;> simpa [endOf] using h
  · cases b <;> simpa [endOf] using h

/-- Explicit lists of marked labels. -/
theorem Good.single (C : Ctx c Q M X) (hv : Tame c Q M X v) : Good c Q M X fun j => [v j] := by
  refine ⟨.of_forall fun _ => List.nodup_singleton _, fun w hw => (hw.eq C hv).congr (.of_forall fun _ => List.mem_singleton),
    fun w w' _ _ => .inr (.of_forall fun j => ?_), fun b => .inr ⟨v, hv, .of_forall fun _ => by cases b <;> rfl⟩⟩
  rintro ⟨a, b, c⟩
  rw [List.mem_singleton.1 a, List.mem_singleton.1 b] at c; exact lt_irrefl _ c

theorem Good.pair (C : Ctx c Q M X) (hv : Tame c Q M X v) (hv' : Tame c Q M X v') (hne : ∀ᶠ j in atTop, v j ≠ v' j) :
    Good c Q M X fun j => [v j, v' j] := by
  refine ⟨hne.mono fun _ h => by simpa using h, fun w hw => ((hw.eq C hv).or (hw.eq C hv')).congr (.of_forall fun _ => by simp),
    fun w w' hw hw' => ((hw.eq C hv).and (hw'.eq C hv')).congr (hne.mono fun j h => ?_), fun b => ?_⟩
  · constructor
    · rintro ⟨a, b, c⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a b
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at c
      · exact absurd c (lt_irrefl _)
      · exact ⟨a, b⟩
      · simp [h] at c
      · exact absurd c (lt_irrefl _)
    · rintro ⟨a, b⟩
      rw [a, b]; simp [Before, h]
  · cases b
    · exact .inr ⟨v, hv, .of_forall fun _ => rfl⟩
    · exact .inr ⟨v', hv', .of_forall fun _ => rfl⟩

/-- Lists of the shape `run`. -/
theorem Good.of_run {f : ℕ → ℤ → ℕ} {A B : ℕ → ℤ} {R : ℤ → ℕ → ℕ → Prop} (hR : ∀ᶠ j in atTop, ∀ y, A j ≤ y → y < B j → ∀ w, f j y = w ↔ R y w j)
    (hi : ∀ᶠ j in atTop, ∀ y y' w, A j ≤ y → y < B j → A j ≤ y' → y' < B j → R y w j → R y' w j → y = y')
    (hmem : ∀ v, Tame c Q M X v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ R y (v j) j)
    (hord : ∀ v v', Tame c Q M X v → Tame c Q M X v' → Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ R y (v j) j ∧ R y' (v' j) j)
    (hAB : Settles fun j => A j < B j)
    (e1 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, R (A j) (v j) j)
    (e2 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, R (B j - 1) (v j) j) : Good c Q M X fun j => run (f j) (A j) (B j) := by
  have inj : ∀ᶠ j in atTop, ∀ y y', A j ≤ y → y < B j → A j ≤ y' → y' < B j → f j y = f j y' → y = y' := by
    filter_upwards [hR, hi] with j a b y y' h1 h2 h3 h4 e
    exact b y y' _ h1 h2 h3 h4 ((a y h1 h2 _).1 rfl) ((a y' h3 h4 _).1 e.symm)
  refine ⟨inj.mono fun j h => run_nodup h, fun v hv => (hmem v hv).congr (hR.mono fun j a => ?_), fun v v' hv hv' => (hord v v' hv hv').congr ((hR.and inj).mono fun j ⟨a, b⟩ => ?_), fun b => ?_⟩
  · rw [mem_run]
    exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, (a y h1 h2 _).1 h3⟩, fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, (a y h1 h2 _).2 h3⟩⟩
  · rw [run_before b]
    exact ⟨fun ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ => ⟨y, y', h1, h2, h3, h4, h5, (a y h1 h2 _).1 h6, (a y' h3 h4 _).1 h7⟩,
      fun ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ => ⟨y, y', h1, h2, h3, h4, h5, (a y h1 h2 _).2 h6, (a y' h3 h4 _).2 h7⟩⟩
  · rcases hAB with q | q
    · cases b
      · obtain ⟨v, hv, e⟩ := e1 q
        refine .inr ⟨v, hv, (e.and (q.and hR)).mono fun j ⟨e, q, a⟩ => ?_⟩
        exact run_first.trans ((ite_eq_left q).trans (congrArg some ((a _ le_rfl q _).2 e)))
      · obtain ⟨v, hv, e⟩ := e2 q
        refine .inr ⟨v, hv, (e.and (q.and hR)).mono fun j ⟨e, q, a⟩ => ?_⟩
        exact run_last.trans ((ite_eq_left q).trans (congrArg some ((a _ (by dsimp only at q; omega) (by omega) _).2 e)))
    · refine .inl (q.mono fun j q => ?_)
      cases b
      · exact run_first.trans (ite_eq_right q)
      · exact run_last.trans (ite_eq_right q)

theorem Good.of_reads {I : ℕ → List ℕ} {A B : ℕ → ℤ} {R : ℕ → ℤ → ℕ → Prop} (hR : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (R j))
    (hi : ∀ᶠ j in atTop, ∀ y y' w, A j ≤ y → y < B j → A j ≤ y' → y' < B j → R j y w → R j y' w → y = y')
    (hmem : ∀ v, Tame c Q M X v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ R j y (v j))
    (hord : ∀ v v', Tame c Q M X v → Tame c Q M X v' → Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ R j y (v j) ∧ R j y' (v' j))
    (hAB : Settles fun j => A j < B j)
    (e1 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, R j (A j) (v j))
    (e2 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, R j (B j - 1) (v j)) : Good c Q M X I :=
  (Good.of_run (f := fun j y => (I j)[(y - A j).toNat]?.getD 0) (A := A) (B := B) (R := fun y w j => R j y w) (hR.mono fun _ h => h.run.2) hi hmem hord hAB e1 e2).congr
    (hR.mono fun _ h => h.run.1)


variable (c Q M X) in
/-- `Good` for thin lists. -/
structure Okay (I : ℕ → List ℕ) : Prop where
  thin : ∀ᶠ j in atTop, Thin (I j)
  mem : ∀ v, Tame c Q M X v → Settles fun j => v j ∈ I j
  ord : ∀ v v', Tame c Q M X v → Tame c Q M X v' → Settles fun j => Before (I j) (v j) (v' j)
  ends : ∀ b, (∀ᶠ j in atTop, endOf (I j) b = none) ∨ ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, endOf (I j) b = some (v j)

theorem Good.okay {I : ℕ → List ℕ} (H : Good c Q M X I) : Okay c Q M X I := ⟨H.nodup.mono fun _ h => thin_of h, H.mem, H.ord, H.ends⟩

theorem Okay.congr {I J : ℕ → List ℕ} (H : Okay c Q M X I) (e : ∀ᶠ j in atTop, J j = I j) : Okay c Q M X J :=
  ⟨(H.thin.and e).mono fun j h => by rw [h.2]; exact h.1, fun v hv => (H.mem v hv).congr (e.mono fun j h => by rw [h]),
    fun v v' hv hv' => (H.ord v v' hv hv').congr (e.mono fun j h => by rw [h]), fun b => (H.ends b).imp
      (fun h => (h.and e).mono fun j h => by rw [h.2]; exact h.1) fun ⟨v, hv, h⟩ => ⟨v, hv, (h.and e).mono fun j h => by rw [h.2]; exact h.1⟩⟩

/-- A list whose first entry is repeated at its end. -/
theorem Good.again {I : ℕ → List ℕ} (H : Good c Q M X I) (e : ∀ᶠ j in atTop, I j ≠ []) : Okay c Q M X fun j => I j ++ (I j).head?.toList := by
  have hb : ∀ j, ∀ z ∈ (I j).head?.toList, z ∈ I j := fun j z hz => List.mem_of_mem_head? (by simpa using hz)
  have mem : ∀ {j w}, w ∈ I j ++ (I j).head?.toList ↔ w ∈ I j := fun {j w} => by
    rw [List.mem_append]; exact ⟨fun h => h.elim id (hb _ _), .inl⟩
  refine ⟨H.nodup.mono fun j h => ⟨_, _, rfl, h, hb j⟩, fun v hv => (H.mem v hv).congr (.of_forall fun j => mem),
    fun v v' hv hv' => (H.ord v v' hv hv').congr (.of_forall fun j => ?_), fun b => .inr ?_⟩
  · unfold Before
    rw [mem, mem]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [List.idxOf_append_of_mem h1, List.idxOf_append_of_mem h2]
  · rcases H.ends false with h | ⟨v, hv, h⟩
    · obtain ⟨j, h1, h2⟩ := (h.and e).exists
      exact absurd (by simpa [endOf] using h1) h2
    · refine ⟨v, hv, h.mono fun j h => ?_⟩
      have h : (I j).head? = some (v j) := h
      cases b
      · simp [endOf, List.head?_append, h]
      · simp [endOf, h]

/-- **Good interfaces have a settled signature.** -/
theorem signature_settles {bs : ℕ → List (List ℕ)} {k : ℕ} (hn : ∀ j, (bs j).length = k) (G : ∀ r < k, Okay c Q M X fun j => (bs j)[r]?.getD []) :
    Fixed fun j => portSignature (bs j) := by
  have val : ∀ s : ℕ × Bool, s.1 < k → (∀ᶠ j in atTop, Has (bs j) s) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, valueOf (bs j) s = v j := fun s hk hs => by
    rcases (G s.1 hk).ends s.2 with e | ⟨v, h1, e⟩
    · obtain ⟨j, h1, h2⟩ := (hs.and e).exists
      simp [Has, h2] at h1
    · exact ⟨v, h1, e.mono fun j e => by rw [valueOf, e]; rfl⟩
  refine signature_fixed hn fun r hr q _ last => place_fixed hn (G r hr).thin (fun s h0 => ?_) (fun s h0 hs => ?_) (fun s t h0 h0' hs ht => ?_) q last
  · rcases (G s.1 h0).ends s.2 with e | ⟨v, -, e⟩
    · exact .inr (e.mono fun j e => by simp [Has, e])
    · exact .inl (e.mono fun j e => by simp [Has, e])
  · obtain ⟨v, h1, e⟩ := val s h0 hs
    exact ((G r hr).mem v h1).congr (e.mono fun j e => by rw [e])
  · obtain ⟨v, h1, e⟩ := val s h0 hs
    obtain ⟨v', h1', e'⟩ := val t h0' ht
    exact ((G r hr).ord v v' h1 h1').congr ((e.and e').mono fun j e => by rw [e.1, e.2])

end CriticalFK.P1989
