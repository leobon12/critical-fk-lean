import CriticalFK.I01DefsChartCompiler

/-! P965: the boundary signatures of a chart are functions of finitely many small readings: the place of every named
end in every interface, and one signature for every pair of a creating and a consuming interface. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P965
open I01

/-- Constant from some size on. -/
def Fixed {α : Type*} (f : ℕ → α) : Prop := ∃ t, ∀ᶠ j in atTop, f j = t

theorem Fixed.const {α : Type*} (a : α) : Fixed fun _ => a := ⟨a, .of_forall fun _ => rfl⟩

theorem Fixed.map {α β : Type*} {f : ℕ → α} (h : Fixed f) (g : α → β) : Fixed fun j => g (f j) :=
  let ⟨t, h⟩ := h; ⟨g t, h.mono fun _ h => congrArg g h⟩

theorem Fixed.prod {α β : Type*} {f : ℕ → α} {g : ℕ → β} (hf : Fixed f) (hg : Fixed g) : Fixed fun j => (f j, g j) :=
  let ⟨s, hf⟩ := hf; let ⟨t, hg⟩ := hg; ⟨(s, t), (hf.and hg).mono fun _ h => Prod.ext h.1 h.2⟩

theorem Fixed.list {α β : Type*} {f : α → ℕ → β} : ∀ l : List α, (∀ a ∈ l, Fixed (f a)) → Fixed fun j => l.map (f · j)
  | [], _ => .const []
  | a :: l, h => ((h a (by simp)).prod (Fixed.list l fun b hb => h b (by simp [hb]))).map fun q => q.1 :: q.2

theorem Fixed.of_eventually {α : Type*} {f g : ℕ → α} (h : Fixed f) (hg : ∀ᶠ j in atTop, g j = f j) : Fixed g :=
  let ⟨t, h⟩ := h; ⟨t, (h.and hg).mono fun _ h => h.2.trans h.1⟩

/-- First or last label of an interface. -/
def endOf (a : List ℕ) (last : Bool) : Option ℕ := if last then a.getLast? else a.head?

def allEnds (bs : List (List ℕ)) : List ℕ := (bs.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup

/-- The place of the end `(q,last)` among the named labels of the interface `r`. -/
def place (bs : List (List ℕ)) (r q : ℕ) (last : Bool) : Option ℕ :=
  (endOf (bs[q]?.getD []) last).bind fun z =>
    let named := (bs[r]?.getD []).filter (· ∈ allEnds bs)
    if z ∈ named then some (named.idxOf z) else none

/-- Two families of values with the same coincidences have the same list without repetitions, read by any reader. -/
theorem dedup_read {σ β : Type*} {f f' : σ → ℕ} {g g' : ℕ → β} : ∀ l : List σ,
    (∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ f' a = f' b) → (∀ a ∈ l, g (f a) = g' (f' a)) →
    ((l.map f).dedup).map g = ((l.map f').dedup).map g'
  | [], _, _ => rfl
  | a :: l, h, hg => by
    have ih := dedup_read l (fun b hb c hc => h b (by simp [hb]) c (by simp [hc])) (fun b hb => hg b (by simp [hb]))
    have hm : f a ∈ l.map f ↔ f' a ∈ l.map f' := by
      simp only [List.mem_map]
      exact exists_congr fun b => and_congr_right fun hb => h b (by simp [hb]) a (by simp)
    by_cases h1 : f a ∈ l.map f
    · rw [List.map_cons, List.map_cons, List.dedup_cons_of_mem h1, List.dedup_cons_of_mem (hm.1 h1), ih]
    · rw [List.map_cons, List.map_cons, List.dedup_cons_of_notMem h1, List.dedup_cons_of_notMem (fun h => h1 (hm.2 h)),
        List.map_cons, List.map_cons, ih, hg a (by simp)]

/-- The ends which exist, as numbers `(interface, last?)`. -/
def slotsOf (bs : List (List ℕ)) : List (ℕ × Bool) :=
  ((List.range bs.length).flatMap fun q => [(q, false), (q, true)]).filter
    fun s => (endOf (bs[s.1]?.getD []) s.2).isSome

theorem mem_slots {bs : List (List ℕ)} {s : ℕ × Bool} :
    s ∈ slotsOf bs ↔ s.1 < bs.length ∧ (endOf (bs[s.1]?.getD []) s.2).isSome := by
  obtain ⟨q, b⟩ := s
  simp only [slotsOf, List.mem_filter, List.mem_flatMap, List.mem_range]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨q, h, by cases b <;> simp⟩⟩
  rintro ⟨a, h, h'⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h'
  rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact h

def valueOf (bs : List (List ℕ)) (s : ℕ × Bool) : ℕ := (endOf (bs[s.1]?.getD []) s.2).getD 0

theorem allEnds_eq (bs : List (List ℕ)) : allEnds bs = ((slotsOf bs).map (valueOf bs)).dedup := by
  have key : ∀ a : List ℕ, ∀ q, bs[q]?.getD [] = a →
      (([(q, false), (q, true)] : List (ℕ × Bool)).filter fun s => (endOf (bs[s.1]?.getD []) s.2).isSome).map (valueOf bs) =
        a.head?.toList ++ a.getLast?.toList := by
    intro a q ha
    cases h1 : a.head? <;> cases h2 : a.getLast? <;> simp [List.filter, valueOf, endOf, ha, h1, h2]
  have h : bs = (List.range bs.length).map fun q => bs[q]?.getD [] := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [h1]
  unfold allEnds slotsOf
  rw [List.filter_flatMap, List.map_flatMap]
  conv_lhs => rw [h, List.flatMap_map]
  congr 2
  funext q
  exact (key _ q rfl).symm

theorem value_mem {bs : List (List ℕ)} {s : ℕ × Bool} (h : s ∈ slotsOf bs) :
    endOf (bs[s.1]?.getD []) s.2 = some (valueOf bs s) ∧ valueOf bs s ∈ bs[s.1]?.getD [] ∧ valueOf bs s ∈ allEnds bs := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_slots.1 h).2
  have hv : valueOf bs s = z := by simp [valueOf, hz]
  refine ⟨by rw [hv, hz], ?_, ?_⟩
  · rw [hv]
    unfold endOf at hz
    split_ifs at hz
    · exact List.mem_of_getLast? hz
    · exact List.mem_of_head? hz
  · rw [allEnds_eq, List.mem_dedup]
    exact List.mem_map_of_mem h

/-- One entry of the signature. -/
def entry (bs : List (List ℕ)) (a : List ℕ) (z : ℕ) : Option ℕ :=
  if z ∈ a.filter (· ∈ allEnds bs) then some ((a.filter (· ∈ allEnds bs)).idxOf z) else none

theorem entry_place {bs : List (List ℕ)} {s : ℕ × Bool} (h : s ∈ slotsOf bs) (r : ℕ) :
    entry bs (bs[r]?.getD []) (valueOf bs s) = place bs r s.1 s.2 := by
  simp only [entry, place, (value_mem h).1, Option.bind_some]

theorem signature_eq (bs : List (List ℕ)) :
    portSignature bs = bs.map fun a => (allEnds bs).map (entry bs a) := rfl

theorem place_self {bs : List (List ℕ)} (q : ℕ) (b : Bool) (hq : q < bs.length) :
    (place bs q q b).isSome = (endOf (bs[q]?.getD []) b).isSome := by
  cases h : endOf (bs[q]?.getD []) b with
  | none => simp [place, h]
  | some z =>
    have hs : (q, b) ∈ slotsOf bs := mem_slots.2 ⟨hq, by simp [h]⟩
    obtain ⟨h1, h2, h3⟩ := value_mem hs
    rw [← entry_place hs q, entry, ite_eq_left (List.mem_filter.2 ⟨h2, by simpa using h3⟩)]
    rfl

theorem same_value {bs : List (List ℕ)} {s t : ℕ × Bool} (hs : s ∈ slotsOf bs) (ht : t ∈ slotsOf bs) :
    valueOf bs s = valueOf bs t ↔ place bs s.1 s.1 s.2 = place bs s.1 t.1 t.2 := by
  rw [← entry_place hs, ← entry_place ht]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  obtain ⟨-, h2, h3⟩ := value_mem hs
  have hm : valueOf bs s ∈ (bs[s.1]?.getD []).filter (· ∈ allEnds bs) := List.mem_filter.2 ⟨h2, by simpa using h3⟩
  unfold entry at h
  rw [ite_eq_left hm] at h
  split_ifs at h with h4
  exact (List.idxOf_inj hm).1 (Option.some.inj h)

/-- **The places determine the port signature.** -/
theorem signature_congr {bs bs' : List (List ℕ)} (hl : bs.length = bs'.length)
    (h : ∀ r < bs.length, ∀ q < bs.length, ∀ b, place bs r q b = place bs' r q b) :
    portSignature bs = portSignature bs' := by
  have hslots : slotsOf bs = slotsOf bs' := by
    unfold slotsOf
    rw [← hl]
    refine List.filter_congr fun s hs => ?_
    have hq : s.1 < bs.length := by
      obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> exact List.mem_range.1 h1
    rw [← place_self s.1 s.2 hq, ← place_self s.1 s.2 (hl ▸ hq), h _ hq _ hq]
  rw [signature_eq, signature_eq]
  apply List.ext_getElem (by simp [hl])
  intro r h1 h2
  have hr : r < bs.length := by simpa using h1
  have hr' : r < bs'.length := hl ▸ hr
  simp only [List.getElem_map, allEnds_eq bs, allEnds_eq bs', ← hslots]
  have hp : ∀ s ∈ slotsOf bs, s.1 < bs.length := fun s hs => (mem_slots.1 hs).1
  refine dedup_read _ (fun s hs t ht => ?_) fun s hs => ?_
  · rw [same_value hs ht, same_value (hslots ▸ hs) (hslots ▸ ht), h _ (hp s hs) _ (hp s hs), h _ (hp s hs) _ (hp t ht)]
  · have e1 := entry_place hs r
    have e2 := entry_place (hslots ▸ hs : s ∈ slotsOf bs') r
    rw [List.getElem?_eq_getElem hr] at e1
    rw [List.getElem?_eq_getElem hr'] at e2
    exact e1.trans ((h _ hr _ (hp s hs) _).trans e2.symm)

theorem signature_fixed {bs : ℕ → List (List ℕ)} {n : ℕ} (hn : ∀ j, (bs j).length = n)
    (h : ∀ r < n, ∀ q < n, ∀ b, Fixed fun j => place (bs j) r q b) : Fixed fun j => portSignature (bs j) := by
  have H : Fixed fun j => (List.range n).map fun r => (List.range n).map fun q => (place (bs j) r q false, place (bs j) r q true) :=
    .list _ fun r hr => .list _ fun q hq =>
      (h r (List.mem_range.1 hr) q (List.mem_range.1 hq) _).prod (h r (List.mem_range.1 hr) q (List.mem_range.1 hq) _)
  obtain ⟨t, ht⟩ := H
  obtain ⟨j₀, h0⟩ := ht.exists
  refine ⟨portSignature (bs j₀), ht.mono fun j hj => signature_congr ((hn j).trans (hn j₀).symm) fun r hr q hq b => ?_⟩
  rw [hn] at hr hq
  have e := hj.trans h0.symm
  have e1 := List.map_inj_left.1 (List.map_inj_left.1 e r (List.mem_range.2 hr)) q (List.mem_range.2 hq)
  cases b
  · exact (Prod.ext_iff.1 e1).1
  · exact (Prod.ext_iff.1 e1).2

end CriticalFK.P965
