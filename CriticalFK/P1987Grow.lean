import CriticalFK.P1987Tree

/-! P1987: THE TWIN BLUEPRINTS CAN BE FINISHED. If B'_i runs along legal blueprints B_i with numbers which behave alike (`Tracks`), then for all large i
it can be continued to a legal blueprint with the same births and the same aims. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {E : S12.Address → Prop} {β : S12.Address → S12.Address} {ι : S12.Address → ℕ} {T : S12.Address → Set Pair}
  {B B' : ℕ → Blueprint} {W : ℕ → Views}

theorem frame_length {V : List ℕ} {s t : ℕ} (hs : s < V.length) (ht : t < V.length) (hne : t ≠ s) : (frameAt V s t).perimeter = V.length := by
  obtain ⟨a, b, -, -, h⟩ := frame_perm hs ht hne
  have := h.length_eq
  rw [this]; simp [both, SlotFrame.perimeter]

theorem zero_tied {T : Set Pair} (D : Duo T) : Tied T (fun _ => 0) fun _ => 0 :=
  D.congr _ (D.const 0) _ (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)

/-- An event over all callers. -/
theorem all_callers {p : ℕ → S12.Address → Prop} (h : ∀ a ∈ callers c, ∀ᶠ i in atTop, p i a) : ∀ᶠ i in atTop, ∀ a ∈ callers c, p i a :=
  (eventually_all_finite (callers c).finite_toSet (l := atTop) (p := fun a i => p i a)).2 h

theorem view_nil (B : Blueprint) : view' β ι B [] = rimView B.runs.length (B.sheet []).source := rfl
theorem view_zero (B : Blueprint) : view' β ι B [0] = rimView B.runs.sum (B.sheet [0]).source := by simp [view', viewF]

section
variable (H : Tracks c E β ι T B B') (hW : ∀ i, Known c β ι (B i) (W i))
include H hW

/-- The parent of a caller is a reader. -/
theorem parent_reads {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : readsTarget c b.dropLast := by
  by_contra hn
  obtain ⟨i, hi⟩ := (H.idle _ (P1596.drop_mem hb h1 h2) hn).exists
  exact (flow_of (hW i).legal).steps_ne hb h1 h2 hi.1

theorem good_root {b : S12.Address} (hb : b ∈ callers c) (he : β b = b) {p p' : ℕ → ℕ} (hp : Tied (T b) p p')
    (h1 : ∀ i, (W i).view b = rimView (p i) ((B i).sheet b).source) (h2 : ∀ i, view' β ι (B' i) b = rimView (p' i) ((B' i).sheet b).source) :
    Good c β ι T B B' W b := by
  have hlen : ∀ p i, (rimView p i).length = p := fun p i => by simp [rimView]
  have D := H.duo b
  refine ⟨?_, fun hr => ?_⟩
  · rw [he]
    exact D.congr _ hp _ (.of_forall fun i => by dsimp only; rw [h1, hlen]) (.of_forall fun i => by dsimp only; rw [h2, hlen])
  · have hr := hr.resolve_right fun h => h he
    have h3 := H.source b hb hr
    rw [he] at h3 ⊢
    have h4 := tie_lt D h3 hp (.of_forall fun i => by
      have := (flow_of (hW i).legal).place b hb
      rwa [h1, hlen] at this)
    exact (rim_alike D hp h3 h4).congr (.of_forall fun i => (h1 i).symm) (.of_forall fun i => (h2 i).symm)

/-- **All boundaries behave alike.** -/
theorem good_all : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → Good c β ι T B B' W a := by
  intro n
  induction n with
  | zero =>
    intro a hn ha
    obtain rfl := List.length_eq_zero_iff.1 hn
    have he := H.roots.1
    exact good_root H hW ha he H.ring (fun i => (hW i).legal.roots.1) fun i => view_nil _
  | succ n ih =>
    intro a hn ha
    by_cases h2 : a = [0]
    · subst h2
      have he := H.roots.2
      exact good_root H hW ha he H.ring' (fun i => (hW i).legal.roots.2.2.1) fun i => view_zero _
    · have h1 : a ≠ [] := by rintro rfl; simp at hn
      have hd := P1596.drop_mem ha h1 h2
      have hr := parent_reads H hW ha h1 h2
      obtain ⟨L, hL, hs, hk⟩ := H.strip _ hd hr
      obtain ⟨n, hn', hbo⟩ := hk a ha h1 h2 rfl
      exact (good_child H hW ha h1 h2 (walks_of H hW hr (ih _ (by simp [hn]) hd) hL hs) hs hn' hbo).1

theorem good {a : S12.Address} (ha : a ∈ callers c) : Good c β ι T B B' W a := good_all H hW _ a rfl ha

/-- Every reader has its strips and its walk. -/
theorem reader {a : S12.Address} (hr : readsTarget c a) : ∃ L : List Strip, Walks c β ι T B B' W a L ∧
    (∀ᶠ i in atTop, ((B i).sheet a).steps.map Prod.fst = left L i ∧ ((B' i).sheet a).steps.map Prod.fst = right L i) ∧
    ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → b.dropLast = a → ∃ n, Leaves T β L n b ∧
      ∀ᶠ i in atTop, (B i).born b = (left (L.take n) i).length ∧ (B' i).born b = (right (L.take n) i).length := by
  obtain ⟨L, hL, hs, hk⟩ := H.strip a (reads_mem hr) hr
  exact ⟨L, walks_of H hW hr (good H hW (reads_mem hr)) hL hs, hs, hk⟩

theorem place_all {a : S12.Address} (ha : a ∈ callers c) : ∀ᶠ i in atTop, ((B' i).sheet a).source < (view' β ι (B' i) a).length := by
  by_cases hr : readsTarget c a
  · obtain ⟨L, hw, -⟩ := reader H hW hr
    exact hw.place
  · have D := H.duo (β a)
    have h0 := zero_tied D
    filter_upwards [H.still a ha hr, tie_lt D h0 (good H hW ha).len (.of_forall fun i => ((hW i).legal.own a ha).1)] with i h1 h2
    rw [h1]; exact h2.2

theorem kids_all {b : S12.Address} (hb : b ∈ callers c) : ∀ᶠ i in atTop, b ≠ [] → b ≠ [0] →
    ∃ e : F14.Step × S08.Filling, ((B' i).sheet b.dropLast).steps[(B' i).born b]? = some e ∧
      match e.1 with
      | .face _ runs => view' β ι (B' i) b = rimView runs.sum ((B' i).sheet b).source ∧ β b = b
      | .bridge s j => if ∃ v ∈ cutView (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b)) s j, v ≠ 0
          then view' β ι (B' i) b = cutView (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) b.dropLast ((B' i).born b)) s j ∧ β b = β b.dropLast
          else view' β ι (B' i) b = rimView j ((B' i).sheet b).source ∧ β b = b := by
  by_cases h1 : b = []
  · exact .of_forall fun i h => (h h1).elim
  by_cases h2 : b = [0]
  · exact .of_forall fun i _ h => (h h2).elim
  obtain ⟨L, hw, hs, hk⟩ := reader H hW (parent_reads H hW hb h1 h2)
  obtain ⟨n, hn, hbo⟩ := hk b hb h1 h2 rfl
  filter_upwards [(good_child H hW hb h1 h2 hw hs hn hbo).2] with i hi _ _
  obtain ⟨e, he, h⟩ := hi
  rw [List.getElem?_map] at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
  exact ⟨e', he', h⟩

theorem apart_all {b b' : S12.Address} (hb : b ∈ callers c) (hb' : b' ∈ callers c) : ∀ᶠ i in atTop, b ≠ [] → b ≠ [0] → b' ≠ [] → b' ≠ [0] →
    b.dropLast = b'.dropLast → (B' i).born b = (B' i).born b' → b = b' := by
  by_cases h : b ≠ [] ∧ b ≠ [0] ∧ b' ≠ [] ∧ b' ≠ [0] ∧ b.dropLast = b'.dropLast
  swap
  · exact .of_forall fun i h1 h2 h3 h4 h5 => (h ⟨h1, h2, h3, h4, h5⟩).elim
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L, -, -, hk⟩ := reader H hW (parent_reads H hW hb h1 h2)
  obtain ⟨n, hn, hbo⟩ := hk b hb h1 h2 rfl
  obtain ⟨n', hn', hbo'⟩ := hk b' hb' h3 h4 h5.symm
  -- each jump is one step
  have one : ∀ {n b}, Leaves T β L n b → ∀ m, n < m → ∀ i, (right (L.take n) i).length < (right (L.take m) i).length := by
    intro n b hn m hm i
    have h0 : ∃ p : Strip, L[n]? = some p ∧ ∃ e, p.2 i = [e] := by
      rcases hn with ⟨s, j, j', h, -⟩ | ⟨s, r, r', h, -⟩ <;> exact ⟨_, h, _, rfl⟩
    obtain ⟨p, hp, e, he⟩ := h0
    have hp' : (L.take m)[n]? = some p := by rw [List.getElem?_take_of_lt hm]; exact hp
    have := (List.getElem?_eq_some_iff.1 (right_get hp' i he)).1
    rwa [List.take_take, min_eq_left hm.le] at this
  filter_upwards [hbo, hbo'] with i g1 g2 _ _ _ _ _ g3
  rcases lt_trichotomy n n' with h | rfl | h
  · have := one hn _ h i; omega
  · exact (hW i).legal.apart b hb b' hb' h1 h2 h3 h4 h5 (g1.1.trans g2.1.symm)
  · have := one hn' _ h i; omega

/-- For all large i the labels of the twin flow. -/
theorem flow_all : ∀ᶠ i in atTop, Flow c (B' i) ⟨view' β ι (B' i), β, aim' β ι (B' i), frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i))⟩ := by
  have hroot := (all_callers (c := c) fun a ha => place_all H hW ha)
  have haim : ∀ᶠ i in atTop, ∀ a ∈ callers c, ((B' i).sheet a).steps ≠ [] → aim' β ι (B' i) a < (view' β ι (B' i) a).length ∧
      aim' β ι (B' i) a ≠ ((B' i).sheet a).source := all_callers fun a ha => by
    by_cases hr : readsTarget c a
    · obtain ⟨L, hw, -⟩ := reader H hW hr
      filter_upwards [hw.aim] with i hi _
      obtain ⟨h1, v, -, h2⟩ := hi
      exact ⟨(List.getElem?_eq_some_iff.1 h2).1, h1⟩
    · exact (H.idle a ha hr).mono fun i hi h => (h hi.2).elim
  have hwalk : ∀ᶠ i in atTop, ∀ a ∈ callers c, ∀ (t : ℕ) (e : F14.Step × S08.Filling), ((B' i).sheet a).steps[t]? = some e →
      (lengthStep (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) a t).lengths e.1).isSome := all_callers fun a ha => by
    by_cases hr : readsTarget c a
    · obtain ⟨L, hw, hs, -⟩ := reader H hW hr
      filter_upwards [hw.legal, hs] with i h1 h2 t e he
      have h3 : (((B' i).sheet a).steps.map Prod.fst)[t]? = some e.1 := by rw [List.getElem?_map, he]; rfl
      rw [h2.2] at h3
      have := h1 t _ h3
      rwa [← h2.2] at this
    · filter_upwards [H.idle a ha hr] with i hi t e he
      rw [hi.2] at he; simp at he
  filter_upwards [hroot, haim, hwalk, all_callers fun b hb => kids_all H hW hb, all_callers fun b hb => all_callers fun b' hb' => apart_all H hW hb hb']
    with i h1 h2 h3 h4 h5
  exact ⟨⟨view_nil (β := β) (ι := ι) _, H.roots.1⟩, ⟨view_zero (β := β) (ι := ι) _, H.roots.2⟩,
    h1, h2, fun a _ => by simp [frameOf, runF], fun a ha t e he => ⟨h3 a ha t e he, frame_step he⟩, h4, h5⟩

end
end CriticalFK.P1987
