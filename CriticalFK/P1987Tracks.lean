import CriticalFK.P1987Finish
import CriticalFK.P1987Start

/-! P1987: TWO SEQUENCES OF BLUEPRINTS WITH NUMBERS WHICH BEHAVE ALIKE (`Tracks`). B_i are the blueprints of the charts x_i, B'_i those of the keys
k'_i without the entries of the loose callers. No map, no key and no scale occurs. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

/-- A pair of sequences of natural numbers in T. -/
abbrev Tied (T : Set Pair) (f f' : ℕ → ℕ) : Prop := ((fun i => (f i : ℤ), fun i => (f' i : ℤ)) : Pair) ∈ T

abbrev Strip := (ℕ → List F14.Step) × (ℕ → List F14.Step)
def left (L : List Strip) (i : ℕ) : List F14.Step := L.flatMap fun p => p.1 i
def right (L : List Strip) (i : ℕ) : List F14.Step := L.flatMap fun p => p.2 i

/-- The caller b leaves its parent at piece number n of L: a bridge, or a ring, with sizes in the group of b. -/
def Leaves (T : S12.Address → Set Pair) (β : S12.Address → S12.Address) (L : List Strip) (n : ℕ) (b : S12.Address) : Prop :=
  (∃ s, ∃ j j' : ℕ → ℕ, L[n]? = some (fun i => [.bridge s (j i)], fun i => [.bridge s (j' i)]) ∧ Tied (T (β b.dropLast)) j j' ∧ Tied (T b) j j') ∨
    ∃ s, ∃ r r' : ℕ → List ℕ, L[n]? = some (fun i => [.face s (r i)], fun i => [.face s (r' i)]) ∧ β b = b ∧ Tied (T b) (fun i => (r i).sum) fun i => (r' i).sum

/-- β births, ι entries of the readers, E callers whose rest is prescribed; T b the group of the numbers which occur on the callers with the birth b. -/
structure Tracks (c : FiniteChartCode) (E : S12.Address → Prop) (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (T : S12.Address → Set Pair)
    (B B' : ℕ → Blueprint) : Prop where
  duo : ∀ b, Duo (T b)
  roots : β [] = [] ∧ β [0] = [0]
  ring : Tied (T []) (fun i => (B i).runs.length) fun i => (B' i).runs.length
  ring' : Tied (T [0]) (fun i => (B i).runs.sum) fun i => (B' i).runs.sum
  idle : ∀ a ∈ callers c, ¬ readsTarget c a → ∀ᶠ i in atTop, ((B i).sheet a).steps = [] ∧ ((B' i).sheet a).steps = []
  source : ∀ a ∈ callers c, readsTarget c a → Tied (T (β a)) (fun i => ((B i).sheet a).source) fun i => ((B' i).sheet a).source
  still : ∀ a ∈ callers c, ¬ readsTarget c a → ∀ᶠ i in atTop, ((B' i).sheet a).source = 0
  heir : ∀ a ∈ callers c, β a ≠ a → ∀ᶠ i in atTop, ((B' i).sheet a).source = 0 ∧ ((B' i).sheet a).list = []
  entry : ∀ a ∈ callers c, readsTarget c a → ∃ v v' : ℕ → ℕ, Tied (T (β a)) v v' ∧
    ∀ᶠ i in atTop, ((B i).sheet (β a)).list[ι a]? = some (v i) ∧ ((B' i).sheet (β a)).list[ι a]? = some (v' i)
  blank : ∀ b ∈ callers c, ∀ᶠ i in atTop, ∀ j v : ℕ, ((B' i).sheet b).list[j]? = some v → v = 0 ∨ ∃ a ∈ callers c, readsTarget c a ∧ β a = b ∧ ι a = j
  strip : ∀ a ∈ callers c, readsTarget c a → ∃ L : List Strip, (∀ p ∈ L, Words (T (β a)) p.1 p.2) ∧
    (∀ᶠ i in atTop, ((B i).sheet a).steps.map Prod.fst = left L i ∧ ((B' i).sheet a).steps.map Prod.fst = right L i) ∧
    ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → b.dropLast = a → ∃ n, Leaves T β L n b ∧
      ∀ᶠ i in atTop, (B i).born b = (left (L.take n) i).length ∧ (B' i).born b = (right (L.take n) i).length
  fill : ∀ a ∈ callers c, ∀ᶠ i in atTop, ∀ (t : ℕ) (e : F14.Step × S08.Filling), ((B' i).sheet a).steps[t]? = some e →
    if t ∈ enteredOf c (B' i) a then e.2 = ⟨0, S03.pointDisk⟩ else e.2.1 = e.1.child
  /-- if the perimeters of all prescribed rests in x_i behave like f', those of the twin are f' -/
  rest : ∀ f f' : S12.Address → ℕ → ℕ, (∀ a ∈ callers c, E a → Tied (T (β a)) (f a) (f' a) ∧ ∀ᶠ i in atTop, ((B i).sheet a).rest.1 = f a i) →
    ∀ a ∈ callers c, E a → ∀ᶠ i in atTop, ((B' i).sheet a).rest.1 = f' a i

/-- What is known of the blueprints of the charts. -/
structure Known (c : FiniteChartCode) (β : S12.Address → S12.Address) (ι : S12.Address → ℕ) (B : Blueprint) (W : Views) : Prop where
  legal : Legal c B W
  birth : ∀ a ∈ callers c, W.birth a = β a
  aims : ∀ a ∈ callers c, readsTarget c a → ∃ v : ℕ, (B.sheet (β a)).list[ι a]? = some v ∧ (W.view a)[W.target a]? = some (v + 1) ∧
    ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, (B.sheet (β a)).list[i']? = some v' → ∀ r : ℕ, (W.view a)[r]? = some (v' + 1) → r = (B.sheet a).source

theorem left_cut (L : List Strip) (n i : ℕ) : left L i = left (L.take n) i ++ left (L.drop n) i := by
  rw [left, left, left, ← List.flatMap_append, List.take_append_drop]
theorem right_cut (L : List Strip) (n i : ℕ) : right L i = right (L.take n) i ++ right (L.drop n) i := by
  rw [right, right, right, ← List.flatMap_append, List.take_append_drop]

theorem left_get {L : List Strip} {n : ℕ} {p : Strip} (h : L[n]? = some p) (i : ℕ) {e : F14.Step} (he : p.1 i = [e]) :
    (left L i)[(left (L.take n) i).length]? = some e := by
  obtain ⟨hn, hp⟩ := List.getElem?_eq_some_iff.1 h
  rw [left_cut L n i, List.getElem?_append_right le_rfl, Nat.sub_self, List.drop_eq_getElem_cons hn, hp, left, List.flatMap_cons, he]; rfl
theorem right_get {L : List Strip} {n : ℕ} {p : Strip} (h : L[n]? = some p) (i : ℕ) {e : F14.Step} (he : p.2 i = [e]) :
    (right L i)[(right (L.take n) i).length]? = some e := by
  obtain ⟨hn, hp⟩ := List.getElem?_eq_some_iff.1 h
  rw [right_cut L n i, List.getElem?_append_right le_rfl, Nat.sub_self, List.drop_eq_getElem_cons hn, hp, right, List.flatMap_cons, he]; rfl

theorem idx_of {l : List ℕ} (hl : l.Nodup) {v r : ℕ} (h : l[r]? = some v) : l.idxOf v = r := by
  obtain ⟨hr, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [← e]; exact hl.idxOf_getElem r hr

theorem up_nodup (a n : ℤ) : (upL a n).Nodup :=
  (List.nodup_map_iff_inj_on List.nodup_range).2 fun r _ r' _ h => by omega

/-- The first place of a label behaves alike (the length, if the label does not occur). -/
theorem Alike.idx {T : Set Pair} (D : Duo T) {V V' : ℕ → List ℕ} (h : Alike T V V') {v v' : ℕ → ℕ} (hv : Tied T v v') :
    Tied T (fun i => (V i).idxOf (v i + 1)) fun i => (V' i).idxOf (v' i + 1) := by
  have h0 : ∀ᶠ i in atTop, 0 ≤ (v i : ℤ) ∧ 0 ≤ (v' i : ℤ) := .of_forall fun i => by omega
  -- a list without a double label
  have plain : ∀ {V V' : ℕ → List ℕ}, Alike T V V' → (∀ i, (V i).Nodup) → (∀ i, (V' i).Nodup) →
      Tied T (fun i => (V i).idxOf (v i + 1)) fun i => (V' i).idxOf (v' i + 1) := by
    intro V V' h h1 h2
    rcases h.find D hv h0 with ⟨r, r', h3, h4⟩ | h3
    · refine D.congr _ h3 _ (h4.mono fun i hi => ?_) (h4.mono fun i hi => ?_) <;> simp only at hi ⊢
      · rw [idx_of (h1 i) (by simpa using hi.2.1)]; omega
      · rw [idx_of (h2 i) (by simpa using hi.2.2)]; omega
    · refine D.congr _ (h.length D) _ (h3.mono fun i hi => ?_) (h3.mono fun i hi => ?_) <;> simp only at hi ⊢
      · rw [List.idxOf_eq_length (by simpa using hi.1)]
      · rw [List.idxOf_eq_length (by simpa using hi.2)]
  induction h with
  | nil => exact D.const 0
  | zeros h =>
    refine D.congr _ ((Alike.zeros h).length D) _ (.of_forall fun i => ?_) (.of_forall fun i => ?_) <;>
    · simp only
      rw [List.idxOf_eq_length (by simp [zeroL, List.mem_replicate])]
  | up h1 h2 h3 => exact plain (.up h1 h2 h3) (fun i => up_nodup _ _) fun i => up_nodup _ _
  | down h1 h2 h3 => exact plain (.down h1 h2 h3) (fun i => List.nodup_reverse.2 (up_nodup _ _)) fun i => List.nodup_reverse.2 (up_nodup _ _)
  | @append V V' U U' hV hU ih1 ih2 =>
    rcases hV.find D hv h0 with ⟨r, r', h3, h4⟩ | h3
    · refine D.congr _ ih1 _ (h4.mono fun i hi => ?_) (h4.mono fun i hi => ?_) <;> dsimp only
      · rw [List.idxOf_append, ite_eq_left (List.mem_of_getElem? (by simpa using hi.2.1))]
      · rw [List.idxOf_append, ite_eq_left (List.mem_of_getElem? (by simpa using hi.2.2))]
    · refine D.congr _ (D.add ih2 (hV.length D)) _ (h3.mono fun i hi => ?_) (h3.mono fun i hi => ?_) <;> dsimp only
      · rw [List.idxOf_append, ite_eq_right (by simpa using hi.1)]; push_cast; rfl
      · rw [List.idxOf_append, ite_eq_right (by simpa using hi.2)]; push_cast; rfl
  | congr _ h1 h2 ih =>
    exact D.congr _ ih _ (h1.mono fun i hi => by simp only [hi]) (h2.mono fun i hi => by simp only [hi])

theorem idx_get {l : List ℕ} {v : ℕ} (h : v ∈ l) : l[l.idxOf v]? = some v := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-- A label which occurs in x_i occurs in the twin. -/
theorem Alike.both_mem {T : Set Pair} (D : Duo T) {V V' : ℕ → List ℕ} (h : Alike T V V') {v v' : ℕ → ℕ} (hv : Tied T v v')
    (hin : ∃ᶠ i in atTop, v i + 1 ∈ V i) : ∀ᶠ i in atTop, v i + 1 ∈ V i ∧ v' i + 1 ∈ V' i := by
  rcases h.find D hv (.of_forall fun i => by omega) with ⟨r, r', h1, h2⟩ | h1
  · exact h2.mono fun i hi => ⟨List.mem_of_getElem? (by simpa using hi.2.1), List.mem_of_getElem? (by simpa using hi.2.2)⟩
  · exact (hin (h1.mono fun i hi => by simpa using hi.1)).elim

end CriticalFK.P1987
