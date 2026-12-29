import CriticalFK.P1980Births
import CriticalFK.P1980Fill

/-! P1980: what is asked of a caller and of all callers below it, and the rules for the children of a legal chart. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595 P1893
open P1302 (callers)

variable (c : FiniteChartCode) (B : Blueprint) (W : Views)

/-- The caller d has the prescribed code, birth, list and target. -/
structure Node {k : ℕ} (x : FiniteSample k) (a : S12.Address) (d : FanCaller (ST1.representative x.1.1)) : Prop where
  code : P1302.codeOf x d (B.sheet a).steps.length (enteredOf c B a) true false =
      ⟨(W.view a).length, if d.fresh = true then some (B.sheet a).source else none, none, (B.sheet a).steps, (B.sheet a).rest, enteredOf c B a⟩
  fresh : d.fresh = true ↔ W.birth a = a
  slots : d.fresh = true → P1920.slotsOf x d (B.sheet a).list.length = (B.sheet a).list
  target : (B.sheet a).steps ≠ [] ∨ H22.Shows c a (W.birth a) → d.disk.boundary.idxOf ((d.target x).getD d.active) = W.target a

/-- b is a child of a. -/
def Kid (b a : S12.Address) : Prop := b ∈ callers c ∧ b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a

/-- The caller d and all callers below it are as prescribed. -/
inductive Tree {k : ℕ} (x : FiniteSample k) : S12.Address → FanCaller (ST1.representative x.1.1) → Prop
  | mk (a d) (E : S12.Address → PeelEvent (ST1.representative x.1.1)) (node : Node c B W x a d)
      (event : ∀ b, Kid c b a → (callerTrace x d)[B.born b]? = some (E b))
      (kids : ∀ b, Kid c b a → Tree x b (detachedCaller x d (E b))) : Tree x a d

variable {c B W}

theorem mem_enter {a : S12.Address} {t : ℕ} : t ∈ enteredOf c B a ↔ ∃ b, Kid c b a ∧ B.born b = t := by
  unfold enteredOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, h⟩
    split_ifs at h with h1
    exact ⟨b, ⟨hb, h1⟩, Option.some.inj h⟩
  · rintro ⟨b, ⟨hb, h1⟩, rfl⟩
    exact ⟨b, hb, by rw [ite_eq_left h1]⟩

theorem cut_length {w : SlotFrame} {s : Side} {j : ℕ} (h : j ≤ (w.sideList s).length) : (cutView w s j).length = j := by
  cases s <;> simp only [cutView, SlotFrame.sideList, List.length_take, List.length_reverse, List.length_drop] at h ⊢ <;> omega

variable (H : Legal c B W)
include H

/-- The step at which a child leaves, and its boundary. -/
theorem kid_data {a b : S12.Address} (h : Kid c b a) : ∃ e : Step × Filling, (B.sheet a).steps[B.born b]? = some e ∧ (W.view b).length = e.1.child ∧
    ((∃ s runs, e.1 = .face s runs ∧ W.birth b = b ∧ W.view b = rimView (W.view b).length (B.sheet b).source) ∨
     ∃ s j, e.1 = .bridge s j ∧ (((∃ v ∈ cutView (W.frame a (B.born b)) s j, v ≠ 0) ∧ W.view b = cutView (W.frame a (B.born b)) s j ∧ W.birth b = W.birth a) ∨
        (¬ (∃ v ∈ cutView (W.frame a (B.born b)) s j, v ≠ 0) ∧ W.birth b = b ∧ W.view b = rimView (W.view b).length (B.sheet b).source))) := by
  obtain ⟨hb, h1, h2, rfl⟩ := h
  have hlen : ∀ p i, (rimView p i).length = p := fun p i => by simp [rimView]
  obtain ⟨⟨st, D⟩, h3, h4⟩ := H.kids b hb h1 h2
  refine ⟨_, h3, ?_⟩
  have hpa := P1596.drop_mem hb h1 h2
  cases st with
  | face s runs =>
    dsimp only at h4 ⊢
    refine ⟨by rw [h4.1, hlen]; rfl, .inl ⟨s, runs, rfl, h4.2, ?_⟩⟩
    rw [h4.1, hlen]
  | bridge s j =>
    dsimp only at h4 ⊢
    split_ifs at h4 with h5
    · obtain ⟨g1, -⟩ := H.walk _ hpa _ _ h3
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 g1
      have g2 := (P480.step_perimeter hc').1
      refine ⟨?_, .inr ⟨s, j, rfl, .inl ⟨h5, h4⟩⟩⟩
      rw [h4.1, cut_length]
      · rfl
      · cases s <;> simp only [SlotFrame.lengths, SideLengths.get] at g2 <;> simp only [SlotFrame.sideList] <;> omega
    · refine ⟨by rw [h4.1, hlen]; rfl, .inr ⟨s, j, rfl, .inr ⟨h5, h4.2, ?_⟩⟩⟩
      rw [h4.1, hlen]

theorem birth_le : ∀ (n : ℕ) (a : S12.Address), a ∈ callers c → a.length = n → (W.birth a).length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro a ha hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    rw [H.roots.2.1]; rfl
  | succ n ih =>
    intro a ha hn
    by_cases h0 : a = [0]
    · subst h0; rw [H.roots.2.2.2]; exact hn.le
    have h1 : a ≠ [] := by rintro rfl; simp at hn
    obtain ⟨e, -, -, h⟩ := kid_data H (a := a.dropLast) ⟨ha, h1, h0, rfl⟩
    have h2 := ih a.dropLast (P1596.drop_mem ha h1 h0) (by simp [hn])
    rcases h with ⟨_, _, -, h, -⟩ | ⟨_, _, -, ⟨-, -, h⟩ | ⟨-, h, -⟩⟩
    · rw [h]; exact hn.le
    · rw [h]; omega
    · rw [h]; exact hn.le

theorem birth_other {a b : S12.Address} (h : Kid c b a) (h' : W.birth b = W.birth a) : W.birth b ≠ b := by
  intro hh
  obtain ⟨hb, h1, h2, rfl⟩ := h
  have := birth_le H _ _ (P1596.drop_mem hb h1 h2) rfl
  rw [← h', hh, List.length_dropLast] at this
  have := List.length_pos_of_ne_nil h1
  omega

/-- A birth of a legal chart has the view of a rim. -/
theorem birth_view {a : S12.Address} (ha : a ∈ callers c) (h : W.birth a = a) : W.view a = rimView (W.view a).length (B.sheet a).source := by
  have hlen : ∀ p i, (rimView p i).length = p := fun p i => by simp [rimView]
  by_cases h1 : a = []
  · subst h1; rw [H.roots.1, hlen]
  by_cases h2 : a = [0]
  · subst h2; rw [H.roots.2.2.1, hlen]
  obtain ⟨e, -, -, hh⟩ := kid_data H (a := a.dropLast) ⟨ha, h1, h2, rfl⟩
  rcases hh with ⟨_, _, -, -, hh⟩ | ⟨_, _, -, ⟨-, -, hh⟩ | ⟨-, -, hh⟩⟩
  · exact hh
  · exact absurd h (birth_other H ⟨ha, h1, h2, rfl⟩ hh)
  · exact hh
omit H

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

theorem slots_ready {u : Seeds} {d : FanCaller (ST1.representative y.1)} {a : S12.Address} (h : Ready B W u d a) (hf : d.fresh = true) :
    P1920.slotsOf (k:=k) (y,u) d (B.sheet a).list.length = (B.sheet a).list := by
  refine List.ext_getElem (by simp [P1920.slotsOf]) fun j h1 h2 => ?_
  have hb := h.fresh.1 hf
  obtain ⟨t, g1, g2⟩ := h.list j _ (by rw [hb]; exact List.getElem?_eq_getElem h2)
  obtain ⟨g3, rfl⟩ := List.getElem?_eq_some_iff.1 g2
  simp only [P1920.slotsOf, List.getElem_map, List.getElem_range, g1, Option.map_some, Option.getD_some]
  exact h.nodup.idxOf_getElem _ g3

/-- **The child of a caller is as prescribed**, if a fresh one would be. -/
theorem kid_ready (H : Legal c B W) {u : Seeds} {d : FanCaller (ST1.representative y.1)} {a b : S12.Address} (h : Ready B W u d a) (hb : Kid c b a)
    {p : PeelEvent (ST1.representative y.1)} (hp : p ∈ callerTrace (k:=k) (y,u) d) {e : Step × Filling}
    (he : (B.sheet a).steps[B.born b]? = some e) (hs : p.step = e.1) (hl : p.child.filling.1 = (W.view b).length)
    (hv : ∀ s j, p.step = .bridge s j → p.child.boundary.map (lab d) = cutView (W.frame a (B.born b)) s j)
    (hf : W.birth b = b → ∀ pos, Ready (k:=k) B W u (freshCaller (k:=k) (y,u) p.child pos) b) :
    Ready (k:=k) B W u (detachedCaller (k:=k) (y,u) d p) b := by
  have hval := P656.detached_valid (x := (y,u)) hp
  obtain ⟨e', he', -, hk⟩ := kid_data H hb
  obtain rfl := Option.some.inj (he.symm.trans he')
  unfold detachedCaller at hval ⊢
  rcases hk with ⟨s, runs, h1, h2, -⟩ | ⟨s, j, h1, hk⟩
  · rw [hs, h1]; exact hf h2 true
  · have hv := hv s j (hs.trans h1)
    rw [hs, h1] at hval ⊢
    have hel : (d.eligible.filter (· ∈ p.child.boundary) = []) ↔ ¬ ∃ v ∈ cutView (W.frame a (B.born b)) s j, v ≠ 0 := by
      rw [← hv, List.filter_eq_nil_iff]
      simp only [List.mem_map, decide_eq_true_eq]
      constructor
      · rintro h0 ⟨_, ⟨t, ht, rfl⟩, hne⟩
        refine h0 t ?_ ht
        by_contra hno; exact hne (by simp [lab, hno])
      · intro h0 t ht ht'
        exact h0 ⟨_, ⟨t, ht', rfl⟩, by simp [lab, ht]⟩
    dsimp only at hval ⊢
    rcases hk with ⟨h2, h3, h4⟩ | ⟨h2, h3, -⟩
    · have h5 := birth_other H hb h4
      rw [ite_eq_right fun hh => hel.1 hh h2] at hval ⊢
      obtain ⟨g1, -, g2⟩ := H.own b hb.1
      refine ⟨hval, ?_, (g2 h5).1.symm, ⟨fun hh => (by cases hh), fun hh => absurd hh h5⟩, ?_, h.nodup, ?_, ?_⟩
      · change 0 < p.child.boundary.length
        rw [boundary_length, hl]; exact g1
      · rw [h3, ← hv]
        refine List.map_congr_left fun t ht => ?_
        simp [lab, ht]
      · intro t ht; exact h.old t (List.mem_of_mem_filter ht)
      · intro j v hj
        rw [h4] at hj
        exact h.list j v hj
    · rw [ite_eq_left (hel.2 h2)]; exact hf h3 false

end CriticalFK.P1980
