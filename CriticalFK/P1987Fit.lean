import CriticalFK.P1987Grow

/-! P1987: THE TREE THEOREM. Blueprints which run along legal ones with numbers which behave alike can be finished to legal ones, for all large i. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {E : S12.Address → Prop} {β : S12.Address → S12.Address} {ι : S12.Address → ℕ} {T : S12.Address → Set Pair}
  {B B' : ℕ → Blueprint} {W : ℕ → Views}

section
variable (H : Tracks c E β ι T B B') (hW : ∀ i, Known c β ι (B i) (W i))
include H hW

/-- An earlier entry of the list is seen at the source only. -/
theorem early_all {a a' : S12.Address} (hr : readsTarget c a) (hr' : readsTarget c a') (hb : β a' = β a) (hi : ι a' < ι a) :
    ∀ᶠ i in atTop, ∀ v : ℕ, ((B' i).sheet (β a)).list[ι a']? = some v → v + 1 ∈ view' β ι (B' i) a →
      (view' β ι (B' i) a).idxOf (v + 1) = ((B' i).sheet a).source := by
  have ha := reads_mem hr
  have D := H.duo (β a)
  have hV := (good H hW ha).view (.inl hr)
  obtain ⟨v, v', hv, hl⟩ := H.entry a' (reads_mem hr') hr'
  rw [hb] at hv hl
  rcases hV.find D hv (.of_forall fun i => by omega) with ⟨r, r', -, h2⟩ | h1
  · have hx : ∀ᶠ i in atTop, ((W i).view a).idxOf (v i + 1) = ((B i).sheet a).source := by
      filter_upwards [hl, h2] with i h3 h4
      obtain ⟨w, -, -, h5⟩ := (hW i).aims a ha hr
      exact h5 _ hi _ h3.1 _ (idx_get (List.mem_of_getElem? (by simpa using h4.2.1)))
    filter_upwards [hl, tie_eq D (hV.idx D hv) (H.source a ha hr) hx.frequently] with i h3 h4 w hw _
    rw [h3.2, Option.some.injEq] at hw
    rw [← hw]; exact h4
  · filter_upwards [hl, h1] with i h3 h4 w hw hm
    rw [h3.2, Option.some.injEq] at hw
    rw [← hw] at hm
    exact (h4.2 (by simpa using hm)).elim

theorem target_all {a : S12.Address} (hr : readsTarget c a) : ∀ᶠ i in atTop, aim' β ι (B' i) a ≠ ((B' i).sheet a).source ∧
    ∃ v : ℕ, ((B' i).sheet (β a)).list[ι a]? = some v ∧ (view' β ι (B' i) a)[aim' β ι (B' i) a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, ((B' i).sheet (β a)).list[i']? = some v' → v' ≠ 0 → ∀ r : ℕ,
        (view' β ι (B' i) a)[r]? = some (v' + 1) → r = ((B' i).sheet a).source := by
  have ha := reads_mem hr
  obtain ⟨L, hw, -⟩ := reader H hW hr
  have hb : β a ∈ callers c := by
    rw [← (hW 0).birth a ha]; exact ((flow_of (hW 0).legal).birth_self _ a rfl ha).1
  have hE : ∀ᶠ i in atTop, ∀ a' ∈ callers c, readsTarget c a' → β a' = β a → ι a' < ι a → ∀ v : ℕ, ((B' i).sheet (β a)).list[ι a']? = some v →
      v + 1 ∈ view' β ι (B' i) a → (view' β ι (B' i) a).idxOf (v + 1) = ((B' i).sheet a).source := all_callers fun a' _ => by
    by_cases h : readsTarget c a' ∧ β a' = β a ∧ ι a' < ι a
    · exact (early_all H hW hr h.1 h.2.1 h.2.2).mono fun i hi _ _ _ => hi
    · exact .of_forall fun i h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  filter_upwards [hw.aim, H.blank _ hb, hE, flow_all H hW] with i h1 h2 h3 F
  obtain ⟨h1, v, h4, h5⟩ := h1
  refine ⟨h1, v, h4, h5, fun i' hi' v' hv' h0 r hrr => ?_⟩
  obtain ⟨a', ha', hr', hb', rfl⟩ := (h2 i' v' hv').resolve_left h0
  have hm := List.mem_of_getElem? hrr
  rw [← h3 a' ha' hr' hb' hi' v' hv' hm]
  exact nz_place (F.nodup' ha) hrr (idx_get hm) (Nat.succ_ne_zero _)

theorem loose_all {a : S12.Address} (ha : a ∈ callers c) (hb : β a ≠ a) : ∀ᶠ i in atTop, ¬ readsTarget c a →
    ∃ r w : ℕ, 0 < r ∧ (view' β ι (B' i) a)[r]? = some (w + 1) := by
  have D := H.duo (β a)
  have hV := ((good H hW ha).view (.inr hb)).drop D (D.const 1)
  have key : ∀ {V : List ℕ}, (∃ v ∈ V.drop (1 : ℤ).toNat, v ≠ 0) → ∃ r w : ℕ, 0 < r ∧ V[r]? = some (w + 1) := fun {V} ⟨v, hv, h0⟩ => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
    rw [List.getElem?_drop] at hj
    exact ⟨(1 : ℤ).toNat + j, v - 1, by simp, by rw [hj]; congr 1; omega⟩
  rcases hV.old D with h | h
  · exact h.mono fun i hi _ => key hi.2
  · exfalso
    obtain ⟨i, hi⟩ := h.exists
    have hbi := (hW i).birth a ha
    have hne : (W i).birth a ≠ a := hbi ▸ hb
    obtain ⟨h1, -, v, -, h2, -⟩ := (hW i).legal.aim a ha (.inr (.inr hne.symm))
    rw [((hW i).legal.own a ha).2.2 hne |>.1] at h1
    have h3 := hi.1 (v + 1) (List.mem_iff_getElem?.2 ⟨(W i).target a - 1, by
      rw [List.getElem?_drop, ← h2]; congr 1; simp; omega⟩)
    omega

/-- The perimeter of the rest, in x_i and along the walk of the twin. -/
theorem rest_pair {a : S12.Address} (ha : a ∈ callers c) : ∃ f f' : ℕ → ℕ, Tied (T (β a)) f f' ∧ (∀ᶠ i in atTop, ((B i).sheet a).rest.1 = f i) ∧
    ∀ᶠ i in atTop, f' i = if ((B' i).sheet a).steps = [] then (view' β ι (B' i) a).length else
      (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) a ((B' i).sheet a).steps.length).perimeter := by
  have D := H.duo (β a)
  by_cases hr : readsTarget c a
  · obtain ⟨L, hw, hs, -⟩ := reader H hW hr
    have hF := hw.frames L.length le_rfl
    simp only [List.take_length] at hF
    have ht : Tied (T (β a)) (fun i => (runF ((W i).frame a 0) (left L i)).perimeter)
        fun i => (runF (frameAt (view' β ι (B' i) a) ((B' i).sheet a).source (aim' β ι (B' i) a)) (right L i)).perimeter :=
      D.congr _ (D.shift (D.add ((hF .left).length D) ((hF .right).length D)) 2) _ (.of_forall fun i => by simp [SlotFrame.perimeter, SlotFrame.sideList])
        (.of_forall fun i => by simp [SlotFrame.perimeter, SlotFrame.sideList])
    refine ⟨_, _, ht, ?_, ?_⟩
    · filter_upwards [hs] with i h1
      have F := flow_of (hW i).legal
      rw [(hW i).legal.rest a ha, ← h1.1]
      split_ifs with h0
      · obtain ⟨v, -, h2, -⟩ := (hW i).aims a ha hr
        rw [h0, F.start a ha]
        exact (frame_length (F.place a ha) (List.getElem?_eq_some_iff.1 h2).1 ((hW i).legal.aim a ha (.inr (.inl hr))).1).symm
      · rw [F.frame_eq ha le_rfl, List.take_of_length_le (by simp)]
    · filter_upwards [hs, hw.place, hw.aim] with i h2 h3 h4
      rw [← h2.2]
      split_ifs with h0
      · obtain ⟨h4, v, -, h5⟩ := h4
        rw [h0]; exact frame_length h3 (List.getElem?_eq_some_iff.1 h5).1 h4
      · rw [frameOf, List.take_of_length_le (by simp)]
  · refine ⟨_, _, (good H hW ha).len, ?_, ?_⟩
    · filter_upwards [H.idle a ha hr] with i h1
      rw [(hW i).legal.rest a ha, ite_eq_left h1.1]
    · filter_upwards [H.idle a ha hr] with i h2
      rw [ite_eq_left h2.2]

theorem kept_all {a : S12.Address} (ha : a ∈ callers c) (hE : E a) : ∀ᶠ i in atTop, ((B' i).sheet a).rest.1 =
    if ((B' i).sheet a).steps = [] then (view' β ι (B' i) a).length else
      (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) a ((B' i).sheet a).steps.length).perimeter := by
  have key := fun b : S12.Address => fun hb : b ∈ callers c => rest_pair H hW hb
  choose! f f' h1 h2 h3 using key
  filter_upwards [H.rest f f' (fun b hb _ => ⟨h1 b hb, h2 b hb⟩) a ha hE, h3 a ha] with i g1 g2
  rw [g1, g2]

theorem ready_all : ∀ᶠ i in atTop, Ready c E β ι (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) := by
  have h0 := zero_tied (H.duo [])
  have e1 : ∀ᶠ i in atTop, ∀ a ∈ callers c, ¬ readsTarget c a → ((B' i).sheet a).steps = [] := all_callers fun a ha => by
    by_cases hr : readsTarget c a
    · exact .of_forall fun i h => (h hr).elim
    · exact (H.idle a ha hr).mono fun i hi _ => hi.2
  have e2 : ∀ᶠ i in atTop, ∀ a ∈ callers c, β a ≠ a → ((B' i).sheet a).source = 0 ∧ ((B' i).sheet a).list = [] := all_callers fun a ha => by
    by_cases hr : β a = a
    · exact .of_forall fun i h => (h hr).elim
    · exact (H.heir a ha hr).mono fun i hi _ => hi
  have e3 := all_callers (c := c) (p := fun i a => readsTarget c a → aim' β ι (B' i) a ≠ ((B' i).sheet a).source ∧
    ∃ v : ℕ, ((B' i).sheet (β a)).list[ι a]? = some v ∧ (view' β ι (B' i) a)[aim' β ι (B' i) a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, ((B' i).sheet (β a)).list[i']? = some v' → v' ≠ 0 → ∀ r : ℕ,
        (view' β ι (B' i) a)[r]? = some (v' + 1) → r = ((B' i).sheet a).source) fun a _ => by
    by_cases hr : readsTarget c a
    · exact (target_all H hW hr).mono fun i hi _ => hi
    · exact .of_forall fun i h => (hr h).elim
  have e4 := all_callers (c := c) (p := fun i a => ¬ readsTarget c a → β a ≠ a →
    ∃ r w : ℕ, 0 < r ∧ (view' β ι (B' i) a)[r]? = some (w + 1)) fun a ha => by
    by_cases hr : β a = a
    · exact .of_forall fun i _ h => (h hr).elim
    · exact (loose_all H hW ha hr).mono fun i hi h _ => hi h
  have e5 := all_callers (c := c) (p := fun i a => E a → ((B' i).sheet a).rest.1 =
    if ((B' i).sheet a).steps = [] then (view' β ι (B' i) a).length else
      (frameOf (B' i) (view' β ι (B' i)) (aim' β ι (B' i)) a ((B' i).sheet a).steps.length).perimeter) fun a ha => by
    by_cases hr : E a
    · exact (kept_all H hW ha hr).mono fun i hi _ => hi
    · exact .of_forall fun i h => (hr h).elim
  filter_upwards [flow_all H hW, tie_lt (H.duo []) h0 H.ring (.of_forall fun i => (hW i).legal.ring), e1, e2, e3, e4, e5,
    all_callers H.blank, all_callers H.fill] with i F g0 g1 g2 g3 g4 g5 g6 g7
  exact ⟨g0.2, F.root, F.root', F.place, g1, g2, g3, g6, fun a ha t e he => ⟨(F.walk a ha t e he).1, g7 a ha t e he⟩, F.kids, F.apart, g4, g5⟩

/-- **The tree theorem.** -/
theorem tree : ∀ᶠ i in atTop, ∃ B'' W'', Agree c E (B' i) B'' ∧ Legal c B'' W'' ∧ (∀ a ∈ callers c, W''.birth a = β a) ∧
    ∀ a ∈ callers c, readsTarget c a → ∃ v : ℕ, (B''.sheet (β a)).list[ι a]? = some v ∧ (W''.view a)[W''.target a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < ι a → ∀ v' : ℕ, (B''.sheet (β a)).list[i']? = some v' → ∀ r : ℕ, (W''.view a)[r]? = some (v' + 1) → r = (B''.sheet a).source :=
  (ready_all H hW).mono fun _ hi => hi.finish

end
end CriticalFK.P1987
