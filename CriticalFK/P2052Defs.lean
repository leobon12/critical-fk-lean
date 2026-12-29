import CriticalFK.P2052Repair
import CriticalFK.P2051Join
import CriticalFK.P2046Goals

/-! P2052, notions of the plan of the repaired `P1856.Gap8`. `Same`: a slot is filled by the same place in both scenes. `Linked`: the pieces are in the same order. A slot which is not `Same` leads to
a slot of an OLDER piece which is not `Same` (`StepBack`); there is no infinite descent. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051

/-- The place a stands at the slot (y,n) of the piece k. -/
def Fill (S : Scene) (k y n : ℕ) (a : Spot) : Prop := ∃ t, S.flag a = some t ∧ Slot S k y n (label S t)

/-- The slot (y,n) of the piece k is filled by the same places in both scenes. -/
def Same (S S' : Scene) (k y n : ℕ) : Prop := ∀ a t t', S.flag a = some t → S'.flag a = some t' →
  (Slot S k y n (label S t) ↔ Slot S' k y n (label S' t'))

/-- The piece has a triangle. -/
def Live (S : Scene) (k : ℕ) : Prop := ∃ c u, c.1 = k ∧ S.flag c = some u
/-- Every piece which uses up a label has a triangle. -/
def AllLive (S : Scene) : Prop := ∀ k y n v, Slot S k y n v → Live S k

/-- The piece D is older than the piece k. -/
def Elder (S : Scene) (D k : ℕ) : Prop := ∃ p q, S.piece D = some p ∧ S.piece k = some q ∧ Older p q

/-- The pieces are in the same order, and the same slices of rings follow each other. -/
def Linked (S S' : Scene) : Prop := ∀ k l p q p' q', S.piece k = some p → S.piece l = some q → S'.piece k = some p' → S'.piece l = some q' →
  (Older p q ↔ Older p' q') ∧ (Joined p q ↔ Joined p' q')

/-- A label is used up once; the active slot is number 0 on both sides; only the root bases of rings are on a rim and not open. -/
structure Once (S : Scene) : Prop where
  one : ∀ k y n k' y' n' v, Slot S k y n v → Slot S k' y' n' v → k = k' ∧ n = n' ∧ (y = y' ∨ n = 0)
  zero : ∀ k y y' v v', Slot S k y 0 v → Slot S k y' 0 v' → v = v'
  roots : {a | (∃ y p, Rim S a y p) ∧ ¬ ∃ y p, Open S a y p}.encard ≤ 2 * (group S).length

/-- Every piece which uses up labels has a triangle, and each of its sides which is used at all has more than ρ P slots. -/
def LongPorts (ρ : ℝ) (S : Scene) : Prop := AllLive S ∧ ∀ k y n v, Slot S k y n v → ∀ m : ℕ, (m : ℝ) ≤ ρ * S.real.scale → ∃ v', Slot S k y m v'

/-- Everything finite which holds for two candidates with the same head. -/
structure Pair (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ) : Prop where
  fits : S.Fit ∧ S'.Fit
  data : S.data = S'.data
  twins : Twins S S' η Z N
  sided : Sided S S'
  linked : Linked S S'
  head : head S = head S'
  live : AllLive S

/-- One step back in time: next to a slot which is filled alike there is one which is not; then near by, in one of the scenes, a slot of an older piece is not filled alike. -/
def StepBack (S S' : Scene) (η : ℝ) (Z : Set ℂ) : Prop := ∀ (k y n n' : ℕ) (a : Spot) (o : ST1.Sphere), (n' = n + 1 ∨ n = n' + 1) →
  Fill S k y n a → o ∈ S.spot a → (∀ x, dist x o ≤ 40 * η → x ∈ pt '' Z) → Same S S' k y n → (∃ v, Slot S k y n' v) → ¬ Same S S' k y n' →
  ∃ (D y' e : ℕ) (a' : Spot), Elder S D k ∧ (Fill S D y' e a' ∨ Fill S' D y' e a') ∧ Within S o a' (40 * η) ∧ ¬ Same S S' D y' e

section order
variable {S : Scene}

theorem Elder.trans {i j k : ℕ} (h : Elder S i j) (h' : Elder S j k) : Elder S i k := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  obtain ⟨q', r, h1', h2', h3', h4'⟩ := h'
  obtain rfl := Option.some.inj (h2.symm.trans h1')
  refine ⟨p, r, h1, h2', h3.trans h3', fun e => ?_⟩
  have e1 : p.request.address = q.request.address :=
    h3.eq_of_length (le_antisymm h3.length_le (by rw [e]; exact h3'.length_le))
  exact (h4 e1).trans (h4' (e1.symm.trans e))

theorem Elder.irrefl (k : ℕ) : ¬ Elder S k k := by
  rintro ⟨p, q, h1, h2, -, h3⟩
  obtain rfl := Option.some.inj (h1.symm.trans h2)
  exact lt_irrefl _ (h3 rfl)

theorem Elder.lt {i k : ℕ} (h : Elder S i k) : i < (group S).length := by
  obtain ⟨p, q, h1, -⟩ := h
  obtain ⟨j, h2, -⟩ := Option.bind_eq_some_iff.1 h1
  exact (List.getElem?_eq_some_iff.1 h2).1

/-- Number of older pieces. -/
def age (S : Scene) (k : ℕ) : ℕ := ((Finset.range (group S).length).filter fun i => Elder S i k).card

theorem age_lt {i k : ℕ} (h : Elder S i k) : age S i < age S k := by
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨h1, h2.trans h⟩
  · exact Elder.irrefl i (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_range.2 h.lt, h⟩))).2

theorem age_le (k : ℕ) : age S k ≤ (group S).length := (Finset.card_filter_le _ _).trans (by simp)
end order

section slots
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ} (T : Twins S S' η Z N)
include T

/-- Equal labels at two places in one scene, equal labels in the other. -/
theorem label_iff {a b : Spot} {t u : Fl S} {t' u' : Fl S'} (ha : S.flag a = some t) (hb : S.flag b = some u) (ha' : S'.flag a = some t')
    (hb' : S'.flag b = some u') : label S t = label S u ↔ label S' t' = label S' u' := by
  let a₁ : Spot := (a.1,a.2.1,!a.2.2)
  have half (R : Scene) {v : Fl R} (h : R.flag a = some v) : R.flag a₁ = some (S03.seam R.map v) := by
    have e1 := P2046.flag_half R a.1 a.2.1 a.2.2
    have e2 := P2046.flag_half R a.1 a.2.1 (!a.2.2)
    rw [show (a.1,a.2.1,a.2.2) = a from rfl, h] at e1
    cases h0 : R.flag (a.1,a.2.1,false) with
    | none => rw [h0] at e1; simp at e1
    | some w =>
      rw [h0] at e1 e2
      change R.flag (a.1,a.2.1,!a.2.2) = _
      rw [e2]
      cases hb : a.2.2
      · simp [hb] at e1 ⊢; rw [e1]
      · simp [hb] at e1 ⊢; rw [e1, P70.seam_involutive R.map w]
  constructor
  · intro h
    rcases label_cases S h with e | e
    · have := (T.same b a).1 (by rw [hb, ha, e])
      rw [hb', ha'] at this; rw [Option.some.inj this]
    · have := (T.same b a₁).1 (by rw [hb, half S ha, e])
      rw [hb', half S' ha'] at this; rw [Option.some.inj this, label_seam]
  · intro h
    rcases label_cases S' h with e | e
    · have := (T.same b a).2 (by rw [hb', ha', e])
      rw [hb, ha] at this; rw [Option.some.inj this]
    · have := (T.same b a₁).2 (by rw [hb', half S' ha', e])
      rw [hb, half S ha] at this; rw [Option.some.inj this, label_seam]

/-- One common place at a slot is enough. -/
theorem same_of {k y n : ℕ} {a : Spot} {t : Fl S} {t' : Fl S'} (ha : S.flag a = some t) (ha' : S'.flag a = some t')
    (h : Slot S k y n (label S t)) (h' : Slot S' k y n (label S' t')) : Same S S' k y n := fun b u u' hb hb' =>
  ⟨fun hs => by rwa [← (label_iff T ha hb ha' hb').1 (T.facts.slotOne _ _ _ _ _ h hs)],
    fun hs => by rwa [← (label_iff T ha hb ha' hb').2 (T.facts'.slotOne _ _ _ _ _ h' hs)]⟩

theorem fill_left {k y n : ℕ} (h : Same S S' k y n) {a : Spot} (hf : Fill S' k y n a) : Fill S k y n a := by
  obtain ⟨t', h1, h2⟩ := hf
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((T.isSome a).trans (by rw [h1]; rfl))
  exact ⟨t, ht, (h a t t' ht h1).2 h2⟩

/-- A slot with a good place is filled alike. -/
theorem same_good (O : Once S) (O' : Once S') {k y n : ℕ} {a : Spot} (hG : Good S S' a) (hf : Fill S k y n a ∨ Fill S' k y n a) : Same S S' k y n := by
  obtain ⟨t, t', h1, h2, ⟨k₁, y₁, n₁, h3, -⟩, h4⟩ := hG
  rcases hf with ⟨u, hu, hs⟩ | ⟨u, hu, hs⟩
  · obtain rfl := Option.some.inj (h1.symm.trans hu)
    exact same_of T h1 h2 hs (h4 _ _ _ hs)
  · obtain rfl := Option.some.inj (h2.symm.trans hu)
    have h5 := h4 _ _ _ h3
    obtain ⟨rfl, rfl, h6⟩ := O'.one _ _ _ _ _ _ _ h5 hs
    rcases h6 with rfl | rfl
    · exact same_of T h1 h2 h3 hs
    · -- the active slot, seen from the other side
      obtain ⟨v, hv⟩ := ((T.rigid k₁).slots y 0).2 ⟨_, hs⟩
      exact same_of T h1 h2 (O.zero _ _ _ _ _ hv h3 ▸ hv) hs
end slots
end CriticalFK.P2052
