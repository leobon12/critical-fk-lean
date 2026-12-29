import CriticalFK.P1886Inner
import CriticalFK.P1886Line
import CriticalFK.P1805

/-! P1886: from the first rim down to the consumer (`Way`). On each rim the slot has a weight (`wt`), 1 before the source and 0 behind it, and one less for the slot 0 of a ring
on its first rim; the place on the last rim is the position in the source, up to a constant, plus the sum of the perimeters with these weights (`way_place`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain)
open P965 (rimLen sideLen)
open P1804 (prefix_of_under)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- The callers from `a0` down to the head of the list. -/
inductive Way (a0 : S12.Address) : List S12.Address → Prop
  | one : Way a0 [a0]
  | cons {a : S12.Address} {l : List S12.Address} (s : ℕ) : Way a0 (a :: l) → Way a0 (child a s :: a :: l)

theorem way_of (h : Under a0 n) : ∃ l, Way a0 (n :: l) := by
  induction h with
  | refl => exact ⟨[], .one⟩
  | tail h h1 ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨s, rfl⟩ := h1
    exact ⟨_, hl.cons s⟩

theorem Way.le {L} (h : Way a0 L) : ∀ a ∈ L, a0.length ≤ a.length := by
  induction h with
  | one => simp
  | cons s h ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · have := ih _ List.mem_cons_self; rw [child_length]; omega
    · exact ih b hb

theorem prefix_child (a : S12.Address) (s : ℕ) : a <+: child a s := prefix_of_under (.single ⟨s, rfl⟩)

theorem Way.mem (h : Way a0 (n :: l)) : ∀ a, a ∈ n :: l ↔ a <+: n ∧ a0.length ≤ a.length := by
  suffices ∀ L, Way a0 L → ∀ n l, L = n :: l → ∀ a, a ∈ L ↔ a <+: n ∧ a0.length ≤ a.length from this _ h _ _ rfl
  intro L h
  induction h with
  | one =>
    rintro n l h a
    cases h
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ ⟨List.prefix_rfl, le_rfl⟩, fun h => h.1.eq_of_length_le h.2⟩
  | @cons b l' s h ih =>
    rintro n l e a
    cases e
    rw [List.mem_cons, ih _ _ rfl]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨List.prefix_rfl, by have := h.le _ List.mem_cons_self; rw [child_length]; omega⟩
      · exact ⟨h1.trans (prefix_child _ _), h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : a.length ≤ b.length
      · exact .inr ⟨List.prefix_of_prefix_length_le h1 (prefix_child b s) h3, h2⟩
      · exact .inl (h1.eq_of_length_le (by rw [child_length]; omega))

/-- One on the rims where the slot stands before the source; at the consumer also for the active slot, if the consumer begins at the first step (`A`). -/
def base (c : FiniteChartCode) (t : BoundaryPort) (A : Prop) (x : PalmSample) (y : (ℕ × ℕ) × (ℕ × ℕ)) (a : S12.Address) : ℤ :=
  (if rimPos x a y.1.1 < sourceAt x a ∧ ¬ (AtBirth c t.1 a ∧ freshAt x a = some true) then 1 else 0) + if a = adr c t ∧ A ∧ t.2.2 = 1 ∧ y.2.2 = 0 then 1 else 0

def wt (c : FiniteChartCode) (t : BoundaryPort) (a0 : S12.Address) (Z A : Prop) (x : PalmSample) (y : (ℕ × ℕ) × (ℕ × ℕ)) (a : S12.Address) : ℤ :=
  base c t A x y a - if a = a0 ∧ Z ∧ y.1.2 = 0 then 1 else 0

theorem wt_bound (y a) : -1 ≤ wt c t a0 Z A x y a ∧ wt c t a0 Z A x y a ≤ 2 := by
  unfold wt base; split_ifs <;> decide

theorem adr_birth (h : AtBirth c t.1 a) : a = adr c t := by
  unfold adr; rw [show (reqs c)[t.1]? = _ from h]; rfl

theorem base_above (h : a ≠ adr c t) (y) : base c t A x y a = if rimPos x a y.1.1 < sourceAt x a then 1 else 0 := by
  unfold base
  have h1 : ¬ (AtBirth c t.1 a ∧ freshAt x a = some true) := fun h2 => h (adr_birth h2.1)
  simp [h, h1]

/-- `a0` is above the consumer. -/
theorem First.under (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) : Under a0 (adr c t) := by
  by_cases h0 : a0 = []
  · subst h0
    rcases under_root (adr c t) with h | h
    · exact h
    · obtain ⟨_, _, _, _, _, ⟨d, hd⟩, ⟨d1, k1, k2⟩, _⟩ := comm_data hp hx hy
      obtain ⟨K, hK⟩ := F.read x P m hx
      exact (Set.disjoint_left.1 (P1804.roots_disjoint hd) (P1804.dart_of_rim (hK y hy).1 k2) ((under_some h hd).choose_spec.2 k1)).elim
  · exact P1804.under_of_prefix F.pre h0

theorem way_place (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) : ∀ {L}, Way a0 L → ∀ a l, L = a :: l → Under a (adr c t) →
    ∃ K : ℤ, ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x a ∧ rimPos x a y.1.1 = K + sgn s.2.2 * y.1.2 + rsum x L (wt c t a0 Z A x y) - base c t A x y a * rimLen x a := by
  intro L h
  induction h with
  | one =>
    rintro a l h -
    cases h
    obtain ⟨K, hK⟩ := F.read x P m hx
    refine ⟨K, fun y hy => ?_⟩
    obtain ⟨h1, -, h2⟩ := hK y hy
    refine ⟨h1, ?_⟩
    simp only [rsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wt, true_and]
    rw [h2]
    split_ifs <;> ring
  | @cons b l' s' h ih =>
    rintro a l e hu
    cases e
    obtain ⟨K, hK⟩ := ih _ _ rfl (.head ⟨s', rfl⟩ hu)
    by_cases hex : ∃ y, y ∈ Comm c s t x P m
    swap
    · exact ⟨0, fun y hy => (hex ⟨y, hy⟩).elim⟩
    have hba : b ≠ adr c t := fun h => by
      have := (prefix_of_under hu).length_le; rw [child_length, ← h] at this; omega
    have hc0 : child b s' ≠ a0 := fun h' => by
      have := h.le _ List.mem_cons_self; rw [← h', child_length] at this; omega
    have low : ∀ y ∈ Comm c s t x P m, (∃ d, mosaicCaller x (child b s') = some d) ∧ Lies x (child b s') y.1.1 := fun y hy => by
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, hL, _⟩ := comm_data hp hx hy
      obtain ⟨d', hd', hsub⟩ := under_some hu hd
      exact ⟨⟨d', hd'⟩, hL.imp fun _ h => ⟨hsub h.1, h.2⟩⟩
    have st := fun y (hy : y ∈ Comm c s t x P m) => P1805.place_step (low y hy).1 (hK y hy).1 (low y hy).2
    obtain ⟨y0, hy0⟩ := hex
    obtain ⟨e, σ, k, he, hs, -⟩ := st y0 hy0
    refine ⟨K + match σ with
      | .left => (sideLen x b (birthStep x b s') .left - sideLen x b 0 .left : ℤ) - 1 - sourceAt x b
      | .right => (rim x (child b s')).length - sourceAt x b - (sideLen x b (birthStep x b s') .right - sideLen x b 0 .right : ℤ) - rimLen x b, fun y hy => ?_⟩
    obtain ⟨e', σ', k', he', hs', h1, h2⟩ := st y hy
    cases he.symm.trans he'
    rw [hs] at hs'
    cases hs'
    refine ⟨h1, ?_⟩
    have h3 := (hK y hy).2
    have h4 : rsum x (child b s' :: b :: l') (wt c t a0 Z A x y) = base c t A x y (child b s') * rimLen x (child b s') + rsum x (b :: l') (wt c t a0 Z A x y) := by
      simp [rsum, wt, hc0]
    rw [h4]
    rw [base_above hba] at h3
    rw [P1805.rim_length] at h2
    cases σ <;> simp only [P1805.jump] at h2 ⊢ <;> split_ifs at h2 h3 <;> linarith

/-- On which rims a common slot lies. -/
theorem way_rims (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) (hW : Way a0 (adr c t :: l)) {y} (hy : y ∈ Comm c s t x P m) (ha : a <+: adr c t) :
    y.1.1 ∈ rim x a ↔ a ∈ adr c t :: l := by
  constructor
  · intro h
    refine (hW.mem a).2 ⟨ha, ?_⟩
    by_contra h1
    obtain ⟨K, hK⟩ := F.read x P m hx
    exact (hK y hy).2.1 a (List.prefix_of_prefix_length_le ha F.pre (by omega)) (fun h2 => h1 (by rw [h2])) h
  · intro h
    have key : ∀ {L}, Way a0 L → (∀ b l, L = b :: l → Under b (adr c t)) → ∀ b ∈ L, y.1.1 ∈ rim x b := by
      intro L h1
      induction h1 with
      | one =>
        intro h2 b hb
        obtain ⟨K, hK⟩ := way_place (Z := Z) (A := False) F hp hx (.one) a0 [] rfl (h2 _ _ rfl)
        rw [List.mem_singleton.1 hb]; exact (hK y hy).1
      | @cons b' l' s' h1 ih =>
        intro h2 b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨K, hK⟩ := way_place (Z := Z) (A := False) F hp hx (h1.cons s') _ _ rfl (h2 _ _ rfl)
          exact (hK y hy).1
        · exact ih (fun b l e => by cases e; exact .head ⟨s', rfl⟩ (h2 _ _ rfl)) b hb
    exact key hW (fun b l e => by cases e; exact .refl) a h

end CriticalFK.P1886
