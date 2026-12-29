import CriticalFK.P1987Run

/-! P1987: pairs of sequences of numbers which behave alike (`Duo`), and pairs of sequences of label lists which are made of the same arcs
with such numbers (`Alike`). Left the chart x_i, right its twin. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame)

/-- Two sequences of integers. -/
abbrev Pair := (ℕ → ℤ) × (ℕ → ℤ)

/-- A group of pairs of sequences: each pair is constant with one value, or both members tend to +∞, or both to -∞. -/
structure Duo (T : Set Pair) : Prop where
  const : ∀ q : ℤ, (fun _ => q, fun _ => q) ∈ T
  sub : ∀ p ∈ T, ∀ p' ∈ T, (fun i => p.1 i - p'.1 i, fun i => p.2 i - p'.2 i) ∈ T
  congr : ∀ p ∈ T, ∀ p' : Pair, p.1 =ᶠ[atTop] p'.1 → p.2 =ᶠ[atTop] p'.2 → p' ∈ T
  sharp : ∀ p ∈ T, (∃ q : ℤ, ∀ᶠ i in atTop, p.1 i = q ∧ p.2 i = q) ∨ (Tendsto p.1 atTop atTop ∧ Tendsto p.2 atTop atTop) ∨
    (Tendsto p.1 atTop atBot ∧ Tendsto p.2 atTop atBot)

namespace Duo
variable {T : Set Pair} (D : Duo T) {f f' g g' : ℕ → ℤ}
include D

theorem neg (h : (f, f') ∈ T) : (fun i => - f i, fun i => - f' i) ∈ T :=
  D.congr _ (D.sub _ (D.const 0) _ h) _ (.of_forall fun i => by simp) (.of_forall fun i => by simp)
theorem add (h : (f, f') ∈ T) (h' : (g, g') ∈ T) : (fun i => f i + g i, fun i => f' i + g' i) ∈ T :=
  D.congr _ (D.sub _ h _ (D.neg h')) _ (.of_forall fun i => by simp) (.of_forall fun i => by simp)
theorem shift (h : (f, f') ∈ T) (q : ℤ) : (fun i => f i + q, fun i => f' i + q) ∈ T := D.add h (D.const q)

/-- The sign settles. -/
theorem sign (h : (f, f') ∈ T) : (∀ᶠ i in atTop, 0 ≤ f i ∧ 0 ≤ f' i) ∨ ∀ᶠ i in atTop, f i < 0 ∧ f' i < 0 := by
  rcases D.sharp _ h with ⟨q, hq⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt 0 q with h0 | h0
    · exact .inl (hq.mono fun i hi => by obtain ⟨h1, h2⟩ := hi; simp only at h1 h2; omega)
    · exact .inr (hq.mono fun i hi => by obtain ⟨h1, h2⟩ := hi; simp only at h1 h2; omega)
  · exact .inl ((h1.eventually_ge_atTop 0).and (h2.eventually_ge_atTop 0))
  · exact .inr ((h1.eventually_lt_atBot 0).and (h2.eventually_lt_atBot 0))

/-- The order settles. -/
theorem order (h : (f, f') ∈ T) (h' : (g, g') ∈ T) : (∀ᶠ i in atTop, f i ≤ g i ∧ f' i ≤ g' i) ∨ ∀ᶠ i in atTop, g i < f i ∧ g' i < f' i :=
  (D.sign (D.sub _ h' _ h)).imp (fun h => h.mono fun i hi => by simp only at hi; omega) fun h => h.mono fun i hi => by simp only at hi; omega

/-- What holds for the charts infinitely often, holds for the twins from some index on. -/
theorem le_of (h : (f, f') ∈ T) (h' : (g, g') ∈ T) (hf : ∃ᶠ i in atTop, f i ≤ g i) : ∀ᶠ i in atTop, f i ≤ g i ∧ f' i ≤ g' i :=
  (D.order h h').resolve_right fun hn => hf (hn.mono fun _ hi => not_le.2 hi.1)

theorem min_mem (h : (f, f') ∈ T) (h' : (g, g') ∈ T) : (fun i => min (f i) (g i), fun i => min (f' i) (g' i)) ∈ T := by
  rcases D.order h h' with ho | ho
  · exact D.congr _ h _ (ho.mono fun i hi => (min_eq_left hi.1).symm) (ho.mono fun i hi => (min_eq_left hi.2).symm)
  · exact D.congr _ h' _ (ho.mono fun i hi => (min_eq_right hi.1.le).symm) (ho.mono fun i hi => (min_eq_right hi.2.le).symm)

theorem nat_mem (h : (f, f') ∈ T) : (fun i => ((f i).toNat : ℤ), fun i => ((f' i).toNat : ℤ)) ∈ T := by
  rcases D.sign h with ho | ho
  · exact D.congr _ h _ (ho.mono fun i hi => (Int.toNat_of_nonneg hi.1).symm) (ho.mono fun i hi => (Int.toNat_of_nonneg hi.2).symm)
  · exact D.congr _ (D.const 0) _ (ho.mono fun i hi => by simp only; omega) (ho.mono fun i hi => by simp only; omega)

end Duo

/-- n labels which go up from a+1. -/
def upL (a n : ℤ) : List ℕ := (List.range n.toNat).map fun r => a.toNat + r + 1
def zeroL (n : ℤ) : List ℕ := List.replicate n.toNat 0

/-- The lists V_i and V'_i are made of the same arcs with lengths and first labels in T. -/
inductive Alike (T : Set Pair) : (ℕ → List ℕ) → (ℕ → List ℕ) → Prop
  | nil : Alike T (fun _ => []) fun _ => []
  | zeros {n n'} : (n, n') ∈ T → Alike T (fun i => zeroL (n i)) fun i => zeroL (n' i)
  | up {a a' n n'} : (a, a') ∈ T → (n, n') ∈ T → (∀ᶠ i in atTop, 0 ≤ a i ∧ 0 ≤ a' i) → Alike T (fun i => upL (a i) (n i)) fun i => upL (a' i) (n' i)
  | down {a a' n n'} : (a, a') ∈ T → (n, n') ∈ T → (∀ᶠ i in atTop, 0 ≤ a i ∧ 0 ≤ a' i) →
      Alike T (fun i => (upL (a i) (n i)).reverse) fun i => (upL (a' i) (n' i)).reverse
  | append {V V' U U'} : Alike T V V' → Alike T U U' → Alike T (fun i => V i ++ U i) fun i => V' i ++ U' i
  | congr {V V' U U'} : Alike T V V' → V =ᶠ[atTop] U → V' =ᶠ[atTop] U' → Alike T U U'

theorem up_take (a n m : ℤ) : (upL a n).take m.toNat = upL a (min m n) := by
  unfold upL
  rw [← List.map_take, List.take_range]
  congr 2; omega

theorem up_drop {a n m : ℤ} (ha : 0 ≤ a) (hm : 0 ≤ m) : (upL a n).drop m.toNat = upL (a + m) (n - m) := by
  unfold upL
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp; omega

theorem zero_take (n m : ℤ) : (zeroL n).take m.toNat = zeroL (min m n) := by
  unfold zeroL; rw [List.take_replicate]; congr 1; omega

namespace Alike
variable {T : Set Pair} (D : Duo T) {V V' U U' : ℕ → List ℕ}

theorem reverse (h : Alike T V V') : Alike T (fun i => (V i).reverse) fun i => (V' i).reverse := by
  induction h with
  | nil => exact .nil
  | zeros h => simpa [zeroL] using Alike.zeros h
  | up h1 h2 h3 => exact .down h1 h2 h3
  | down h1 h2 h3 => simpa using Alike.up h1 h2 h3
  | append _ _ h1 h2 => simpa using h2.append h1
  | congr _ h1 h2 ih => exact ih.congr (h1.mono fun i hi => by simp only [hi]) (h2.mono fun i hi => by simp only [hi])

include D

theorem length (h : Alike T V V') : (fun i => ((V i).length : ℤ), fun i => ((V' i).length : ℤ)) ∈ T := by
  induction h with
  | nil => exact D.const 0
  | zeros h => simpa [zeroL] using D.nat_mem h
  | up h1 h2 h3 => simpa [upL] using D.nat_mem h2
  | down h1 h2 h3 => simpa [upL] using D.nat_mem h2
  | append _ _ h1 h2 => simpa using D.add h1 h2
  | congr _ h1 h2 ih => exact D.congr _ ih _ (h1.mono fun i hi => by simp only [hi]) (h2.mono fun i hi => by simp only [hi])

theorem take (h : Alike T V V') : ∀ {m m'}, (m, m') ∈ T → Alike T (fun i => (V i).take (m i).toNat) fun i => (V' i).take (m' i).toNat := by
  induction h with
  | nil => intro m m' _; simpa using Alike.nil
  | zeros h =>
    intro m m' hm
    exact (Alike.zeros (D.min_mem hm h)).congr (.of_forall fun i => (zero_take _ _).symm) (.of_forall fun i => (zero_take _ _).symm)
  | up h1 h2 h3 =>
    intro m m' hm
    exact (Alike.up h1 (D.min_mem hm h2) h3).congr (.of_forall fun i => (up_take _ _ _).symm) (.of_forall fun i => (up_take _ _ _).symm)
  | @down a a' n n' h1 h2 h3 =>
    intro m m' hm
    -- the last labels of an arc which goes up: drop n - m
    have hz := D.nat_mem (D.sub _ (D.nat_mem h2) _ (D.nat_mem hm))
    have key : ∀ (a n m : ℤ), 0 ≤ a → (upL (a + ((n.toNat - m.toNat : ℤ).toNat : ℤ)) (n - ((n.toNat - m.toNat : ℤ).toNat : ℤ))).reverse =
        (upL a n).reverse.take m.toNat := fun a n m ha => by
      rw [List.take_reverse, ← up_drop ha (Int.natCast_nonneg _)]
      congr 2; simp only [upL, List.length_map, List.length_range]; omega
    refine (Alike.down (D.add h1 hz) (D.sub _ h2 _ hz) (h3.mono fun i hi => by simp only; omega)).congr ?_ ?_
    · exact h3.mono fun i hi => key _ _ _ hi.1
    · exact h3.mono fun i hi => key _ _ _ hi.2
  | @append V V' U U' hV _ h1 h2 =>
    intro m m' hm
    have key : ∀ (V U : List ℕ) (m : ℤ), V.take m.toNat ++ U.take (m - V.length).toNat = (V ++ U).take m.toNat := fun V U m => by
      rw [List.take_append]; congr 2; omega
    exact ((h1 hm).append (h2 (D.sub _ hm _ (hV.length D)))).congr (.of_forall fun i => key _ _ _) (.of_forall fun i => key _ _ _)
  | congr _ h1 h2 ih =>
    intro m m' hm
    exact (ih hm).congr (h1.mono fun i hi => by simp only [hi]) (h2.mono fun i hi => by simp only [hi])

theorem drop (h : Alike T V V') {m m'} (hm : (m, m') ∈ T) : Alike T (fun i => (V i).drop (m i).toNat) fun i => (V' i).drop (m' i).toNat := by
  have key : ∀ (V : List ℕ) (m : ℤ), (V.reverse.take ((V.length : ℤ) - m.toNat).toNat).reverse = V.drop m.toNat := fun V m => by
    rw [List.take_reverse, List.reverse_reverse]
    rcases Nat.lt_or_ge V.length m.toNat with h | h
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    · congr 1; omega
  exact ((h.reverse.take D (D.sub _ (h.length D) _ (D.nat_mem hm))).reverse).congr (.of_forall fun i => key _ _) (.of_forall fun i => key _ _)

/-- A label is found at places which behave alike, or in none of the lists. -/
theorem find (h : Alike T V V') {v v'} (hv : (v, v') ∈ T) (h0 : ∀ᶠ i in atTop, 0 ≤ v i ∧ 0 ≤ v' i) :
    (∃ r r' : ℕ → ℤ, (r, r') ∈ T ∧ ∀ᶠ i in atTop, (0 ≤ r i ∧ 0 ≤ r' i) ∧ (V i)[(r i).toNat]? = some ((v i).toNat + 1) ∧
      (V' i)[(r' i).toNat]? = some ((v' i).toNat + 1)) ∨ ∀ᶠ i in atTop, (v i).toNat + 1 ∉ V i ∧ (v' i).toNat + 1 ∉ V' i := by
  -- one arc
  have arc : ∀ {a a' n n' : ℕ → ℤ}, (a, a') ∈ T → (n, n') ∈ T → (∀ᶠ i in atTop, 0 ≤ a i ∧ 0 ≤ a' i) →
      (∀ᶠ i in atTop, (0 ≤ v i - a i ∧ v i - a i < n i) ∧ 0 ≤ v' i - a' i ∧ v' i - a' i < n' i) ∨
        ∀ᶠ i in atTop, (v i).toNat + 1 ∉ upL (a i) (n i) ∧ (v' i).toNat + 1 ∉ upL (a' i) (n' i) := by
    intro a a' n n' ha hn hpos
    have hd := D.sub _ hv _ ha
    rcases D.sign hd with h1 | h1
    · rcases D.order (D.shift hd 1) hn with h2 | h2
      · exact .inl ((h1.and h2).mono fun i hi => by simp only at hi; omega)
      · refine .inr ((h1.and (h2.and (h0.and hpos))).mono fun i hi => ?_)
        simp only [upL, List.mem_map, List.mem_range, not_exists, not_and] at hi ⊢
        exact ⟨fun r hr => by omega, fun r hr => by omega⟩
    · refine .inr ((h1.and (h0.and hpos)).mono fun i hi => ?_)
      simp only [upL, List.mem_map, List.mem_range, not_exists, not_and] at hi ⊢
      exact ⟨fun r hr => by omega, fun r hr => by omega⟩
  have get : ∀ {a n v : ℤ}, 0 ≤ a → 0 ≤ v - a → v - a < n → (upL a n)[(v - a).toNat]? = some (v.toNat + 1) := fun {a n v} h0 h1 h2 => by
    unfold upL
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]; congr 1; omega
  induction h with
  | nil => exact .inr (.of_forall fun i => by simp)
  | zeros h => exact .inr (.of_forall fun i => by simp [zeroL, List.mem_replicate])
  | up h1 h2 h3 =>
    refine (arc h1 h2 h3).imp (fun h => ⟨_, _, D.sub _ hv _ h1, (h.and h3).mono fun i hi => ?_⟩) id
    exact ⟨⟨hi.1.1.1, hi.1.2.1⟩, get hi.2.1 hi.1.1.1 hi.1.1.2, get hi.2.2 hi.1.2.1 hi.1.2.2⟩
  | @down a a' n n' h1 h2 h3 =>
    refine (arc h1 h2 h3).imp (fun h => ⟨_, _, D.sub _ (D.shift h2 (-1)) _ (D.sub _ hv _ h1), (h.and h3).mono fun i hi => ?_⟩) fun h =>
      h.mono fun i hi => by simpa using hi
    have rev : ∀ {a n v : ℤ}, 0 ≤ a → 0 ≤ v - a → v - a < n → (upL a n).reverse[(n + -1 - (v - a)).toNat]? = some (v.toNat + 1) := fun {a n v} h0 h1 h2 => by
      have hl : (upL a n).length = n.toNat := by simp [upL]
      rw [List.getElem?_reverse (by omega), hl, ← get h0 h1 h2]; congr 1; omega
    refine ⟨by simp only; omega, rev hi.2.1 hi.1.1.1 hi.1.1.2, rev hi.2.2 hi.1.2.1 hi.1.2.2⟩
  | @append V V' U U' hV hU ih1 ih2 =>
    rcases ih1 with ⟨r, r', h1, h2⟩ | h1
    · refine .inl ⟨r, r', h1, h2.mono fun i hi => ⟨hi.1, ?_, ?_⟩⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi.2.1).1]; exact hi.2.1
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi.2.2).1]; exact hi.2.2
    · rcases ih2 with ⟨r, r', h2, h3⟩ | h2
      · refine .inl ⟨_, _, D.add h2 (hV.length D), h3.mono fun i hi => ⟨by omega, ?_, ?_⟩⟩
        · rw [List.getElem?_append_right (by omega), ← hi.2.1]; congr 1; omega
        · rw [List.getElem?_append_right (by omega), ← hi.2.2]; congr 1; omega
      · exact .inr ((h1.and h2).mono fun i hi => by simp only [List.mem_append, not_or]; exact ⟨⟨hi.1.1, hi.2.1⟩, hi.1.2, hi.2.2⟩)
  | congr _ h1 h2 ih =>
    rcases ih with ⟨r, r', h3, h4⟩ | h3
    · exact .inl ⟨r, r', h3, (h4.and (h1.and h2)).mono fun i hi => by rw [← hi.2.1, ← hi.2.2]; exact hi.1⟩
    · exact .inr ((h3.and (h1.and h2)).mono fun i hi => by rw [← hi.2.1, ← hi.2.2]; exact hi.1)

/-- Whether a label of the birth occurs settles. -/
theorem old (h : Alike T V V') : (∀ᶠ i in atTop, (∃ v ∈ V i, v ≠ 0) ∧ ∃ v ∈ V' i, v ≠ 0) ∨ ∀ᶠ i in atTop, (∀ v ∈ V i, v = 0) ∧ ∀ v ∈ V' i, v = 0 := by
  have arc : ∀ {a a' n n' : ℕ → ℤ}, (n, n') ∈ T → (∀ᶠ i in atTop, (∃ v ∈ upL (a i) (n i), v ≠ 0) ∧ ∃ v ∈ upL (a' i) (n' i), v ≠ 0) ∨
      ∀ᶠ i in atTop, (∀ v ∈ upL (a i) (n i), v = 0) ∧ ∀ v ∈ upL (a' i) (n' i), v = 0 := by
    intro a a' n n' hn
    refine (D.sign (D.shift hn (-1))).imp (fun h => h.mono fun i hi => ?_) fun h => h.mono fun i hi => ?_
    · exact ⟨⟨(a i).toNat + 0 + 1, List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩, by omega⟩,
        ⟨(a' i).toNat + 0 + 1, List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩, by omega⟩⟩
    · have : (n i).toNat = 0 ∧ (n' i).toNat = 0 := by omega
      simp [upL, this.1, this.2]
  induction h with
  | nil => exact .inr (.of_forall fun i => by simp)
  | zeros h => exact .inr (.of_forall fun i => by simp [zeroL])
  | up h1 h2 h3 => exact arc h2
  | down h1 h2 h3 => simpa using arc h2
  | append _ _ ih1 ih2 =>
    rcases ih1 with h | h
    · exact .inl (h.mono fun i ⟨⟨v, a1, a2⟩, w, b1, b2⟩ => ⟨⟨v, List.mem_append_left _ a1, a2⟩, w, List.mem_append_left _ b1, b2⟩)
    · rcases ih2 with h' | h'
      · exact .inl (h'.mono fun i ⟨⟨v, a1, a2⟩, w, b1, b2⟩ => ⟨⟨v, List.mem_append_right _ a1, a2⟩, w, List.mem_append_right _ b1, b2⟩)
      · refine .inr ((h.and h').mono fun i hi => ⟨fun v hv => ?_, fun v hv => ?_⟩)
        · exact (List.mem_append.1 hv).elim (hi.1.1 v) (hi.2.1 v)
        · exact (List.mem_append.1 hv).elim (hi.1.2 v) (hi.2.2 v)
  | congr _ h1 h2 ih =>
    refine ih.imp (fun h => (h.and (h1.and h2)).mono fun i hi => ?_) fun h => (h.and (h1.and h2)).mono fun i hi => ?_ <;>
    · rw [← hi.2.1, ← hi.2.2]; exact hi.1

end Alike

end CriticalFK.P1987
