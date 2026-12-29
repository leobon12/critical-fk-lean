import CriticalFK.P1886Start

/-! P1886: the value of a common slot in terms of its weights (`Ctx.value`); the weights pass over with the type (`Ctx.pass`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- What is known of one source and one consumer whose common slots pass over rims. -/
structure Ctx (c : FiniteChartCode) (s t : BoundaryPort) (a0 : S12.Address) (l : List S12.Address) (Z A : Prop) : Prop where
  ports : Ports s t
  first : First c s t a0 Z
  way : Way a0 (adr c t :: l)
  birth : AtBirth c t.1 (adr c t) → A
  known : P866.Known c (adr c t)
  eat : ∀ x P m, c.Realized x P m → Eat c s t A x P m

theorem rsum_sub (x) (L : List S12.Address) (f g : S12.Address → ℤ) : rsum x L (fun a => f a - g a) = rsum x L f - rsum x L g := by
  unfold rsum
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rsum_congr {L : List S12.Address} {f g : S12.Address → ℤ} (h : ∀ a ∈ L, f a = g a) : rsum x L f = rsum x L g := by
  unfold rsum; rw [List.map_congr_left fun a ha => by rw [h a ha]]

theorem sgn_nat (hp : Ports s t) (y : (ℕ × ℕ) × (ℕ × ℕ)) :
    sgn t.2.2 * pairValue (P1684.nat s.2.2 t.2.2) y = sgn t.2.2 * y.2.2 - sgn s.2.2 * y.1.2 := by
  rcases hp.source_kind with h | h <;> rcases hp.consumer_kind with h' | h' <;> simp [h, h', sgn, pairValue, P1684.nat] <;> ring

theorem sgn_cases (k : ℕ) : sgn k = 1 ∨ sgn k = -1 := by unfold sgn; split_ifs <;> simp

namespace Ctx
variable (X : Ctx c s t a0 l Z A)
include X

theorem value (hx : c.Realized x P m) : ∃ M : ℤ, ∀ y ∈ Comm c s t x P m,
    sgn t.2.2 * pairValue (P1684.nat s.2.2 t.2.2) y = M + rsum x (adr c t :: l) (wt c t a0 Z A x y) + if Cross c t A x y then -sgn t.2.2 * rest c t x P m else 0 := by
  obtain ⟨K, hK⟩ := way_place (Z := Z) (A := A) X.first X.ports hx X.way _ _ rfl .refl
  obtain ⟨J, hJ⟩ := (X.eat x P m hx).val
  refine ⟨K + J, fun y hy => ?_⟩
  rw [sgn_nat X.ports, hJ y hy, (hK y hy).2]; ring

/-- Values from weights. -/
theorem value_eq (hx : c.Realized x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (h : ∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x w a)
    (h' : Cross c t A x y ↔ Cross c t A x w) : pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w := by
  obtain ⟨M, hM⟩ := X.value hx
  have h1 := hM y hy
  have h2 := hM w hw
  rw [rsum_congr h] at h1
  simp only [h'] at h1
  rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2 <;> linarith

theorem rims (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) (ha : a ∈ adr c t :: l) : a <+: adr c t ∧ y.1.1 ∈ rim x a :=
  let h := ((X.way.mem a).1 ha).1
  ⟨h, (way_rims X.first X.ports hx X.way hy h).2 ha⟩

/-- **The type fixes the weights.** -/
theorem pass (hS : Steady c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {y y'} (hy : y ∈ Comm c s t x P m)
    (h1 : y.1.2 = 0 ↔ y'.1.2 = 0) (h2 : y.2.2 = 0 ↔ y'.2.2 = 0) (h3 : SameType c t x y.1.1 x' y'.1.1) :
    (∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x' y' a) ∧ (Cross c t A x y ↔ Cross c t A x' y') := by
  constructor
  · intro a ha
    obtain ⟨g1, g2⟩ := X.rims hx hy ha
    obtain ⟨-, h4⟩ := h3 a g1
    have h4 := h4 g2
    have h5 : P866.freshAt x a = P866.freshAt x' a := (hS.1 _ _ _ _ _ _ hx hx').fresh a (by
      obtain ⟨r, k1, k2⟩ := X.known; exact ⟨r, k1, g1.trans k2⟩)
    have h6 : (rimPos x a y.1.1 < sourceAt x a ∧ ¬ (AtBirth c t.1 a ∧ P866.freshAt x a = some true)) ↔
        (rimPos x' a y'.1.1 < sourceAt x' a ∧ ¬ (AtBirth c t.1 a ∧ P866.freshAt x' a = some true)) := by
      rw [← h5]
      by_cases h7 : AtBirth c t.1 a ∧ P866.freshAt x a = some true
      · simp only [h7, and_self, not_true_eq_false, and_false]
      · simp only [h7, not_false_eq_true, and_true]; exact (h4 h7).1
    unfold wt base
    simp only [h6, h1, h2]
  · by_cases hA : A
    · simp [Cross, hA]
    · obtain ⟨g1, g2⟩ := X.rims hx hy (a := adr c t) List.mem_cons_self
      have := ((h3 _ g1).2 g2 fun h => hA (X.birth h.1)).2
      unfold Cross; rw [this]

/-- The weight has a threshold on each rim. -/
theorem thr (hx : c.Realized x P m) (a : S12.Address) : ∃ θ : ℤ, ∀ y ∈ Comm c s t x P m, base c t A x y a = if rimPos x a y.1.1 < θ then 1 else 0 := by
  by_cases h : a = adr c t
  · subst h; exact (X.eat x P m hx).thr
  · exact ⟨_, fun y _ => base_above h y⟩

end Ctx
end CriticalFK.P1886
