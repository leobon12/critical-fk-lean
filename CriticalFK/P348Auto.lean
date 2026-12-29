import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-! P348: a walk x which passes the levels u0 + l w, with a profile size p. `ch` counts the levels which are spoiled in one step,
`V` is the potential. Pointwise bound of (charge) x (potential after the step). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P348

/-- Walk value, profile size, number of passed levels, time since the last pass, "a level was just passed by a small overshoot". -/
structure St where
  x : ℝ
  p : ℝ
  l : ℕ
  a : ℕ
  fr : Prop

/-- Spacing, first level, number of levels, noise factor, waiting time; then the constants of the potential. -/
structure Par where
  w : ℝ
  u0 : ℝ
  n : ℕ
  C0 : ℝ
  L : ℕ
  κ : ℝ
  c : ℝ
  θ : ℝ
  K : ℝ
  k0 : ℝ
  f : ℝ

namespace Par
variable (P : Par)

def u (l : ℕ) : ℝ := P.u0 + P.w * l
def E : ℝ := Real.exp (P.κ * P.w)
def d (s : St) : ℝ := P.u s.l - s.x
def e (s : St) (Y : ℝ) : ℝ := P.C0 * (s.p + Y)
def G1 (d : ℝ) (a : ℕ) : ℝ := min P.E (P.k0 * √(P.c + d) + P.E * a / P.L)
def G2 (d : ℝ) : ℝ := P.k0 * √(P.c + d)

def next (s : St) (ξ Y : ℝ) : St :=
  if P.d s ≤ ξ then ⟨s.x + ξ, s.p / 2 + Y, s.l + 1 + ⌊(ξ - P.d s) / P.w⌋₊, 0, ξ - P.d s < P.w / 8⟩
  else ⟨s.x + ξ, s.p / 2 + Y, s.l, s.a + 1, False⟩

/-- Noise so large that the level just passed, or later levels, are spoiled. -/
def big (s : St) (Y : ℝ) : Prop := (s.fr ∧ P.w / 8 < P.e s Y) ∨ P.d s + 3 * P.w / 4 ≤ P.e s Y

def ch (s : St) (ξ Y : ℝ) (φ : Prop) : ℝ :=
  if P.n ≤ s.l then 0 else
    (if P.big s Y then 2 + P.e s Y / P.w else 0) + (if P.w / 8 ≤ ξ - P.d s then 2 + ξ / P.w else 0) +
      (if P.d s ≤ ξ ∧ P.L < s.a + 1 then 1 else 0) + (if s.fr ∧ φ then 1 else 0)

def pf (s : St) (ξ : ℝ) : ℝ := if P.n ≤ s.l ∨ ξ < P.d s then 1 else Real.exp (-1)

def V (s : St) : ℝ := if P.n ≤ s.l then 1 else
  1 + P.G1 (P.d s) s.a + P.G2 (P.d s) + (if s.fr then P.f else 0) + P.K * Real.exp (P.θ * s.p - P.d s)

/-- The states which occur. -/
def Inv (s : St) : Prop := 0 < P.d s ∧ 0 ≤ s.p ∧ (s.fr → P.d s ≤ P.w)

structure Ok : Prop where
  w : 8 ≤ P.w
  C0 : 1 ≤ P.C0
  L : 0 < P.L
  κ : 0 < P.κ
  c : 1 ≤ P.c
  θ : 0 ≤ P.θ
  K : 0 < P.K ∧ P.K ≤ 1
  k0 : 0 < P.k0
  k0w : P.k0 * √(P.c + P.w) ≤ 1 / 8
  f : 0 ≤ P.f ∧ P.f ≤ 1 / 4

variable {P}

theorem Ok.k01 (h : P.Ok) : P.k0 ≤ 1 := by
  have h1 : 1 ≤ √(P.c + P.w) := Real.one_le_sqrt.2 (by linarith [h.c, h.w])
  nlinarith [h.k0w, h.k0]

theorem Ok.E1 (h : P.Ok) : 1 ≤ P.E := Real.one_le_exp (by have := h.w; have := h.κ; positivity)

theorem next_eq_pass {s : St} {ξ : ℝ} (Y : ℝ) (h : P.d s ≤ ξ) :
    P.next s ξ Y = ⟨s.x + ξ, s.p / 2 + Y, s.l + 1 + ⌊(ξ - P.d s) / P.w⌋₊, 0, ξ - P.d s < P.w / 8⟩ := if_pos h

theorem next_eq_stay {s : St} {ξ : ℝ} (Y : ℝ) (h : ¬ P.d s ≤ ξ) :
    P.next s ξ Y = ⟨s.x + ξ, s.p / 2 + Y, s.l, s.a + 1, False⟩ := if_neg h

theorem next_pass {s : St} {ξ Y : ℝ} (hw : 0 < P.w) (h : P.d s ≤ ξ) :
    0 < P.d (P.next s ξ Y) ∧ P.d (P.next s ξ Y) ≤ P.w := by
  have h1 : 0 ≤ (ξ - P.d s) / P.w := div_nonneg (by linarith) hw.le
  have h2 := Nat.floor_le h1
  have h3 := Nat.lt_floor_add_one ((ξ - P.d s) / P.w)
  rw [le_div_iff₀ hw] at h2
  rw [div_lt_iff₀ hw] at h3
  have e : P.d (P.next s ξ Y) = P.w * (1 + ⌊(ξ - P.d s) / P.w⌋₊) - (ξ - P.d s) := by
    rw [next_eq_pass Y h]
    generalize ⌊(ξ - P.d s) / P.w⌋₊ = k
    unfold d u; push_cast; ring
  rw [e]
  constructor <;> nlinarith

theorem next_stay {s : St} {ξ Y : ℝ} (h : ¬ P.d s ≤ ξ) : P.d (P.next s ξ Y) = P.d s - ξ := by
  rw [next_eq_stay Y h]; unfold d; ring

theorem next_inv {s : St} {ξ Y : ℝ} (hw : 0 < P.w) (hs : P.Inv s) (hY : 0 ≤ Y) : P.Inv (P.next s ξ Y) := by
  have hp : (P.next s ξ Y).p = s.p / 2 + Y := by unfold next; split_ifs <;> rfl
  refine ⟨?_, by rw [hp]; linarith [hs.2.1], ?_⟩
  · by_cases h : P.d s ≤ ξ
    · exact (next_pass hw h).1
    · rw [next_stay h]; linarith
  · by_cases h : P.d s ≤ ξ
    · exact fun _ => (next_pass hw h).2
    · rw [next_eq_stay Y h]; exact fun h1 => h1.elim

theorem next_p (s : St) (ξ Y : ℝ) : (P.next s ξ Y).p = s.p / 2 + Y := by unfold next; split_ifs <;> rfl

theorem G1_le (d : ℝ) (a : ℕ) : P.G1 d a ≤ P.E := min_le_left _ _
theorem G1_nonneg (h : P.Ok) (d : ℝ) (a : ℕ) : 0 ≤ P.G1 d a := by
  have := h.E1; have := h.k0
  exact le_min (by linarith) (by positivity)
theorem G2_nonneg (h : P.Ok) (d : ℝ) : 0 ≤ P.G2 d := mul_nonneg h.k0.le (Real.sqrt_nonneg _)

theorem G2_small (h : P.Ok) {d : ℝ} (hd : d ≤ P.w) : P.G2 d ≤ 1 / 8 :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) h.k0.le).trans h.k0w

theorem G1_small (h : P.Ok) {d : ℝ} (hd : d ≤ P.w) : P.G1 d 0 ≤ 1 / 8 := by
  refine (min_le_right _ _).trans ?_
  have := G2_small h hd
  unfold G2 at this
  simpa using this

theorem G2_lin (h : P.Ok) {d : ℝ} (hd : 0 ≤ d) : P.G2 d ≤ P.c + d := by
  have h1 : √(P.c + d) ≤ P.c + d := Real.sqrt_le_self_iff.2 (Or.inr (by linarith [h.c]))
  have := mul_le_mul h.k01 h1 (Real.sqrt_nonneg _) zero_le_one
  unfold G2; linarith

/-- The potential after a step, crude form. -/
theorem V_le (h : P.Ok) {s : St} (hs : P.Inv s) : P.V s ≤ 1 + P.E + (P.c + P.d s) + 1 / 4 + P.K * Real.exp (P.θ * s.p) := by
  have h1 := h.E1; have h2 := h.c; have h3 := h.f; have h4 := h.K.1; have h5 := hs.1
  have h6 := Real.exp_pos (P.θ * s.p)
  unfold V
  split_ifs with a b
  · nlinarith [mul_pos h4 h6]
  · have := P.G1_le (P.d s) s.a; have := G2_lin h h5.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (show P.θ * s.p - P.d s ≤ P.θ * s.p by linarith)) h4.le
    linarith
  · have := P.G1_le (P.d s) s.a; have := G2_lin h h5.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (show P.θ * s.p - P.d s ≤ P.θ * s.p by linarith)) h4.le
    linarith

/-- The potential after a pass. -/
theorem V_pass (h : P.Ok) {s : St} {ξ Y : ℝ} (hs : P.d s ≤ ξ) :
    P.V (P.next s ξ Y) ≤ 2 + P.K * Real.exp (P.θ * (s.p / 2 + Y)) := by
  have hw : 0 < P.w := by linarith [h.w]
  obtain ⟨h1, h2⟩ := next_pass (Y := Y) hw hs
  have h3 := h.f; have h4 := h.K.1
  have ha : (P.next s ξ Y).a = 0 := by rw [next_eq_pass Y hs]
  have h6 := Real.exp_pos (P.θ * (s.p / 2 + Y))
  have h5 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (show P.θ * (s.p / 2 + Y) - P.d (P.next s ξ Y) ≤ P.θ * (s.p / 2 + Y) by linarith)) h4.le
  unfold V
  rw [ha, next_p]
  have := G1_small h h2; have := G2_small h h2
  split_ifs
  · nlinarith [mul_pos h4 h6]
  · linarith
  · linarith

end Par
end CriticalFK.P348
