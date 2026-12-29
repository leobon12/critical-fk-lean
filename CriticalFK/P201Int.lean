import CriticalFK.P201Cross

/-! P201: the phase system with the heights `-λ, 0, λ` for the layer `(2λ, 2λ)`, and the estimate for
crossings of the cells below its nodes with a constant value. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- The phase system with integer heights. -/
def Xs : Ps where
  a := 2 * lm4
  b := 2 * lm4
  X := {-lm4, 0, lm4}
  ht x := x
  d := lm4
  ha := by linarith [lm4_pos]
  hb := by linarith [lm4_pos]
  hd := lm4_pos
  hX x hx := by
    have := lm4_pos
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  near x _ := by have := lm4_pos; constructor <;> linarith
  n1 x hx := by
    rcases hx with rfl | rfl | rfl
    · right; left; ring
    · left; left; ring
    · left; right; left; ring
  n2 x hx := by
    rcases hx with rfl | rfl | rfl
    · left; right; left; ring
    · left; right; right; show _ = _; ring
    · right; right; ring
  jump x _ y _ h := by
    have := lm4_pos
    rcases h with rfl | rfl
    · rw [show x - lm4 - x = -lm4 by ring, abs_neg, abs_of_pos this]
    · rw [show x + lm4 - x = lm4 by ring, abs_of_pos this]

/-- The weights of the lines are `-1` and `0`. -/
theorem wt_Xs (t : Ty) : Wt (wl (Xs.yl t) (Xs.ht t.x) (Pm.sg t.k)) (wr (Xs.yl t) (Xs.ht t.x) (Pm.sg t.k)) := by
  have hl := lm4_pos
  have e : ∀ x, Xs.ht x = x := fun _ => rfl
  obtain ⟨k, x⟩ := t
  have a1 : (x + lm4 - x) / lm4 = 1 := by rw [add_sub_cancel_left, div_self hl.ne']
  have a2 : (x - lm4 - x) / lm4 = -1 := by rw [sub_sub_cancel_left, neg_div, div_self hl.ne']
  rcases k <;> constructor <;> simp only [wl, wr, Ps.yl, Ps.v1, Ps.v2, Pm.sg, e, sub_self, mul_zero, zero_div,
    one_mul, neg_one_mul, neg_div, a1, a2] <;> norm_num

theorem St_Xs {t : Ty} (h : ¬ Xs.Leaf t) : Xs.St t = std (Xs.yl t) (Xs.ht t.x) (Pm.sg t.k) := ite_eq_right h

theorem vt_of {x : ℝ} (hx : x ∈ Xs.X) (k : Kd) : Xs.Vt ⟨k, x⟩ := Or.inl hx

theorem nl_of {x : ℝ} (hx : x ∈ Xs.X) (k : Kd) : ¬ Xs.Leaf ⟨k, x⟩ := fun h => by
  have h1 := Xs.hX x hx
  rcases h.2 with e | e
  · have e : x = -Xs.a := e
    rw [e] at h1; exact lt_irrefl _ h1.1
  · have e : x = Xs.b := e
    rw [e] at h1; exact lt_irrefl _ h1.2

variable {α C : ℝ}

/-- The cells near to `1` and `-1`. -/
theorem nb_est (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X) {e : ℝ} (he : 0 < e) :
    (Ts Xs ⟨.P, y⟩).P {ω | NB ((Ts Xs ⟨.P, y⟩).rg (Typed.Nf Xs (tyT Xs ⟨.P, y⟩) 0) ω) e} ≤
      ENNReal.ofReal (2 * C * e ^ α) := by
  have hv := vt_of hy .P
  have hnl := nl_of hy .P
  have h := Ts_ok hv
  have hS : (Ts Xs ⟨.P, y⟩).S [] = std (Xs.yl ⟨.P, y⟩) (Xs.ht y) (Pm.sg .P) := St_Xs hnl
  have hw := wt_Xs ⟨.P, y⟩
  set l := wl (Xs.yl ⟨.P, y⟩) (Xs.ht (⟨.P, y⟩ : Ty).x) (Pm.sg (⟨.P, y⟩ : Ty).k) with hl
  set r := wr (Xs.yl ⟨.P, y⟩) (Xs.ht (⟨.P, y⟩ : Ty).x) (Pm.sg (⟨.P, y⟩ : Ty).k) with hr
  have hlaw : ((Ts Xs ⟨.P, y⟩).S []).law = ln l r := by rw [hS]; rfl
  have hpr := fun ν => (h ν).prob
  have hmp : MeasurePreserving (fun ω : Om => ω []) (Ts Xs ⟨.P, y⟩).P (ln l r) := by
    rw [← hlaw]
    exact measurePreserving_eval_infinitePi (fun ν => ((Ts Xs ⟨.P, y⟩).S ν).law) []
  have hP2 : IsProbabilityMeasure (ln l r) := by rw [← hlaw]; exact hpr []
  have key : ∀ X : ℝ, X ≠ 0 → ln l r (N10_6.nearPoint X (e * |X|)) ≤ ENNReal.ofReal (C * e ^ α) := fun X hX => by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hE.est l r hw X hX e he)
  have hC : 0 ≤ C * e ^ α := by have := hE.one; positivity
  calc _ ≤ (Ts Xs ⟨.P, y⟩).P ((fun ω : Om => ω []) ⁻¹'
        (N10_6.nearPoint 1 (e * |(1 : ℝ)|) ∪ N10_6.nearPoint (-1) (e * |(-1 : ℝ)|))) :=
        measure_mono fun ω hω => nb_sub (τ := tyT Xs ⟨.P, y⟩) h hnl (l := l) (r := r) (fun i => by rw [hS]; rfl)
          (fun i => by rw [hS]; rfl) hω
    _ ≤ _ := hmp.measure_preimage_le _
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * e ^ α) + ENNReal.ofReal (C * e ^ α) :=
        add_le_add (key 1 one_ne_zero) (key (-1) (by norm_num))
    _ = _ := by rw [← ENNReal.ofReal_add hC hC]; congr 1; ring

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}

/-- **The estimate for crossings** of the cells of a layer which begins with the value `y`. -/
theorem cross_est (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X)
    (hR : Rgn P (2 * lm4 + y) (2 * lm4 - y) D m) (x : ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (hR0 : 0 < R) :
    P {ω | Cross (D ω) x ρ R} ≤ ENNReal.ofReal (8 * C * (ρ / R) ^ (α / 2)) := by
  have hC := hE.one
  have hα := hE.pos
  have hα1 := hE.le
  have h4 : (4 : ℝ) ^ α ≤ 4 := by
    calc (4 : ℝ) ^ α ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 4 := Real.rpow_one 4
  by_cases hs : 4 * ρ ≤ R
  · have hX := Xs.hX y hy
    have ha : 0 < 2 * lm4 + y := by have : -(2 * lm4) < y := hX.1; linarith
    have hb : 0 < 2 * lm4 - y := by have : y < 2 * lm4 := hX.2; linarith
    have hv := vt_of hy .P
    have hP := (Ts_ok hv).prob
    have hR' : Rgn (Ts Xs ⟨.P, y⟩).P (2 * lm4 + y) (2 * lm4 - y) _ _ :=
      (Ts_typed hv).rgn' (Ts_ok hv) (y := y) rfl (Ts_ni hv)
    have he : 0 < 4 * √(ρ / R) := by have := Real.sqrt_pos.2 (div_pos hρ hR0); linarith
    refine (cross_le hR hR' ha hb (by linarith [lm4_pos]) x hρ hs).trans ((nb_est hE hy he).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (4 * √(ρ / R)) ^ α = 4 ^ α * (ρ / R) ^ (α / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [e]
    calc 2 * C * (4 ^ α * (ρ / R) ^ (α / 2)) ≤ 2 * C * (4 * (ρ / R) ^ (α / 2)) := by gcongr
      _ = _ := by ring
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 / 4 ≤ ρ / R := by rw [le_div_iff₀ hR0]; linarith
    have h2 : (1 / 4 : ℝ) ≤ (ρ / R) ^ (α / 2) := by
      calc (1 / 4 : ℝ) = (1 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4) ^ (α / 2) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h1 (by linarith)
    nlinarith

end
end CriticalFK.P201
