import CriticalFK.S49Statements3
import CriticalFK.P53Selector
import CriticalFK.P53Shift
import CriticalFK.P44TailSeries
import CriticalFK.P44CouplingPaths

/-! P619: areas as Borel functions of the field; slabs around the span; the integral over the height of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

/-- Area of the inside near the loop. -/
def annulus (ρ : ℝ) (k : PField) : ℝ≥0∞ := S41.area 2 k {u | ρ < ‖u‖}

theorem meas_annulus (ρ : ℝ) : MeasurableSet {u : ℂ | ρ < ‖u‖} := measurableSet_lt measurable_const measurable_norm

theorem area_crit {U : Window} (h : Fld U) : S41.area 2 h = criticalChaos h := ite_eq_left rfl

theorem measurable_area {U : Window} {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun h : Fld U => S41.area 2 h S := by
  simp only [area_crit]
  exact (Measure.measurable_coe hS).comp (P53.measurable_criticalChaos _)

theorem area_shift {U : Window} (h : Fld U) (s : ℝ) (S : Set ℂ) : S41.area 2 (shift h s) S = ENNReal.ofReal (Real.exp (2 * s)) * S41.area 2 h S := by
  rw [area_crit, area_crit, P53.criticalChaos_shift]; rfl

/-- Number of units which cover the span and `K` more. -/
def wide (K : ℕ) (a : ChainShape) : ℕ := ⌈a.2.1⌉₊ + K

theorem measurable_wide (K : ℕ) : Measurable (wide K) := (Nat.measurable_ceil.comp measurable_snd.fst).add_const K

theorem span_le_wide (K : ℕ) (a : ChainShape) : a.2.1 + K ≤ wide K a := by
  unfold wide; push_cast; linarith [Nat.le_ceil a.2.1]

/-- A slab around the span, with integer ends. -/
def slabI (K : ℕ) (t : ℝ) (a : ChainShape) : Set ℂ := cylinderSlab (⌊t⌋ - wide K a) (⌊t⌋ + wide K a)

theorem meas_slabI (K : ℕ) (t : ℝ) (a : ChainShape) : MeasurableSet (slabI K t a) := P44.measurableSet_slab _ _

theorem slab_sub {K : ℕ} {ρ : ℝ} (hK1 : 1 ≤ (K : ℝ)) (hK : 1 - Real.log ρ ≤ K) (t : ℝ) (a : ChainShape) :
    cylinderSlab (t - a.2.1 + Real.log ρ) (t + a.2.1) ⊆ slabI K t a := by
  rintro z ⟨h0, h1, h2⟩
  have hw := span_le_wide K a
  have h3 := Int.floor_le t
  have h4 := (Int.lt_floor_add_one t).le
  exact ⟨h0, by linarith, by linarith⟩

/-- The area of a slab with integer ends. -/
def slabN (h : CField) (n : ℤ × ℕ) : ℝ≥0∞ := S41.area 2 h (cylinderSlab ((n.1 : ℝ) - (n.2 : ℝ)) ((n.1 : ℝ) + (n.2 : ℝ)))

theorem measurable_slabN : Measurable fun p : CField × (ℤ × ℕ) => slabN p.1 p.2 :=
  measurable_from_prod_countable_left fun n => measurable_area (U := deletedPlane) (S := cylinderSlab ((n.1 : ℝ) - (n.2 : ℝ)) ((n.1 : ℝ) + (n.2 : ℝ))) (P44.measurableSet_slab _ _)

section
attribute [local irreducible] slabN
theorem measurable_slabN' (K : ℕ) : Measurable fun p : CField × ℝ × ChainShape => slabN p.1 (⌊p.2.1⌋, wide K p.2.2) := by
  have h2 : Measurable fun p : CField × ℝ × ChainShape => (p.1, (⌊p.2.1⌋, wide K p.2.2)) :=
    measurable_fst.prodMk ((Int.measurable_floor.comp measurable_snd.fst).prodMk ((measurable_wide K).comp measurable_snd.snd))
  exact measurable_slabN.comp h2
end

theorem measurable_slabArea (K : ℕ) : Measurable fun p : CField × ℝ × ChainShape => S41.area 2 p.1 (slabI K p.2.1 p.2.2) := measurable_slabN' K

/-- A bounded power of the length. -/
def len (s l : ℝ) : ℝ≥0∞ := if 0 < l then ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log l|)) else 0

theorem measurable_len (s : ℝ) : Measurable (len s) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-! ## The integral over the height of the field -/

theorem exp_line {s : ℝ} (hs : 0 < s) (c : ℝ) : ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-s * |m + c|)) = ENNReal.ofReal (2 / s) := by
  rw [lintegral_add_right_eq_self (fun m : ℝ => ENNReal.ofReal (Real.exp (-s * |m|))) c]
  have h1 : ∫ x : ℝ, Real.exp (-s * |x|) = 2 / s := by
    rw [integral_comp_abs (f := fun x => Real.exp (-s * x)), integral_exp_mul_Ioi (by linarith : -s < 0) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp
  have hi : Integrable fun x : ℝ => Real.exp (-s * |x|) := Integrable.of_integral_ne_zero (by rw [h1]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun m => (Real.exp_pos _).le), h1]

theorem len_height {s : ℝ} (hs : 0 < s) (l₀ : ℝ) (x y z : ℝ≥0∞) :
    ∫⁻ m : ℝ, len s (Real.exp m * l₀) * (x + y + z * (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal ((Real.exp m * l₀) ^ 2)) ^ s) ∂((2 : ℝ≥0∞) • volume) ≤
      ENNReal.ofReal (4 / s * Real.exp s) * (x + y + z) := by
  have h1 : ∀ m : ℝ, len s (Real.exp m * l₀) * (x + y + z * (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal ((Real.exp m * l₀) ^ 2)) ^ s) ≤
      ENNReal.ofReal (Real.exp (-s * |m + Real.log l₀|)) * (ENNReal.ofReal (Real.exp s) * (x + y + z)) := by
    intro m
    unfold len
    split_ifs with h
    swap
    · rw [zero_mul]; exact bot_le
    have h0 : 0 < l₀ := pos_of_mul_pos_right h (Real.exp_pos m).le
    have hlog : Real.log (Real.exp m * l₀) = m + Real.log l₀ := by rw [Real.log_mul (Real.exp_pos m).ne' h0.ne', Real.log_exp]
    have hq : (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal ((Real.exp m * l₀) ^ 2)) ^ s = ENNReal.ofReal (Real.exp (s - 2 * s * (m + Real.log l₀))) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      have e2 : (Real.exp m * l₀) ^ 2 = Real.exp (2 * (m + Real.log l₀)) := by
        rw [← hlog, two_mul, Real.exp_add, Real.exp_log h, sq]
      rw [e2, ← Real.exp_sub, ← Real.exp_mul]; congr 1; ring
    rw [hq, hlog]
    set c := m + Real.log l₀
    have a1 : ENNReal.ofReal (Real.exp (-(3 * s) * |c|)) ≤ ENNReal.ofReal (Real.exp (-s * |c|)) * ENNReal.ofReal (Real.exp s) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hs.le (abs_nonneg c)]))
    have a2 : ENNReal.ofReal (Real.exp (-(3 * s) * |c|)) * ENNReal.ofReal (Real.exp (s - 2 * s * c)) ≤ ENNReal.ofReal (Real.exp (-s * |c|)) * ENNReal.ofReal (Real.exp s) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c) hs.le]))
    calc _ = ENNReal.ofReal (Real.exp (-(3 * s) * |c|)) * (x + y) +
          ENNReal.ofReal (Real.exp (-(3 * s) * |c|)) * ENNReal.ofReal (Real.exp (s - 2 * s * c)) * z := by ring
      _ ≤ ENNReal.ofReal (Real.exp (-s * |c|)) * ENNReal.ofReal (Real.exp s) * (x + y) + ENNReal.ofReal (Real.exp (-s * |c|)) * ENNReal.ofReal (Real.exp s) * z := by gcongr
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_smul_measure, lintegral_mul_const _ (by fun_prop), exp_line hs, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  refine le_of_eq ?_
  congr 1
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end CriticalFK.P619
