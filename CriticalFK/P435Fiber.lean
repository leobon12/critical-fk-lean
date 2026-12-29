import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! P435, part 4: measure theory for the masses. Two families of measures on the line with the same integrals are equal at almost every
parameter; the density of an integral of products. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace CriticalFK.P435

/-- The half-line of lengths. -/
abbrev pos : Measure ℝ := volume.restrict (Ioi 0)

theorem ae_fiber {K K' : ℝ → Measure ℝ} (hf : ∀ T, 0 < T → IsFiniteMeasure (K T))
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun T => K T A) pos) (hm' : ∀ A, MeasurableSet A → AEMeasurable (fun T => K' T A) pos)
    (h : ∀ A S, MeasurableSet A → MeasurableSet S → ∫⁻ T in S, K T A ∂pos = ∫⁻ T in S, K' T A ∂pos) :
    ∀ᵐ T ∂pos, K T = K' T := by
  have h1 : ∀ A, MeasurableSet A → ∀ᵐ T ∂pos, K T A = K' T A := fun A hA =>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hm A hA) (hm' A hA) fun S hS _ => h A S hA hS
  filter_upwards [ae_all_iff.2 fun q : ℚ => h1 (Iio (q : ℝ)) measurableSet_Iio, h1 univ MeasurableSet.univ,
    ae_restrict_mem measurableSet_Ioi] with T a1 a2 a3
  have := hf T a3
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat) Real.isPiSystem_Iio_rat (fun s hs => ?_) a2
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact a1 q

/-- `∫ dT K(T) ⊗ K'(T)` has the density `∫ dT w(a,T) n(T,t)` if `K(T)`, `K'(T)` have the densities `w(·,T)`, `n(T,·)`. -/
theorem weld_density {w n : ℝ × ℝ → ℝ≥0∞} (hw : Measurable w) (hn : Measurable n) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, ∫⁻ a, ∫⁻ t, f (a, t) ∂pos.withDensity (fun t => n (T, t)) ∂pos.withDensity (fun a => w (a, T)) ∂pos =
      ∫⁻ p, f p * ∫⁻ T, w (p.1, T) * n (T, p.2) ∂pos ∂pos.prod pos := by
  have m1 : Measurable fun q : ℝ × ℝ × ℝ => w (q.2.1, q.1) * (n (q.1, q.2.2) * f q.2) :=
    (hw.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      ((hn.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hf.comp measurable_snd))
  have m2 : Measurable fun p : ℝ × ℝ => ∫⁻ T, w (p.1, T) * n (T, p.2) ∂pos :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => w (q.1.1, q.2) * n (q.2, q.1.2))
      ((hw.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hn.comp (measurable_snd.prodMk measurable_fst.snd)))
  have e : ∀ T, ∫⁻ a, ∫⁻ t, f (a, t) ∂pos.withDensity (fun t => n (T, t)) ∂pos.withDensity (fun a => w (a, T)) =
      ∫⁻ p, w (p.1, T) * (n (T, p.2) * f p) ∂pos.prod pos := fun T => by
    have k1 : Measurable fun t => n (T, t) := hn.comp measurable_prodMk_left
    have k2 : Measurable fun a => w (a, T) := hw.comp measurable_prodMk_right
    have k3 : Measurable fun p : ℝ × ℝ => n (T, p.2) * f p := (k1.comp measurable_snd).mul hf
    have k4 : ∀ a, ∫⁻ t, f (a, t) ∂pos.withDensity (fun t => n (T, t)) = ∫⁻ t, n (T, t) * f (a, t) ∂pos := fun a =>
      lintegral_withDensity_eq_lintegral_mul _ k1 (hf.comp measurable_prodMk_left)
    have k5 : Measurable fun p : ℝ × ℝ => w (p.1, T) * (n (T, p.2) * f p) := (k2.comp measurable_fst).mul k3
    simp only [k4]
    rw [lintegral_withDensity_eq_lintegral_mul _ k2 k3.lintegral_prod_right', lintegral_prod _ k5.aemeasurable]
    exact lintegral_congr fun a => (lintegral_const_mul _ (k3.comp measurable_prodMk_left)).symm
  simp only [e]
  rw [lintegral_lintegral_swap m1.aemeasurable]
  refine lintegral_congr fun p => ?_
  have k6 : Measurable fun T => w (p.1, T) * n (T, p.2) := (hw.comp measurable_prodMk_left).mul (hn.comp measurable_prodMk_right)
  rw [← lintegral_const_mul _ k6]
  exact lintegral_congr fun T => by show w (p.1, T) * (n (T, p.2) * f p) = f p * (w (p.1, T) * n (T, p.2)); ring

end CriticalFK.P435
