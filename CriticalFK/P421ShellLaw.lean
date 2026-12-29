import CriticalFK.P421RawLaw
import CriticalFK.S22DefsShell
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

def sideCode : F14.Side ≃ Fin 2 where
  toFun s := match s with | .left => 0 | .right => 1
  invFun a := if a = 0 then .left else .right
  left_inv s := by cases s <;> simp
  right_inv a := by fin_cases a <;> simp

def moveCode : S08.RawMove ≃ Fin 2 × ℤ := sideCode.prodCongr (Equiv.refl ℤ)

def wordCode (n : ℕ) : (Fin n → S08.RawMove) ≃ (Fin n → Fin 2 × ℤ) :=
  Equiv.piCongrRight (fun _ => moveCode)

def shellCode (n : Fin 2 → ℕ) :
    ((d : Fin 2) → Fin (n d) → S08.RawMove) ≃
    ((d : Fin 2) → Fin (n d) → Fin 2 × ℤ) :=
  Equiv.piCongrRight (fun d => wordCode (n d))

def pairedLaw (n : Fin 2 → ℕ) : Measure ((d : Fin 2) → Fin (n d) → S08.RawMove) :=
  Measure.pi (fun d => P33.wordLaw sideWeight (n d))

instance wordLaw_probability (n : ℕ) : IsProbabilityMeasure (P33.wordLaw sideWeight n) := by
  letI := sideWeight_logTail.isProbabilityMeasure_move
  unfold P33.wordLaw
  infer_instance

instance pairedLaw_probability (n : Fin 2 → ℕ) : IsProbabilityMeasure (pairedLaw n) := by
  unfold pairedLaw
  infer_instance

lemma shellIntegral_eq (n : Fin 2 → ℕ)
    (F : ((d : Fin 2) → Fin (n d) → Fin 2 × ℤ) → ℝ≥0∞) :
    S22.shellIntegral n F = ∫⁻ v, F (shellCode n v) ∂pairedLaw n := by
  letI := sideWeight_logTail.isProbabilityMeasure_move
  rw [lintegral_countable']
  unfold S22.shellIntegral
  rw [← (shellCode n).tsum_eq]
  apply tsum_congr
  intro v
  simp only [pairedLaw, P33.wordLaw, Measure.pi_singleton, P33.moveLaw_singleton,
    sideWeight_ennreal]
  exact mul_comm _ _

lemma pairedLaw_lintegral_eval (n : Fin 2 → ℕ) (d : Fin 2)
    (F : (Fin (n d) → S08.RawMove) → ℝ≥0∞) :
    (∫⁻ v, F (v d) ∂pairedLaw n) = ∫⁻ w, F w ∂P33.wordLaw sideWeight (n d) := by
  exact (measurePreserving_eval (fun d => P33.wordLaw sideWeight (n d)) d).lintegral_comp
    (measurable_of_countable _)

lemma shellIntegral_one (n : Fin 2 → ℕ) : S22.shellIntegral n (fun _ => 1) = 1 := by
  rw [shellIntegral_eq]
  simp

lemma shellOscillation_nonneg (n : Fin 2 → ℕ) (v) : 0 ≤ S22.shellOscillation n v := by
  unfold S22.shellOscillation F10.oscillation
  positivity

end CriticalFK.P421
