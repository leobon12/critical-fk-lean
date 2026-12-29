import CriticalFK.P225Clock
import InteractingSLE.Spec.Sec6.DrivingUnconditional
import InteractingSLE.Foundations.Loewner.HullFilling
import QuantumZipper.Proofs.Thm14.FromThm13

/-! Turn a finite capacity parametrization into a stopped generated stage. -/
noncomputable section
open Set Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal
namespace CriticalFK.P225

namespace FiniteClock
variable {S : ℝ} (c : FiniteClock S) (W : ℝ → ℝ) (γ : ℝ → ℂ)

def stage : Stage where
  W t := W t
  V _ _ _ := 0
  life := (c.nn S : ℝ≥0∞)
  η t := γ (c.inverse t)

theorem stage_continuous (hγ : ContinuousOn γ (Icc 0 S)) :
    Continuous (c.stage W γ).η :=
  hγ.comp_continuous (c.continuous_inverse.comp NNReal.continuous_coe)
    (fun t => c.inverse_mem t)

theorem stage_at {t : ℝ} (ht : t ∈ Icc 0 S) :
    (c.stage W γ).η (c.nn t) = γ t := by
  change γ (c.inverse (c.nn t)) = γ t
  rw [c.inverse_nn ht]

theorem stage_track {t : ℝ} (ht : t ∈ Icc 0 S) :
    (c.stage W γ).η '' Icc 0 (c.nn t) = γ '' Icc 0 t := by
  change (γ ∘ fun s : ℝ≥0 => c.inverse s) '' _ = _
  rw [show (γ ∘ fun s : ℝ≥0 => c.inverse s) '' Icc 0 (c.nn t) =
    γ '' ((fun s : ℝ≥0 => c.inverse s) '' Icc 0 (c.nn t)) from
      (image_image γ (fun s : ℝ≥0 => c.inverse s) _).symm,
    c.track_inverse ht]

theorem stage_generated (hW : Continuous W)
    (hγ : ContinuousOn γ (Icc 0 S)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Icc 0 S) QuantumZipper.Hbar)
    (hhull : ∀ t ∈ Icc 0 S,
      QuantumZipper.fwdHull W (c.toFun t) = fillH (γ '' Icc 0 t)) :
    (c.stage W γ).generated := by
  have hcη := c.stage_continuous W γ hγ
  have hη0 : (c.stage W γ).η 0 = 0 := by simp [stage, h0]
  refine ⟨⟨hη0, hcη.continuousOn, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    change (s : ℝ≥0∞) < (c.nn S : ℝ≥0∞) at hs
    have hs' : s < c.nn S := by exact_mod_cast hs
    have hsR : (s : ℝ) ∈ Icc 0 (c.toFun S) :=
      ⟨s.coe_nonneg, by
        rw [← c.coe_nn ⟨c.nonneg, le_rfl⟩]
        exact_mod_cast hs'.le⟩
    let t := c.inverse s
    have ht : t ∈ Icc 0 S := c.inverse_mem s
    have he : c.nn t = s := by
      apply NNReal.coe_injective
      rw [c.coe_nn ht]
      exact c.at_inverse hsR
    have hdriver : QuantumZipper.fwdHull
        (fun r : ℝ => (c.stage W γ).W r.toNNReal) s = QuantumZipper.fwdHull W s :=
      QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn
        (hW.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)) hW
        s.coe_nonneg (fun r hr => by simp [Real.coe_toNNReal _ hr.1])
    rw [hdriver, ← he, c.coe_nn ht, hhull t ht, c.stage_track W γ ht]
    exact isFilling_fillH (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)))
  · intro s _
    exact hH (c.inverse_mem s)
  · intro s hs
    change (c.nn S : ℝ≥0∞) ≤ (s : ℝ≥0∞) at hs
    have hs' : c.nn S ≤ s := by exact_mod_cast hs
    have hsR : c.toFun S ≤ (s : ℝ) := by
      rw [← c.coe_nn ⟨c.nonneg, le_rfl⟩]
      exact_mod_cast hs'
    change γ (c.inverse s) = γ (c.inverse ((c.nn S : ℝ≥0∞).toNNReal : ℝ≥0))
    rw [ENNReal.toNNReal_coe, c.inverse_after hsR, c.inverse_nn ⟨c.nonneg, le_rfl⟩]
  · exact fun h => False.elim ((ENNReal.coe_ne_top : (c.nn S : ℝ≥0∞) ≠ ⊤) h)

end FiniteClock

/-- Finite geometric data needed by the driving theorem. There is no driver,
capacity clock, or path-identification conclusion in these hypotheses. -/
def AdmissibleLift (γ : ℝ → ℂ) (S : ℝ) : Prop :=
  0 ≤ S ∧ ContinuousOn γ (Icc 0 S) ∧ InjOn γ (Icc 0 S) ∧ γ 0 = 0 ∧
  MapsTo γ (Icc 0 S) QuantumZipper.Hbar ∧
  Sec6.DrivingCriterionA γ S ∧
  interior {t ∈ Ioo 0 S | (γ t).im = 0} = ∅

/-- The closed-interval form of the driving theorem, including a zero lifetime. -/
theorem finite_stage (γ : ℝ → ℂ) (S : ℝ) (h : AdmissibleLift γ S) :
    ∃ c : FiniteClock S, ∃ a : Stage,
      Continuous a.W ∧ a.generated ∧ Continuous a.η ∧
      a.life = (c.nn S : ℝ≥0∞) ∧
      ∀ t ∈ Icc 0 S, a.η (c.nn t) = γ t := by
  obtain ⟨hS, hc, hi, h0, hH, ha, hb⟩ := h
  rcases hS.eq_or_lt with hS | hS
  · subst S
    let c : FiniteClock 0 := ⟨le_rfl, id, rfl,
      strictMono_id.strictMonoOn _, continuous_id.continuousOn⟩
    let a : Stage :=
      { W := fun _ => 0, V := fun _ _ _ => 0, life := 0, η := fun _ => 0 }
    refine ⟨c, a, continuous_const, ?_, continuous_const, by simp [a], ?_⟩
    · refine ⟨⟨rfl, continuousOn_const, fun t ht => ?_⟩,
        fun _ _ => le_rfl, fun _ _ => rfl, fun ht => ?_⟩
      · exact False.elim (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ t) ht)
      · exact False.elim (ENNReal.zero_ne_top ht)
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simpa [ht0, a] using h0.symm
  · obtain ⟨W, hW, _, τ, hτ0, hτm, hτc, hτ⟩ :=
      Sec6.exists_driver_of_drivingCriteria hS hc h0
        (Sec6.hasSimpleApproxOn_of_injOn hS hc hi h0 hH) ha
        (Sec6.drivingCriterionB_of_injOn hi hb)
    let c : FiniteClock S := ⟨hS.le, τ, hτ0, hτm, hτc⟩
    refine ⟨c, c.stage W γ, hW.comp NNReal.continuous_coe,
      c.stage_generated W γ hW hc h0 hH (fun t ht => (hτ t ht).2.1),
      c.stage_continuous W γ hc, rfl, fun t ht => c.stage_at W γ ht⟩

#print axioms finite_stage
end CriticalFK.P225
