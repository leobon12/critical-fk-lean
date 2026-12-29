import CriticalFK.P564Disintegration
import CriticalFK.P564Cov

/-! The asymptotic independence of readings and rest follows if it holds along every sequence
of valid keys whose scales converge. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical BoundedContinuousFunction
namespace CriticalFK.P564

variable {X A S U N : Type*} [MeasurableSpace X] [Countable A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A]
  [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  [TopologicalSpace.PseudoMetrizableSpace U]
  [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [TopologicalSpace.PseudoMetrizableSpace N]
  {μ : ℕ → Measure X} {key : ℕ → X → A} {σ : ℕ → A → S} {V : ℕ → A → Prop}
  {read : ℕ → X → S × U} {rest : ℕ → X → N} {J : Measure ((S × U) × N)}

/-- The mass of a conditional law is at most one. -/
theorem cond_mass (m : Measure X) (s : Set X) : (m[|s]).real univ ≤ 1 := by
  have h : m[|s] univ ≤ 1 := by
    rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

theorem cond_finite (m : Measure X) (s : Set X) : IsFiniteMeasure (m[|s]) := ⟨by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top⟩

theorem cond_integral_le (m : Measure X) (s : Set X) {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂m[|s]| ≤ C := by
  have := cond_finite m s
  refine (norm_integral_le_of_norm_le_const (f := f) (C := C) (.of_forall h)).trans ?_
  exact (mul_le_mul_of_nonneg_left (cond_mass m s) hC).trans_eq (mul_one C)

theorem independent (hμ : ∀ j, IsFiniteMeasure (μ j)) (hkey : ∀ j, Measurable (key j))
    (hread : ∀ j, Measurable (read j)) (hrest : ∀ j, Measurable (rest j))
    (hJ : S03.WeakLimit (fun j => (μ j).map fun x => (read j x, rest j x)) J)
    (hσ : ∀ j, ∀ᵐ x ∂μ j, (read j x).1 = σ j (key j x))
    (hV : Tendsto (fun j => μ j {x | ¬ V j (key j x)}) atTop (𝓝 0))
    (φ : (S × U) →ᵇ ℝ) (ψ : N →ᵇ ℝ)
    (hc : ∀ᵐ s ∂J.fst.fst, ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) →
      Tendsto (fun j => σ j (a j)) atTop (𝓝 s) → Tendsto (fun j =>
        ∫ x, φ (read j x) * ψ (rest j x) ∂(μ j)[|{x | key j x = a j}] -
          (∫ x, φ (read j x) ∂(μ j)[|{x | key j x = a j}]) *
            ∫ x, ψ (rest j x) ∂(μ j)[|{x | key j x = a j}]) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, φ (read j x) *
      (ψ (rest j x) - ∫ n, ψ n ∂((μ j)[|{x' | key j x' = key j x}]).map (rest j)) ∂μ j)
        atTop (𝓝 0) := by
  let G : ℕ → A → ℝ := fun j k => ∫ x, φ (read j x) * ψ (rest j x) ∂(μ j)[|{x | key j x = k}] -
    (∫ x, φ (read j x) ∂(μ j)[|{x | key j x = k}]) * ∫ x, ψ (rest j x) ∂(μ j)[|{x | key j x = k}]
  have hφ : ∀ e, |φ e| ≤ ‖φ‖ := φ.norm_coe_le_norm
  have hψ : ∀ e, |ψ e| ≤ ‖ψ‖ := ψ.norm_coe_le_norm
  have hp : ∀ j x, |φ (read j x) * ψ (rest j x)| ≤ ‖φ‖ * ‖ψ‖ := fun j x => by
    rw [abs_mul]
    exact mul_le_mul (hφ _) (hψ _) (abs_nonneg _) (norm_nonneg _)
  have h0 : 0 ≤ ‖φ‖ * ‖ψ‖ := by positivity
  have hG : ∀ j k, |G j k| ≤ ‖φ‖ * ‖ψ‖ + ‖φ‖ * ‖ψ‖ := fun j k => by
    refine (abs_sub _ _).trans (add_le_add (cond_integral_le _ _ h0 (hp j)) ?_)
    rw [abs_mul]
    exact mul_le_mul (cond_integral_le _ _ (norm_nonneg _) fun _ => hφ _)
      (cond_integral_le _ _ (norm_nonneg _) fun _ => hψ _) (abs_nonneg _) (norm_nonneg _)
  have hrm : ∀ j, AEMeasurable (fun x => (read j x, rest j x)) (μ j) := fun j =>
    ((hread j).prodMk (hrest j)).aemeasurable
  have h1 := key_integral_tendsto hμ hkey hrm hJ hσ hV (G := G) (add_nonneg h0 h0) hG
    (g := fun _ => 0) measurable_const hc (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, one_mul, integral_zero] at h1
  refine h1.congr fun j => ?_
  have := hμ j
  have mφ : Measurable fun x => φ (read j x) := φ.continuous.measurable.comp (hread j)
  have mψ : Measurable fun x => ψ (rest j x) := ψ.continuous.measurable.comp (hrest j)
  let M : A → ℝ := fun k => ∫ x, ψ (rest j x) ∂(μ j)[|{x | key j x = k}]
  have hM : ∀ k, |M k| ≤ ‖ψ‖ := fun k => cond_integral_le _ _ (norm_nonneg _) fun _ => hψ _
  have e0 : ∀ x, ∫ n, ψ n ∂((μ j)[|{x' | key j x' = key j x}]).map (rest j) = M (key j x) :=
    fun x => integral_map (hrest j).aemeasurable ψ.continuous.measurable.aestronglyMeasurable
  simp only [e0]
  have mM : Measurable fun x => M (key j x) := (measurable_of_countable M).comp (hkey j)
  have mall : Measurable fun x => φ (read j x) * (ψ (rest j x) - M (key j x)) :=
    mφ.mul (mψ.sub mM)
  rw [integral_given_key (hkey j) mall.aestronglyMeasurable
    (C := ‖φ‖ * (‖ψ‖ + ‖ψ‖)) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hφ _) ((abs_sub _ _).trans (add_le_add (hψ _) (hM _))) (abs_nonneg _)
        (norm_nonneg _))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let m := (μ j)[|{x' | key j x' = key j x}]
  have hm : IsFiniteMeasure m := cond_finite _ _
  have hs : MeasurableSet {x' | key j x' = key j x} := hkey j (measurableSet_singleton _)
  have hae : ∀ᵐ y ∂m, key j y = key j x := ae_cond_mem hs
  have i1 : Integrable (fun y => φ (read j y) * ψ (rest j y)) m :=
    .of_bound (mφ.mul mψ).aestronglyMeasurable _ (.of_forall (hp j))
  have i2 : Integrable (fun y => φ (read j y) * M (key j x)) m :=
    .of_bound (mφ.mul_const _).aestronglyMeasurable (‖φ‖ * ‖ψ‖) (.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (hφ _) (hM _) (norm_nonneg _) (norm_nonneg _))
  change G j (key j x) = ∫ y, φ (read j y) * (ψ (rest j y) - M (key j y)) ∂m
  have e1 : ∫ y, φ (read j y) * (ψ (rest j y) - M (key j y)) ∂m =
      ∫ y, (φ (read j y) * ψ (rest j y) - φ (read j y) * M (key j x)) ∂m :=
    integral_congr_ae (hae.mono fun y hy => by simp only [hy, mul_sub])
  rw [e1, integral_sub i1 i2, integral_mul_const]

#print axioms independent
end CriticalFK.P564
