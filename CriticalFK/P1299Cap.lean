import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Two laws on a countable set compared through the capped quotient of their atoms. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1299

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

theorem measure_le_of_atoms {μ ν : Measure A} (h : ∀ a, μ {a} ≤ ν {a}) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s _ => ?_
  have e : ∀ m : Measure A, m s = ∑' a : s, m {(a : A)} := fun m => by
    conv_lhs => rw [← biUnion_of_singleton s]
    exact measure_biUnion s.to_countable (fun a _ b _ hab => disjoint_singleton.2 hab)
      fun a _ => measurableSet_singleton a
  rw [e μ, e ν]
  exact ENNReal.tsum_le_tsum fun a => h a

/-- Capped quotient of the atoms. -/
def cap (α R : Measure A) (M : ℝ) (a : A) : ℝ≥0∞ := min (α {a} / R {a}) (ENNReal.ofReal M)

omit [Countable A] [MeasurableSingletonClass A] in
theorem cap_toReal_le (α R : Measure A) {M : ℝ} (hM : 0 ≤ M) (a : A) : (cap α R M a).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM (min_le_right _ _)

omit [Countable A] in
theorem density_atom (R : Measure A) (w : A → ℝ≥0∞) (a : A) :
    R.withDensity w {a} = w a * R {a} := by
  rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton]

theorem cap_density_le (α R : Measure A) (M : ℝ) : R.withDensity (cap α R M) ≤ α :=
  measure_le_of_atoms fun a => by
    rw [density_atom]
    refine (mul_le_mul' (min_le_left _ _) le_rfl).trans ?_
    rw [mul_comm]
    exact ENNReal.mul_div_le

theorem le_cap_density (α R : Measure A) [IsFiniteMeasure R] (M : ℝ) :
    α.restrict {a | α {a} / R {a} ≤ ENNReal.ofReal M} ≤ R.withDensity (cap α R M) :=
  measure_le_of_atoms fun a => by
    rw [density_atom, Measure.restrict_apply (measurableSet_singleton a)]
    by_cases h : α {a} / R {a} ≤ ENNReal.ofReal M
    · refine (measure_mono inter_subset_left).trans ?_
      rw [cap, min_eq_left h]
      by_cases h0 : R {a} = 0
      · by_cases h1 : α {a} = 0
        · rw [h1]; exact bot_le
        · rw [h0, ENNReal.div_zero h1] at h
          exact absurd h (not_le.2 ENNReal.ofReal_lt_top)
      · rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
    · have : ({a} ∩ {a | α {a} / R {a} ≤ ENNReal.ofReal M} : Set A) = ∅ := by
        ext b
        simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hb⟩
        exact h hb
      rw [this, measure_empty]
      exact bot_le

variable {α R : Measure A} [IsFiniteMeasure α] [IsFiniteMeasure R] {G : A → ℝ} {C : ℝ}

theorem bdd_integrable (μ : Measure A) [IsFiniteMeasure μ] {G : A → ℝ} {C : ℝ}
    (h : ∀ a, |G a| ≤ C) : Integrable G μ :=
  Integrable.of_bound (measurable_of_countable G).aestronglyMeasurable C (.of_forall h)

theorem integral_cap (M : ℝ) :
    ∫ a, G a ∂R.withDensity (cap α R M) = ∫ a, (cap α R M a).toReal * G a ∂R := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := cap α R M) (measurable_of_countable _)
    (.of_forall fun a => (min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)]
  rfl

theorem cap_integral_le (h0 : ∀ a, 0 ≤ G a) (hC : ∀ a, G a ≤ C) (M : ℝ) :
    ∫ a, (cap α R M a).toReal * G a ∂R ≤ ∫ a, G a ∂α := by
  rw [← integral_cap]
  exact integral_mono_measure (cap_density_le α R M) (.of_forall h0)
    (bdd_integrable α fun a => by rw [abs_of_nonneg (h0 a)]; exact hC a)

theorem integral_le_cap (h0 : ∀ a, 0 ≤ G a) (hC : ∀ a, G a ≤ C) (M : ℝ) :
    ∫ a, G a ∂α ≤ ∫ a, (cap α R M a).toReal * G a ∂R +
      C * α.real {a | ENNReal.ofReal M < α {a} / R {a}} := by
  have hm : MeasurableSet {a | α {a} / R {a} ≤ ENNReal.ofReal M} := (to_countable _).measurableSet
  have hG : ∀ a, |G a| ≤ C := fun a => by rw [abs_of_nonneg (h0 a)]; exact hC a
  have hfin : IsFiniteMeasure (R.withDensity (cap α R M)) :=
    isFiniteMeasure_of_le α (cap_density_le α R M)
  rw [← integral_add_compl hm (bdd_integrable α hG), ← integral_cap]
  refine add_le_add (integral_mono_measure (le_cap_density α R M) (.of_forall h0)
    (bdd_integrable _ hG)) ?_
  have e : {a | α {a} / R {a} ≤ ENNReal.ofReal M}ᶜ = {a | ENNReal.ofReal M < α {a} / R {a}} := by
    ext a; simp
  rw [e]
  refine (setIntegral_mono (bdd_integrable α hG).integrableOn (integrable_const C).integrableOn
    hC).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

#print axioms integral_le_cap
end CriticalFK.P1299
