import CriticalFK.F14TutteBridge
import CriticalFK.P76PartitionReal

namespace CriticalFK.F14
open scoped ENNReal

/-- Mark every binary constructor with an activity parameter. -/
noncomputable def codeActivity (t : ℝ≥0∞) (d : DiskCode) : ℝ≥0∞ :=
  t ^ d.nodes * normalizedCodeWeight d

noncomputable def activityCoeff (t : ℝ≥0∞) : ℕ → ℝ≥0∞ := codeAggregate (codeActivity t)

theorem codeActivity_le {t : ℝ≥0∞} (ht : t ≤ 1) (d : DiskCode) :
    codeActivity t d ≤ normalizedCodeWeight d := by
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ht)

theorem activityCoeff_le {t : ℝ≥0∞} (ht : t ≤ 1) (p : ℕ) :
    activityCoeff t p ≤ normalizedPartition p := by
  rw [normalizedPartition_as_codes]
  apply ENNReal.tsum_le_tsum
  intro d
  split_ifs
  · exact codeActivity_le ht d
  · rfl

theorem activityCoeff_mass_le {t : ℝ≥0∞} (ht : t ≤ 1) :
    (∑' p, activityCoeff t p) ≤ 2 := by
  rw [← normalizedPartition_sum]
  exact ENNReal.tsum_le_tsum (activityCoeff_le ht)

theorem activityCoeff_zero (t : ℝ≥0∞) : activityCoeff t 0 = 1 := by
  unfold activityCoeff codeAggregate
  rw [tsum_eq_single DiskCode.point]
  · simp [codeActivity, DiskCode.nodes, DiskCode.perimeter, normalizedCodeWeight]
  · intro d hd
    by_cases hp : d.perimeter = 0
    · rw [if_pos hp, codeActivity, normalizedCodeWeight_eq]
      have hw : ¬ d.WellFormed := fun hw => hd (wellFormed_zero_perimeter d hw hp)
      simp [diskWeight, hw]
    · simp [hp]

theorem codeActivity_layer (t : ℝ≥0∞) (d : DiskCode) (hd : d ≠ .point) :
    codeActivity t d = t * diskLayer (codeActivity t) d := by
  cases d with
  | point => exact (hd rfl).elim
  | bridge a b =>
    simp only [codeActivity, DiskCode.nodes, normalizedCodeWeight, diskLayer,
      pow_add, pow_one]
    ring
  | ring p s ns a b =>
    simp only [codeActivity, DiskCode.nodes, normalizedCodeWeight, diskLayer,
      pow_add, pow_one]
    split_ifs
    · ring
    · simp only [mul_zero]

theorem activityCoeff_fixed (t : ℝ≥0∞) :
    P76.parameterStep t (activityCoeff t) = activityCoeff t := by
  funext p
  by_cases hp : p = 0
  · subst p
    simp [P76.parameterStep, activityCoeff_zero]
  · rw [P76.parameterStep, if_neg hp]
    change t * F10.diskStep (codeAggregate (codeActivity t)) p = _
    rw [← codeAggregate_layer (codeActivity t) p (Nat.pos_of_ne_zero hp)]
    change t * (∑' d, if d.perimeter = p then diskLayer (codeActivity t) d else 0) =
      ∑' d, if d.perimeter = p then codeActivity t d else 0
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro d
    by_cases hd : d.perimeter = p
    · have hn : d ≠ .point := by intro h; subst d; exact hp hd.symm
      rw [if_pos hd, if_pos hd, codeActivity_layer t d hn]
    · simp [hd]

theorem activityCoeff_one : activityCoeff 1 = normalizedPartition := by
  funext p
  simp [activityCoeff, codeAggregate, codeActivity, normalizedPartition_as_codes]

theorem activityCoeff_eq_parameterCoeff {t : ℝ≥0∞} (ht : t < 1) :
    activityCoeff t = P76.parameterCoeff t :=
  P76.parameterCoeff_unique ht (activityCoeff_fixed t) (activityCoeff_mass_le ht.le)

noncomputable def activityReal (t : ℝ) (p : ℕ) : ℝ :=
  (activityCoeff (ENNReal.ofReal t) p).toReal

theorem activityReal_zero (t : ℝ) : activityReal t 0 = 1 := by
  simp [activityReal, activityCoeff_zero]

theorem activityReal_summable_norm {t : ℝ} (ht : t ≤ 1) :
    Summable (fun p => ‖activityReal t p‖) := by
  simp only [activityReal, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top (by norm_num)
    (activityCoeff_mass_le (ENNReal.ofReal_le_one.mpr ht)))

theorem activityReal_normMass_le {t : ℝ} (ht : t ≤ 1) :
    (∑' p, ‖activityReal t p‖) ≤ 2 := by
  have hm := activityCoeff_mass_le (ENNReal.ofReal_le_one.mpr ht)
  have hf : (∑' p, activityCoeff (ENNReal.ofReal t) p) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hm
  simp only [activityReal, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hf
    (ENNReal.le_tsum (f := activityCoeff (ENNReal.ofReal t)) p))]
  simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hm

theorem activityReal_fixed {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : ℕ) :
    activityReal t (p + 1) = t * P76.realBilinear (activityReal t) (activityReal t) p := by
  have hf : (∑' p, activityCoeff (ENNReal.ofReal t) p) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (activityCoeff_mass_le (ENNReal.ofReal_le_one.mpr ht1))
  have he := congrFun (activityCoeff_fixed (ENNReal.ofReal t)) (p + 1)
  simp only [P76.parameterStep, Nat.succ_ne_zero, if_false, ← P76.diskBilinear_self] at he
  have h := congrArg ENNReal.toReal he.symm
  unfold activityReal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0,
    P76.diskBilinear_toReal hf hf] using h

end CriticalFK.F14
