import CriticalFK.P71Disks
import CriticalFK.P73RealRecursion
import CriticalFK.P161RingWords
import CriticalFK.S03StatementsRings

/-! Positivity and finiteness of the disk partition functions at the critical
fugacity, the three probability laws, and their atoms. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P84
open S03

theorem X_pos : 0 < X := by unfold X; positivity

theorem cX : cStar * X = 1 / 2 := by
  unfold X cStar F03.cStar
  have h : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [h]; field_simp; norm_num

theorem partition_finite (hg : U3_gasketWeights) (p : ℕ) : diskPartition p X ≠ ⊤ :=
  P73.diskPartition_ne_top_of_gasket hg P71.U3_disk_of p X X_pos.le le_rfl

theorem partition_ne_zero (hr : E3_3) (p : ℕ) : diskPartition p X ≠ 0 := by
  have h0 : diskPartition 0 X ≠ 0 := by rw [P71.partition_zero]; exact one_ne_zero
  have hX : ENNReal.ofReal X ≠ 0 := (ENNReal.ofReal_pos.mpr X_pos).ne'
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases p with _ | _ | p
    · exact h0
    · have h := hr.1 1 le_rfl X X_pos.le
      intro hz
      rw [Nat.zero_add] at hz
      rw [h] at hz
      have h1 := (add_eq_zero.mp hz).2
      have h2 := (ENNReal.tsum_eq_zero.mp h1) 0
      rcases mul_eq_zero.mp h2 with h3 | h3
      · simp only [gasketWeight, Nat.zero_add, one_ne_zero, ↓reduceIte, mul_eq_zero,
          OfNat.ofNat_ne_zero, false_or] at h3
        have h4 := (ENNReal.tsum_eq_zero.mp h3) 0
        simp [hX, P71.partition_zero] at h4
      · exact h0 h3
    · intro hz
      rw [show p + 1 + 1 = p + 2 by ring, hr.1 (p+2) (by omega) X X_pos.le] at hz
      have h1 := (add_eq_zero.mp hz).1
      have h2 := (Finset.sum_eq_zero_iff.mp h1) 0 (Finset.mem_range.mpr (by omega))
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h0 h3
      · exact ih p (by omega) (by simpa using h3)

theorem critical_probability (hg : U3_gasketWeights) (hr : E3_3) (p : ℕ) :
    IsProbabilityMeasure (criticalDisk p) :=
  ⟨by rw [criticalDisk, P71.boltzmann_univ,
    ENNReal.inv_mul_cancel (partition_ne_zero hr p) (partition_finite hg p)]⟩

theorem word_card_pos (k l : ℕ) : 0 < Fintype.card (RingWord k l) := by
  rw [P161.card_ringWord]; exact Nat.choose_pos (by omega)

theorem word_atom {k l : ℕ} (w : RingWord k l) :
    ringWordLaw k l {w} = (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹ := by
  rw [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] {w}),
    Set.indicator_apply]

theorem word_probability (k l : ℕ) : IsProbabilityMeasure (ringWordLaw k l) := by
  refine ⟨?_⟩
  rw [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (word_card_pos k l).ne') (by simp)

theorem laws_probability (hg : U3_gasketWeights) (hr : E3_3) (k l : ℕ) :
    IsProbabilityMeasure (ringWordLaw k l) ∧
      IsProbabilityMeasure (independentDisks k l) ∧ IsProbabilityMeasure (ringFillings k l) := by
  have h1 := critical_probability hg hr k
  have h2 := critical_probability hg hr l
  have h3 := word_probability k l
  have h4 : IsProbabilityMeasure (independentDisks k l) := by unfold independentDisks; infer_instance
  exact ⟨h3, h4, by unfold ringFillings; infer_instance⟩

theorem weight_toReal {p : ℕ} (D : Disk p) :
    (diskWeight X D).toReal = 2^diskLoops D * X^diskVolume D := by
  simp [diskWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal X_pos.le]

theorem filling_atom (hg : U3_gasketWeights) (hr : E3_3) {k l : ℕ}
    (q : RingWord k l × (Disk k × Disk l)) : (ringFillings k l).real {q} =
      ((k+l).choose k : ℝ)⁻¹ * ((2^diskLoops q.2.1 * X^diskVolume q.2.1 / F k X) *
        (2^diskLoops q.2.2 * X^diskVolume q.2.2 / F l X)) := by
  have h1 := critical_probability hg hr k
  have h2 := critical_probability hg hr l
  have h3 := word_probability k l
  obtain ⟨w, D, E⟩ := q
  have e : ({(w, D, E)} : Set (RingWord k l × (Disk k × Disk l))) = {w} ×ˢ ({D} ×ˢ {E}) := by
    rw [Set.singleton_prod_singleton, Set.singleton_prod_singleton]
  rw [Measure.real, e, ringFillings, independentDisks, Measure.prod_prod, Measure.prod_prod,
    word_atom, criticalDisk, criticalDisk, P71.boltzmann_atom, P71.boltzmann_atom,
    P161.card_ringWord, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_div, weight_toReal, weight_toReal]
  simp [F]

/-- The factors of the prefactor cancel against the atoms. -/
theorem prefactor_identity {n k l a b vD vE : ℕ} {Z' c₀ Fk Fl : ℝ} (hF : Fk ≠ 0) (hF' : Fl ≠ 0)
    (hc : c₀ ≠ 0) (hv : vD + vE + (k + l) = 2 * n) :
    4 * (n:ℝ) / (k + l : ℕ) * (c₀ * (1/2)^(k+l)) * (cStar ^ (-(k:ℤ)) * Fk) * (cStar ^ (-(l:ℤ)) * Fl) /
        (X ^ (2*n) * Z') * (c₀⁻¹ * ((2^a * X^vD / Fk) * (2^b * X^vE / Fl))) =
      Z'⁻¹ * (1 / (k + l : ℕ) * (2 * (n:ℝ) * 2^(a + b + 1))) := by
  have hX := X_pos.ne'
  have hcs : cStar ≠ 0 := by
    intro h; have := cX; rw [h] at this; norm_num at this
  have e1 : ((1:ℝ)/2)^(k+l) = cStar^k * cStar^l * X^(k+l) := by
    rw [← cX, mul_pow, pow_add cStar]
  have e2 : X^(2*n) = X^vD * X^vE * X^(k+l) := by rw [← hv, pow_add, pow_add]
  rw [e1, e2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_add, pow_add, pow_one]
  by_cases hZ : Z' = 0
  · simp [hZ]
  by_cases hN : ((k + l : ℕ) : ℝ) = 0
  · simp [hN]
  field_simp
  ring

#print axioms laws_probability
#print axioms filling_atom
#print axioms prefactor_identity
end CriticalFK.P84
