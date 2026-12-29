import CriticalFK.P494FiniteBad
import CriticalFK.P494Base

/-! P494: the window law of the codes is the sum of the cells with the base weights. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03 S09

def windowWeight (a b : ℝ) (side : Bool) (n : ℕ) (p : ℕ × ℕ) : ℝ≥0∞ :=
  if scaleWindow a b n (tested side p) then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0

theorem codeWindow_sum {a : ℝ} (ha : 0 < a) (b : ℝ) (side : Bool) (n : ℕ) :
    codeWindow a b side n = Measure.sum fun p : ℕ × ℕ => windowWeight a b side n p • cellCode n p.1 p.2 := by
  have mS : MeasurableSet {c : P191.CutCode | scaleWindow a b n (if side then c.1.2 else c.1.1)} := .of_discrete
  rw [codeWindow, P191.fillingIntensity, Measure.restrict_sum _ mS]
  congr 1; funext p
  have mk : Measurable (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) := .of_discrete
  by_cases h : scaleWindow a b n (tested side p)
  · have hp : 0 < p.1 + p.2 := by
      by_contra h0
      have h1 : tested side p = 0 := by unfold tested; split <;> omega
      have h2 := h.1
      rw [h1, Nat.cast_zero, zero_div] at h2
      linarith
    have e1 : (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) ⁻¹' {c | scaleWindow a b n (if side then c.1.2 else c.1.1)} = univ :=
      eq_univ_of_forall fun q => h
    rw [ite_eq_left hp, windowWeight, ite_eq_left h, cellCode, Measure.restrict_smul, Measure.restrict_map mk mS, e1, Measure.restrict_univ,
      P191.prefactor_eq, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, smul_smul, mul_comm]
  · rw [windowWeight, ite_eq_right h, zero_smul]
    have e1 : (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) ⁻¹' {c | scaleWindow a b n (if side then c.1.2 else c.1.1)} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => h hq
    split
    · rw [Measure.restrict_smul, Measure.restrict_map mk mS, e1, Measure.restrict_empty, Measure.map_zero, smul_zero]
    · exact Measure.restrict_zero _

/-- The mass of a cell, with the first disk as the free one. -/
theorem cell_mass_first (n k l : ℕ) {K : ℝ} (hK : ∀ out : ℕ, (n : ℝ) * volumeMass k (2 * (n : ℤ) - out) ≤ K) : cellCode n k l univ ≤ ENNReal.ofReal K := by
  have m1 := measurable_codeOf k l
  let S : Set (RingWord k l × (S08.Filling × S08.Filling)) := {q | k + l + vol q.2.1 + vol q.2.2 = 2 * n}
  have mS : MeasurableSet S :=
    measurableSet_eq_fun (((measurable_vol.comp measurable_snd.fst).const_add (k + l)).add (measurable_vol.comp measurable_snd.snd)) measurable_const
  rw [cellCode_eq, Measure.map_smul _ m1.aemeasurable, Measure.smul_apply, Measure.map_apply m1 .univ, preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  change (n : ℝ≥0∞) * ((ringWordLaw k l).prod ((fillLaw k).prod (fillLaw l))) S ≤ _
  rw [Measure.prod_apply mS, ← lintegral_const_mul _ (measurable_measure_prodMk_left mS)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) fun w => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have mSw : MeasurableSet (Prod.mk w ⁻¹' S) := measurable_prodMk_left mS
  change (n : ℝ≥0∞) * ((fillLaw k).prod (fillLaw l)) (Prod.mk w ⁻¹' S) ≤ _
  rw [Measure.prod_apply_symm mSw, ← lintegral_const_mul _ (measurable_measure_prodMk_right mSw)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) fun E => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have e2 : (fun D => (D, E)) ⁻¹' (Prod.mk w ⁻¹' S) = {D : S08.Filling | (vol D : ℤ) = 2 * (n : ℤ) - (k + l + vol E : ℕ)} := by
    ext D
    change k + l + vol D + vol E = 2 * n ↔ (vol D : ℤ) = 2 * (n : ℤ) - (k + l + vol E : ℕ)
    omega
  change (n : ℝ≥0∞) * fillLaw k ((fun D => (D, E)) ⁻¹' (Prod.mk w ⁻¹' S)) ≤ _
  rw [e2, fill_volume, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (hK _)

/-- The mass of a cell whose tested perimeter has bounded local masses. -/
theorem cell_mass_tested (side : Bool) (n : ℕ) (p : ℕ × ℕ) {K : ℝ}
    (hK : ∀ out : ℕ, (n : ℝ) * volumeMass (tested side p) (2 * (n : ℤ) - out) ≤ K) : cellCode n p.1 p.2 univ ≤ ENNReal.ofReal K := by
  cases side
  · exact cell_mass_first n p.1 p.2 hK
  · exact cell_mass_le n p.1 p.2 hK

end CriticalFK.P494
