import CriticalFK.P1596Runs
import CriticalFK.P1596Norm

/-! P1596: mass of given runs and of one event in each of the two fillings, under the mixed code with two free tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1596
open I01 S03 S48 P659

def codeSet (k l : ℕ) (r : List ℕ) (F : Bool → Set FanInput) : Set (P191.CutCode × (Bool → Seeds)) :=
  {z | (z.1.1 = (k,l) ∧ wordRuns z.1.2.1 = r) ∧ ∀ s, (codeDisk z.1 s, z.2 s) ∈ F s}

/-- Probability of the event F for the tape, in a fixed disk. -/
def tapeMass (F : Set FanInput) (D : S08.Filling) : ℝ≥0∞ := seedsLaw (Prod.mk D ⁻¹' F)

theorem codeSet_measurable {k l : ℕ} {r : List ℕ} {F : Bool → Set FanInput} (hF : ∀ s, MeasurableSet (F s)) :
    MeasurableSet (codeSet k l r F) := by
  have e : codeSet k l r F = ⋃ c : P191.CutCode, {c} ×ˢ
      (if c.1 = (k,l) ∧ wordRuns c.2.1 = r then univ.pi fun s => Prod.mk (codeDisk c s) ⁻¹' F s else ∅) := by
    ext ⟨c, U⟩
    simp only [codeSet, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rfl, by rw [ite_eq_left h1]; exact fun s _ => h2 s⟩
    · rintro ⟨c', rfl, h⟩
      split_ifs at h with h1
      · exact ⟨h1, fun s => h s trivial⟩
      · exact h.elim
  rw [e]
  refine MeasurableSet.iUnion fun c => (MeasurableSet.of_discrete).prod ?_
  split_ifs
  · exact MeasurableSet.univ_pi fun s => measurable_prodMk_left (hF s)
  · exact .empty

theorem fan_integral {n : ℕ} {F : Set FanInput} (hF : MeasurableSet F) :
    ∫⁻ D, tapeMass F ⟨n, D⟩ ∂criticalDisk n = fanLaw n F := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  rw [fanLaw, Measure.prod_apply hF, lintegral_map (measurable_measure_prodMk_left hF) .of_discrete]
  rfl

theorem code_mass {P : ℝ} (hP : 0 < P) {k l : ℕ} (hk : 0 < k) (r : List ℕ) {F : Bool → Set FanInput}
    (hF : ∀ s, MeasurableSet (F s)) :
    ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (codeSet k l r F) ≤
      (codeIntensity P univ)⁻¹ * (ENNReal.ofReal (perimeterDensity P k) *
        (((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (r.map S13.geometricRunMass).prod) *
          (fanLaw k (F false) * fanLaw l (F true))) := by
  have hr : U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP
  have : IsProbabilityMeasure (ringWordLaw k l) := (hr.2.2.2 k l).1
  set H : P191.CutCode → ℝ≥0∞ := fun c => if c.1 = (k,l) ∧ wordRuns c.2.1 = r then
    tapeMass (F false) (codeDisk c false) * tapeMass (F true) (codeDisk c true) else 0 with hH
  have h1 : ∀ c, (Measure.pi fun _ : Bool => seedsLaw) (Prod.mk c ⁻¹' codeSet k l r F) = H c := by
    intro c
    by_cases hc : c.1 = (k,l) ∧ wordRuns c.2.1 = r
    · have : Prod.mk c ⁻¹' codeSet k l r F = univ.pi fun s => Prod.mk (codeDisk c s) ⁻¹' F s := by
        ext U; simp only [mem_preimage, codeSet, mem_ofPred_eq, hc, true_and, mem_pi, mem_univ, true_implies]
      rw [this, Measure.pi_pi, Fintype.prod_bool, hH]
      dsimp only
      rw [ite_eq_left hc, mul_comm]; rfl
    · have : Prod.mk c ⁻¹' codeSet k l r F = ∅ := eq_empty_of_forall_notMem fun U hU => hc hU.1
      rw [this, measure_empty, hH]
      dsimp only
      rw [ite_eq_right hc]
  rw [Measure.prod_apply (codeSet_measurable hF)]
  simp only [h1]
  have e : mixedCode P = (codeIntensity P univ)⁻¹ • codeIntensity P := rfl
  rw [e, lintegral_smul_measure, smul_eq_mul]
  gcongr
  rw [codeIntensity, lintegral_sum_measure, tsum_eq_single (k,l)]
  · have h2 : ∫⁻ q, H ⟨(k,l),q⟩ ∂ringFillings k l =
        ringWordLaw k l {w | wordRuns w = r} * (fanLaw k (F false) * fanLaw l (F true)) := by
      rw [← fan_integral (hF false), ← fan_integral (hF true), ← lintegral_indicator_one (MeasurableSet.of_discrete),
        ← lintegral_prod_mul (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable,
        ← lintegral_prod_mul (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
      refine lintegral_congr fun q => ?_
      by_cases hq : wordRuns q.1 = r
      · simp [hH, hq, Set.indicator, codeDisk]
      · simp [hH, hq, Set.indicator]
    have h3 : ENNReal.ofReal (perimeterDensity P k * ringKernel k l) * ∫⁻ q, H ⟨(k,l),q⟩ ∂ringFillings k l ≤
        ENNReal.ofReal (perimeterDensity P k) *
          (((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (r.map S13.geometricRunMass).prod) *
          (fanLaw k (F false) * fanLaw l (F true)) := by
      rw [h2, ENNReal.ofReal_mul (density_nonneg P k), mul_assoc, ← mul_assoc (ENNReal.ofReal (ringKernel k l)),
        ← mul_assoc (ENNReal.ofReal (perimeterDensity P k))]
      exact mul_le_mul_left (mul_le_mul_right (words_mass hk r) _) _
    split_ifs with hw
    · rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete, smul_eq_mul]
      exact h3
    · rw [lintegral_zero_measure]; exact zero_le
  · intro p hp
    split_ifs with hw
    · rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete]
      have : ∀ q, H ⟨p,q⟩ = 0 := fun q => ite_eq_right fun h => hp h.1
      simp [this]
    · exact lintegral_zero_measure _

end CriticalFK.P1596
