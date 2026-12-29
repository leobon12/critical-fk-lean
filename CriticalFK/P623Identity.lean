import CriticalFK.P623Unweight
import CriticalFK.S49Statements4

/-! P623: cancellation of the separated density in a cut record. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace CriticalFK.P623

abbrev pairRead (r : S08.CutRecord) := (r.2.1, r.2.2.2)

theorem measurable_pairRead : Measurable pairRead := by fun_prop

theorem identity_of_positive
    (hpos : ∀ᵐ x ∂S08.criticalDecoratedPalm,
      0 < S08.sideArea (S08.forgetPalm x) ∧ S08.sideArea (S08.forgetPalm x) < 1) :
    S49.E5_identity := by
  rintro ⟨J, hJ, hpair, hvalid, -, -⟩
  let f : S08.DecoratedPalmPoint → ℝ≥0∞ :=
    fun x => S08.separationWeight (S08.sideArea (S08.forgetPalm x))
  let g : S08.QuantumPair × (Bool → ST3.LoopCollection) → ℝ≥0∞ :=
    fun q => S08.separationWeight q.1.1.2
  have hf : Measurable f := P170.measurable_separationWeight.comp
    (P170.measurable_sideArea.comp P170.measurable_forget)
  have hg : Measurable g := P170.measurable_separationWeight.comp measurable_fst.fst.snd
  let ν := S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
    (ST3.nestedDiskLaw 1 zero_lt_one)
  have hν : J.map pairRead = ν.withDensity g := by
    rw [hpair]
    exact prod_withDensity_left
      (P170.measurable_separationWeight.comp measurable_fst.snd)
  have hfg : ∀ᵐ r ∂J, f r.1 = g (pairRead r) := by
    filter_upwards [hvalid] with r hr
    exact congrArg S08.separationWeight hr.1.2.2.2.2.1.symm
  have hf0 : ∀ᵐ x ∂S08.criticalDecoratedPalm, f x ≠ 0 :=
    hpos.mono fun _ h => (separationWeight_pos h.1 h.2).ne'
  have hg0 : ∀ᵐ q ∂ν, g q ≠ 0 := by
    have hq : ∀ᵐ q ∂ν, 0 < q.1.1.2 ∧ q.1.1.2 < 1 :=
      Measure.quasiMeasurePreserving_fst.ae (quantumPair_positive S08.criticalPalmConstant)
    exact hq.mono fun _ h => (separationWeight_pos h.1 h.2).ne'
  obtain ⟨ha, hb, hac⟩ := unweight_coupling J S08.criticalDecoratedPalm ν
    Prod.fst pairRead measurable_fst measurable_pairRead f g hf hg hJ hν hfg
    hf0 (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) hg0
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  refine ⟨J.withDensity (fun r => (f r.1)⁻¹), ha, hb, hac hvalid,
    measurable_fst.aemeasurable, measurable_pairRead.aemeasurable⟩

end CriticalFK.P623
