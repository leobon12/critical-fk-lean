import CriticalFK.P50AbsoluteContinuity
import CriticalFK.S01StatementsLocalLaws

/-! Final assembly of L2.7 from the named predecessor statements. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open S01

theorem measurable_section {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (F : A × B → C) (hF : Measurable F) (a : A) :
    Measurable (fun b => F (a, b)) :=
  hF.comp (measurable_const.prodMk measurable_id)

theorem aemeasurable_prod_action {Ω A B C : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (F : A × B → C) (hF : Measurable F) (P : Measure Ω) (Q : Measure B) [SFinite Q]
    (h : Ω → A) (hh : AEMeasurable h P) :
    AEMeasurable (fun x : Ω × B => F (h x.1, x.2)) (P.prod Q) := by
  have hf : AEMeasurable (fun x : Ω × B => h x.1) (P.prod Q) :=
    hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact hF.comp_aemeasurable (hf.prodMk measurable_snd.aemeasurable)

theorem translationDensity_probability {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (q s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hq.2.2.1 (ae_of_all _ fun s => (hq.2.1 s).le),
    hq.2.2.2, ENNReal.ofReal_one]

theorem translated_probability {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) :
    IsProbabilityMeasure (translatedLaw shapeLaw q) := by
  letI := translationDensity_probability hq
  unfold translatedLaw
  infer_instance

theorem aemeasurable_translated {P : Measure ShapeSample} {h : ShapeSample → CylinderField}
    (hh : AEMeasurable h P) {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) :
    AEMeasurable (fun x : ShapeSample × ℝ => translateCylinder x.2 (h x.1))
      (translatedLaw P q) := by
  letI := translationDensity_probability hq
  exact aemeasurable_prod_action (fun p : CylinderField × ℝ => translateCylinder p.2 p.1)
    measurable_translate P (volume.withDensity (fun s => ENNReal.ofReal (q s))) h hh

theorem measurable_shape_of (hU : CriticalFK.S01.U2_2_Coupling) (a : ℝ) :
    Measurable (cylinderShape a) :=
  measurable_section (fun x : ℝ × ShapeSample => cylinderShape x.1 x.2) hU.2.1 a

theorem cylinderField_measurable_of (hU : CriticalFK.S01.U2_2_Coupling)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : AEMeasurable (cylinderField γ) shapeLaw := by
  have hd : 0 ≤ drift γ := by
    unfold drift
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hγ.1).2
    nlinarith [hγ.1, hγ.2]
  have hM := (hU.2.2.2.2.2.2 γ hγ (drift γ) hd).1
  have hL : AEMeasurable (L_gamma γ) shapeLaw :=
    (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hM
  exact Lib.N25_2.measurable_shiftMap.comp_aemeasurable
    ((measurable_shape_of hU (drift γ)).aemeasurable.prodMk
      (hL.ennreal_toReal.log.neg.div_const γ))

/-- L2.7: all translations are integrated out before asserting local absolute continuity. -/
theorem L2_7_of (hE : CriticalFK.S01.E2_5) (hU : CriticalFK.S01.U2_2_Coupling) :
    CriticalFK.S01.L2_7 := by
  constructor
  · intro q hq
    have hm := aemeasurable_translated (P := shapeLaw) hE.1.aemeasurable hq
    refine ⟨translated_probability hq, hm, ?_⟩
    exact finiteSlab_ac 0 (measurable_shape_of hU 0) shapeLaw
      Measure.AbsolutelyContinuous.rfl criticalCylinderField
      (fun ω => -Real.log (criticalTotal ω).toReal / 2) (fun _ => rfl) q hm
  · have hs : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    refine ⟨(Real.sqrt 2 + 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro γ hγ q hq
    have hγ' : γ ∈ Ioo (0 : ℝ) 2 :=
      ⟨by linarith [hγ.1, Real.sqrt_nonneg 2], hγ.2⟩
    have hP : tiltedShapeLaw γ ≪ shapeLaw := withDensity_absolutelyContinuous _ _
    have hm := aemeasurable_translated ((cylinderField_measurable_of hU hγ').mono_ac hP) hq
    refine ⟨hm, ?_⟩
    exact finiteSlab_ac (drift γ) (measurable_shape_of hU (drift γ))
      (tiltedShapeLaw γ) hP (cylinderField γ)
      (fun ω => -Real.log (L_gamma γ ω).toReal / γ) (fun _ => rfl) q hm

end CriticalFK.P50

#print axioms CriticalFK.P50.L2_7_of
