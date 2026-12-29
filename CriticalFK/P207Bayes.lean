import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Bayes' rule for one fixed joint tilt. The normalizing factor may depend
on the observed prefix; the field density itself is not changed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace CriticalFK.P207

/-- A density of an observation commutes with pushing forward to that
observation, with measurability required only under the actual law. -/
theorem map_withDensity_of_aemeasurable
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (F : X → Y) (hF : AEMeasurable F μ)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (fun x => w (F x))).map F = (μ.map F).withDensity w := by
  have hB (G : X → Y) (hG : Measurable G) :
      (μ.withDensity (fun x => w (G x))).map G = (μ.map G).withDensity w := by
    ext s hs
    rw [Measure.map_apply hG hs, withDensity_apply _ (hG hs),
      withDensity_apply _ hs, setLIntegral_map hs hw hG]
  calc
    (μ.withDensity (fun x => w (F x))).map F =
        (μ.withDensity (fun x => w (F x))).map (hF.mk F) :=
      Measure.map_congr ((withDensity_absolutelyContinuous μ _).ae_le hF.ae_eq_mk)
    _ = (μ.withDensity (fun x => w (hF.mk F x))).map (hF.mk F) := by
      exact congrArg (Measure.map (hF.mk F))
        (withDensity_congr_ae (hF.ae_eq_mk.fun_comp w))
    _ = (μ.map (hF.mk F)).withDensity w := hB _ hF.measurable_mk
    _ = (μ.map F).withDensity w := by rw [Measure.map_congr hF.ae_eq_mk]

theorem conditional_rnDeriv_of_joint_tilt
    {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (P T : Measure (A × X)) [IsFiniteMeasure P] [IsFiniteMeasure T]
    (K L : Kernel A X) [IsFiniteKernel K] [IsFiniteKernel L]
    (hP : P = P.fst.compProd K) (hT : T = T.fst.compProd L)
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (hpos : ∀ᵐ z ∂P, 0 < w z.2)
    (hTilt : T = P.withDensity (fun z => w z.2)) :
    ∀ᵐ a ∂P.fst, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      (L a).rnDeriv (K a) =ᵐ[K a] fun x => c * w x := by
  have hPT : P ≪ T := by
    rw [hTilt]
    exact withDensity_absolutelyContinuous' (hw.comp measurable_snd).aemeasurable
      (hpos.mono fun _ h => h.ne')
  have hMarg : P.fst ≪ T.fst := hPT.map measurable_fst
  have hMargPos := Measure.rnDeriv_pos' hMarg
  have hMargFin := Measure.rnDeriv_lt_top T.fst P.fst
  have hJoint : T.rnDeriv P =ᵐ[P]
      fun z => T.fst.rnDeriv P.fst z.1 * L.rnDeriv K z.1 z.2 := by
    have h := rnDeriv_measure_compProd T.fst P.fst L K
    rwa [← hT, ← hP] at h
  have hDensity : T.rnDeriv P =ᵐ[P] fun z => w z.2 := by
    rw [hTilt]
    exact P.rnDeriv_withDensity (hw.comp measurable_snd)
  have hProduct : ∀ᵐ z ∂P.fst.compProd K,
      T.fst.rnDeriv P.fst z.1 * L.rnDeriv K z.1 z.2 = w z.2 := by
    rw [← hP]
    exact hJoint.symm.trans hDensity
  filter_upwards [hMargPos, hMargFin, Measure.ae_ae_of_ae_compProd hProduct]
    with a ha0 hat ha
  refine ⟨(T.fst.rnDeriv P.fst a)⁻¹, ENNReal.inv_pos.mpr hat.ne,
    ENNReal.inv_lt_top.mpr ha0, ?_⟩
  filter_upwards [ha, L.rnDeriv_eq_rnDeriv_measure (η := K) (a := a)] with x hx hr
  rw [← hr, ← hx, ← mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hat.ne, one_mul]

/-- An arbitrary selected disintegration is equal almost everywhere to
the probability kernel. No global finite-kernel property of the selector
is assumed. -/
theorem conditional_kernel_unique
    {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (P : Measure (A × X)) [IsFiniteMeasure P]
    (K : Kernel A X) (hP : P = P.fst.compProd K) :
    K =ᵐ[P.fst] P.condKernel := by
  classical
  by_cases hz : P = 0
  · change ∀ᵐ a ∂P.fst, K a = P.condKernel a
    simp [hz]
  letI : P.IsCondKernel K := ⟨hP.symm⟩
  letI : IsSFiniteKernel K := Measure.IsCondKernel.isSFiniteKernel P K hz
  let A₀ : Set A := {a | K a univ = 1}
  have hA : MeasurableSet A₀ :=
    measurableSet_eq_fun (K.measurable_coe MeasurableSet.univ) measurable_const
  have hAe : ∀ᵐ a ∂P.fst, a ∈ A₀ := by
    filter_upwards [eq_condKernel_of_measure_eq_compProd' K hP MeasurableSet.univ]
      with a ha
    simpa [A₀] using ha
  let K₀ := Kernel.piecewise hA K P.condKernel
  letI : IsMarkovKernel K₀ := ⟨fun a => by
    constructor
    by_cases ha : a ∈ A₀
    · simpa only [K₀, Kernel.piecewise_apply, if_pos ha] using
        (show K a univ = 1 from ha)
    · simp [K₀, Kernel.piecewise_apply, ha]⟩
  have hEq : K₀ =ᵐ[P.fst] K := hAe.mono fun a ha => by
    simp [K₀, Kernel.piecewise_apply, ha]
  have hP₀ : P = P.fst.compProd K₀ :=
    hP.trans (Measure.compProd_congr hEq).symm
  exact hEq.symm.trans (eq_condKernel_of_measure_eq_compProd K₀ hP₀)

/-- Bayes' rule also holds for arbitrary total kernel selectors satisfying
the actual disintegration equations. Their values off the marginal law
need not be finite measures. -/
theorem selected_conditional_rnDeriv_of_joint_tilt
    {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (P T : Measure (A × X)) [IsFiniteMeasure P] [IsFiniteMeasure T]
    (K L : Kernel A X)
    (hP : P = P.fst.compProd K) (hT : T = T.fst.compProd L)
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (hpos : ∀ᵐ z ∂P, 0 < w z.2)
    (hTilt : T = P.withDensity (fun z => w z.2)) :
    ∀ᵐ a ∂P.fst, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      (L a).rnDeriv (K a) =ᵐ[K a] fun x => c * w x := by
  have hPT : P ≪ T := by
    rw [hTilt]
    exact withDensity_absolutelyContinuous' (hw.comp measurable_snd).aemeasurable
      (hpos.mono fun _ h => h.ne')
  have h := conditional_rnDeriv_of_joint_tilt P T P.condKernel T.condKernel
    (P.disintegrate P.condKernel).symm (T.disintegrate T.condKernel).symm
    w hw hpos hTilt
  filter_upwards [h, conditional_kernel_unique P K hP,
    (hPT.map measurable_fst).ae_le (conditional_kernel_unique T L hT)]
    with a ha hK hL
  simpa only [hK, hL] using ha

end CriticalFK.P207
