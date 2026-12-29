import CriticalFK.S32StatementsLimits
import CriticalFK.S32StatementsCircles
import CriticalFK.S32StatementsTransfer
import CriticalFK.P59Basic
import IGBlueprint.Lib.N76_1ScalarReadings

/-! Measurability of the actual approximants and projections of the common measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P59.Boundary
open S32

lemma zero_mem_gap : (0 : ℝ) ∈ Icc (0 : ℝ) gapMax := ⟨le_rfl, by positivity⟩

lemma gap_subset {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) gapMax) : δ ∈ Icc (0 : ℝ) 1 := by
  have hs : criticalExponent ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ criticalExponent := Real.sqrt_nonneg _
  refine ⟨hδ.1, hδ.2.trans ?_⟩
  dsimp only [gapMax]
  nlinarith

lemma line_continuous (hR : S31.A3_Regularity) {z r t₀ : ℝ} {K : Set ℝ}
    (ha : Admissible z r K t₀) :
    ∀ᵐ h ∂S01.diskLaw z r,
      ContinuousOn (fun p : ℝ × ℝ => circle (U := S01.diskWindow z r) h p.1 p.2)
        (K ×ˢ Ici t₀) := by
  filter_upwards [(hR (z : ℂ) r ha.1).2 _ t₀ (admissible_real_image ha)] with h hh
  have hf : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd
  have hc := hh.comp hf.continuousOn
    (show MapsTo (fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (K ×ˢ Ici t₀)
      ((Complex.ofReal '' K) ×ˢ Ici t₀) from fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2⟩)
  exact hc

lemma measurable_circle_fixed {U : Window} (T : ℝ) :
    Measurable (fun p : Fld U × ℝ => circle (U := U) p.1 p.2 T) := by
  have hm : Measurable (fun p : Fld U × ℝ => (p.1, (p.2 : ℂ))) :=
    measurable_fst.prodMk (Complex.continuous_ofReal.measurable.comp measurable_snd)
  exact (P59.measurable_circle_fixed (U := U) T).comp
    (f := fun p : Fld U × ℝ => (p.1, (p.2 : ℂ))) hm

lemma measurable_measure_integral {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} (hM : Measurable M) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun ω => ∫ x, f x ∂M ω) := by
  let κ : ProbabilityTheory.Kernel Ω ℝ := ⟨M, hM⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

lemma measurable_exponential {U : Window} (γ T : ℝ) :
    Measurable (fun p : Fld U × ℝ => exponential (U := U) γ T p.1 p.2) := by
  unfold exponential S32.Kernel.exponential
  exact ((measurable_const.mul (measurable_circle_fixed (U := U) T)).sub measurable_const).exp

lemma measurable_mass {U : Window} (f : C(ℝ, ℝ))
    {N : Fld U → ℝ → ℝ} (hN : Measurable (Function.uncurry N)) :
    Measurable (mass f N) :=
  ((f.continuous.measurable.comp measurable_snd).mul hN).stronglyMeasurable.integral_prod_right.measurable

lemma measurable_addMass {U : Window} (δ T : ℝ) (f : C(ℝ, ℝ)) :
    Measurable (addMass (U := U) δ T f) :=
  measurable_mass (U := U) f (measurable_exponential (U := U) (criticalExponent - δ) T)

lemma measurable_derivMass {U : Window} (T : ℝ) (f : C(ℝ, ℝ)) :
    Measurable (derivMass (U := U) T f) :=
  measurable_mass (U := U) f ((measurable_const.sub (measurable_circle_fixed (U := U) T)).mul
    (measurable_exponential (U := U) criticalExponent T))

lemma diskCandidate_diskChaos (hE : S32.E1_Existence) {z : ℝ} {r : ℝ} (hr : 0 < r) :
    DiskCandidate z r (diskChaos z r) := by
  have he := hE z r hr
  simpa only [diskChaos, dite_eq_left he] using he.choose_spec

/-- The signed approximants are measurable at every real log time, including junk scales. -/
theorem E2_Derivative_from_inputs (hE : CriticalFK.S32.E1_Existence) :
    CriticalFK.S32.E2_Derivative := by
  intro z r hr K hK hKD f hf
  have h := (diskCandidate_diskChaos hE hr).2.2 K hK hKD f hf
  exact ⟨fun T => (measurable_derivMass T f).aemeasurable, h.1, h.2.1⟩

/-- The unrestricted near-critical limit is part of the common candidate;
its approximants are measurable by the genuine subcritical input. -/
theorem E4_NearCritical_from_inputs (hE : CriticalFK.S32.E1_Existence)
    (hS : CriticalFK.S32.R_Subcritical) : CriticalFK.S32.E4_NearCritical := by
  intro z r hr K hK hKD f hf
  refine ⟨?_, ((diskCandidate_diskChaos hE hr).2.2 K hK hKD f hf).2.2.2⟩
  intro γ hγ
  exact ((measurable_measure_integral (hS z r hr γ hγ).1
    f.continuous.measurable).div_const _).aemeasurable

end CriticalFK.P59.Boundary
