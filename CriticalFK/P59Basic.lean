import CriticalFK.S31StatementsLimits
import CriticalFK.S31StatementsCircles
import CriticalFK.S01StatementsLocal
import IGBlueprint.Lib.N76_1ScalarReadings

/-! Measurability of the actual approximants and projections of the common measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P59
open S31

lemma measurable_circle (U : Window) :
    Measurable (fun p : Fld U × ℂ × ℝ => circle (U := U) p.1 p.2.1 p.2.2) :=
  (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg.exp))

lemma measurable_circle_fixed {U : Window} (T : ℝ) :
    Measurable (fun p : Fld U × ℂ => circle (U := U) p.1 p.2 T) := by
  have h : Measurable (fun p : Fld U × ℂ × ℝ => quantumCircle p.1 p.2.1 p.2.2) :=
    IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U
  have hm : Measurable (fun p : Fld U × ℂ => (p.1, p.2, Real.exp (-T))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact h.comp hm

lemma measurable_exponential {U : Window} (γ T : ℝ) :
    Measurable (fun p : Fld U × ℂ => exponential (U := U) γ T p.1 p.2) := by
  unfold exponential
  exact ((measurable_const.mul (measurable_circle_fixed (U := U) T)).sub measurable_const).exp

lemma measurable_mass {U : Window} (f : C(ℂ, ℝ))
    {N : Fld U → ℂ → ℝ} (hN : Measurable (Function.uncurry N)) :
    Measurable (mass f N) :=
  ((f.continuous.measurable.comp measurable_snd).mul hN).stronglyMeasurable.integral_prod_right.measurable

lemma measurable_addMass {U : Window} (δ T : ℝ) (f : C(ℂ, ℝ)) :
    Measurable (addMass (U := U) δ T f) :=
  measurable_mass (U := U) f (measurable_exponential (U := U) (2 - δ) T)

lemma measurable_derivMass {U : Window} (T : ℝ) (f : C(ℂ, ℝ)) :
    Measurable (derivMass (U := U) T f) :=
  measurable_mass (U := U) f ((measurable_const.sub (measurable_circle_fixed (U := U) T)).mul
    (measurable_exponential (U := U) 2 T))

lemma diskCandidate_diskChaos (hE : S31.E1_Existence) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    DiskCandidate z r (diskChaos z r) := by
  have he := hE z r hr
  simpa only [diskChaos, dite_eq_left he] using he.choose_spec

/-- The signed approximants are measurable at every real log time, including junk scales. -/
theorem E2_Derivative_from_inputs (hE : CriticalFK.S31.E1_Existence) :
    CriticalFK.S31.E2_Derivative := by
  intro z r hr K hK hKD f hf
  have h := (diskCandidate_diskChaos hE hr).2.2 K hK hKD f hf
  exact ⟨fun T => (measurable_derivMass T f).aemeasurable, h.1, h.2.1⟩

/-- The unrestricted near-critical limit is part of the common candidate;
its approximants are measurable by the genuine subcritical input. -/
theorem E4_NearCritical_from_inputs (hE : CriticalFK.S31.E1_Existence)
    (hS : CriticalFK.S01.U2_1_Subcritical) : CriticalFK.S31.E4_NearCritical := by
  intro z r hr K hK hKD f hf
  refine ⟨?_, ((diskCandidate_diskChaos hE hr).2.2 K hK hKD f hf).2.2.2⟩
  intro γ hγ
  have ht : S01.TestIn (S01.diskWindow z r) f :=
    ⟨hK.of_isClosed_subset (isClosed_tsupport f) hf.1, hf.1.trans hKD⟩
  exact (((hS z r hr).2 γ hγ).2.2.1 f ht).2.1.div_const _

end CriticalFK.P59
