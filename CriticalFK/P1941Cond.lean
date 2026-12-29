import CriticalFK.P1941Gen
import IGBlueprint.Lib.N79_1RulLawKer
import IGBlueprint.Lib.N11_4ShlMsr

/-! P1941, general: `cond_law`: a known part k and independent noises n; an event of k and of the values L of all noises, times functions of finitely many
noises: these noises may be drawn again, given their values of L. `event_factor`: events of a function of W, almost surely, are events of W. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1941.Gen

theorem cond_law {Ω R ι N V : Type} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace N] [MeasurableSpace V] [Countable ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure N} [IsProbabilityMeasure ν] {L : N → V} {g : V → I → N} (hg : Redraws ν L g) {K : Ω → R} {M : Ω → ι → N}
    (aK : AEMeasurable K μ) (aM : AEMeasurable M μ) (h : μ.map (fun ω => (K ω, M ω)) = (μ.map K).prod (Measure.infinitePi fun _ : ι => ν))
    {G : R × (ι → V) → ℝ≥0∞} (mG : Measurable G) (S : Finset ι) {φ : ι → R × N → ℝ≥0∞} (mφ : ∀ a, Measurable (φ a)) :
    ∫⁻ ω, G (K ω, fun a => L (M ω a)) * ∏ a ∈ S, φ a (K ω, M ω a) ∂μ =
      ∫⁻ ω, G (K ω, fun a => L (M ω a)) * ∏ a ∈ S, (∫⁻ u, φ a (K ω, g (L (M ω a)) u) ∂(volume : Measure I)) ∂μ := by
  have : IsProbabilityMeasure (μ.map K) := (Measure.isProbabilityMeasure_map_iff aK).2 inferInstance
  have aZ : AEMeasurable (fun ω => (K ω, M ω)) μ := aK.prodMk aM
  have mL := hg.read
  have mW : Measurable fun z : R × (ι → N) => G (z.1, fun a => L (z.2 a)) :=
    mG.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun a => mL.comp ((measurable_pi_apply a).comp measurable_snd)))
  have m1 : Measurable fun z : R × (ι → N) => G (z.1, fun a => L (z.2 a)) * ∏ a ∈ S, φ a (z.1, z.2 a) :=
    mW.mul (Finset.measurable_fun_prod S fun a _ => (mφ a).comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)))
  have mI : ∀ a, Measurable fun y : R × V => ∫⁻ u, φ a (y.1, g y.2 u) ∂(volume : Measure I) := fun a => by
    have m : Measurable fun y : (R × V) × I => φ a (y.1.1, g y.1.2 y.2) :=
      (mφ a).comp (measurable_fst.fst.prodMk (hg.meas.comp (measurable_fst.snd.prodMk measurable_snd)))
    exact m.lintegral_prod_right'
  have m2 : Measurable fun z : R × (ι → N) => G (z.1, fun a => L (z.2 a)) * ∏ a ∈ S, (∫⁻ u, φ a (z.1, g (L (z.2 a)) u) ∂(volume : Measure I)) :=
    mW.mul (Finset.measurable_fun_prod S fun a _ => (mI a).comp (measurable_fst.prodMk (mL.comp ((measurable_pi_apply a).comp measurable_snd))))
  have e1 := lintegral_map' m1.aemeasurable aZ
  have e2 := lintegral_map' m2.aemeasurable aZ
  rw [h, lintegral_prod _ m1.aemeasurable] at e1
  rw [h, lintegral_prod _ m2.aemeasurable] at e2
  refine e1.symm.trans (Eq.trans ?_ e2)
  refine lintegral_congr fun k => ?_
  exact family_cond hg (G := fun l => G (k, l)) (mG.comp measurable_prodMk_left) S (φ := fun a n => φ a (k, n)) fun a => (mφ a).comp measurable_prodMk_left

theorem event_factor {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → X} (aW : AEMeasurable W μ) {P : Ω → Y} (aP : AEMeasurable P μ) {J : X → Y}
    (h : ∀ᵐ ω ∂μ, P ω = J (W ω)) {A : Set Y} (mA : MeasurableSet A) : ∃ A' : Set X, MeasurableSet A' ∧ ∀ᵐ ω ∂μ, P ω ∈ A ↔ W ω ∈ A' := by
  have n1 : NullMeasurableSet {ω | W ω ∈ J ⁻¹' A} μ := (aP.nullMeasurableSet_preimage mA).congr (h.mono fun ω hω => by
    show (P ω ∈ A) = (J (W ω) ∈ A); rw [hω])
  obtain ⟨A', mA', e⟩ := IGBlueprint.Lib.N79_1Rul.Law.null_factor aW n1
  refine ⟨A', mA', ?_⟩
  filter_upwards [h, ae_of_ae_map aW e] with ω h1 h2
  rw [h1]
  exact iff_of_eq h2

end CriticalFK.P1941.Gen
#print axioms CriticalFK.P1941.Gen.cond_law
#print axioms CriticalFK.P1941.Gen.event_factor
