import CriticalFK.P53Circle
import CriticalFK.P53Localization
import CriticalFK.P53ProbabilityAlgebra

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01

def critPair {U : Window} (φ : C(ℂ, ℝ)) (h : Fld U) : ℝ := ∫ z, φ z ∂criticalChaos h
def nearPair {U : Window} (φ : C(ℂ, ℝ)) (γ : ℝ) (h : Fld U) : ℝ :=
  ∫ z, φ z ∂normalizedChaos γ h
def shPair {U : Window} (φ : C(ℂ, ℝ)) (ε : ℝ) (h : Fld U) : ℝ :=
  Real.sqrt (Real.log (1 / ε)) * additivePair h ε φ

theorem measurable_critPair {U : Window} (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    Measurable (critPair φ (U := U)) :=
  measurable_integral_of_localMeasure (measurable_criticalChaos U) criticalChaos_localMeasure φ hφ

theorem measurable_nearPair {U : Window} (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) (γ : ℝ) :
    Measurable (nearPair φ γ (U := U)) := by
  have hm := measurable_integral_of_localMeasure (MoT.S03A2M.area_borel γ U).1
    (qArea_localMeasure γ) φ hφ
  change Measurable (fun h : Fld U => ∫ z, φ z ∂normalizedChaos γ h)
  simp_rw [normalizedChaos, integral_smul_measure, smul_eq_mul]
  exact hm.const_mul _

theorem measurable_shPair (U : Window) (φ : C(ℂ, ℝ)) (ε : ℝ) :
    Measurable (shPair φ ε (U := U)) :=
  (measurable_additivePair U ε φ).const_mul _

theorem critPair_shift {U : Window} (φ : C(ℂ, ℝ)) (h : Fld U) (c : ℝ) :
    critPair φ (IGBlueprint.shift h c) = Real.exp (2 * c) * critPair φ h := by
  simp only [critPair, criticalChaos_shift, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

theorem nearPair_shift {U : Window} (φ : C(ℂ, ℝ)) (γ : ℝ) (h : Fld U) (c : ℝ) :
    nearPair φ γ (IGBlueprint.shift h c) = Real.exp (γ * c) * nearPair φ γ h := by
  simp only [nearPair, normalizedChaos_shift, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

structure TestedLimits {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {U : Window} (h : Ω → Fld U) (φ : C(ℂ, ℝ)) : Prop where
  near : TendstoInMeasure P (fun γ ω => nearPair φ γ (h ω)) (𝓝[<] (2 : ℝ))
    (fun ω => critPair φ (h ω))
  derivative : TendstoInMeasure P (fun ε ω => derivativePair (h ω) ε φ) (𝓝[>] (0 : ℝ))
    (fun ω => critPair φ (h ω))
  sh : TendstoInMeasure P (fun ε ω => shPair φ ε (h ω)) (𝓝[>] (0 : ℝ))
    (fun ω => Real.sqrt (2 / Real.pi) * critPair φ (h ω))
  zero : TendstoInMeasure P (fun ε ω => additivePair (h ω) ε φ) (𝓝[>] (0 : ℝ)) (fun _ => 0)

theorem TestedLimits.of_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {h : Ω → Fld U} (hm : Measurable h) {φ : C(ℂ, ℝ)} (hφ : TestIn U φ)
    (H : TestedLimits (P.map h) id φ) : TestedLimits P h φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (tendstoInMeasure_map_iff hm
      (fun γ => (measurable_nearPair φ hφ γ).aemeasurable)
      (measurable_critPair φ hφ).aemeasurable).1 H.near
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_derivativePair U ε φ).aemeasurable)
      (measurable_critPair φ hφ).aemeasurable).1 H.derivative
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_shPair U φ ε).aemeasurable)
      ((measurable_critPair φ hφ).const_mul _).aemeasurable).1 H.sh
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_additivePair U ε φ).aemeasurable)
      measurable_const.aemeasurable).1 H.zero

theorem TestedLimits.map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {h : Ω → Fld U} (hm : Measurable h) {φ : C(ℂ, ℝ)} (hφ : TestIn U φ)
    (H : TestedLimits P h φ) : TestedLimits (P.map h) id φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (tendstoInMeasure_map_iff hm
      (fun γ => (measurable_nearPair φ hφ γ).aemeasurable)
      (measurable_critPair φ hφ).aemeasurable).2 H.near
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_derivativePair U ε φ).aemeasurable)
      (measurable_critPair φ hφ).aemeasurable).2 H.derivative
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_shPair U φ ε).aemeasurable)
      ((measurable_critPair φ hφ).const_mul _).aemeasurable).2 H.sh
  · exact (tendstoInMeasure_map_iff hm
      (fun ε => (measurable_additivePair U ε φ).aemeasurable)
      measurable_const.aemeasurable).2 H.zero

theorem TestedLimits.ac {U : Window} {P Q : Measure (Fld U)} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {φ : C(ℂ, ℝ)} (hφ : TestIn U φ) (hpq : P ≪ Q)
    (H : TestedLimits Q id φ) : TestedLimits P id φ :=
  ⟨tendstoInMeasure_of_ac hpq (fun γ => (measurable_nearPair φ hφ γ).aemeasurable) H.near,
   tendstoInMeasure_of_ac hpq (fun ε => (measurable_derivativePair U ε φ).aemeasurable) H.derivative,
   tendstoInMeasure_of_ac hpq (fun ε => (measurable_shPair U φ ε).aemeasurable) H.sh,
   tendstoInMeasure_of_ac hpq (fun ε => (measurable_additivePair U ε φ).aemeasurable) H.zero⟩

theorem TestedLimits.shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Window} {h : Ω → Fld U} (hm : Measurable h) {φ : C(ℂ, ℝ)} (hφ : TestIn U φ)
    (H : TestedLimits P h φ) (hpatch : ∀ᵐ ω ∂P, CirclePatch (h ω) (points U))
    {c : Ω → ℝ} (hc : Measurable c) : TestedLimits P (fun ω => IGBlueprint.shift (h ω) (c ω)) φ := by
  have hs : Measurable fun ω => IGBlueprint.shift (h ω) (c ω) :=
    P02.measurable_shift.comp (hm.prodMk hc)
  have mN := fun γ => ((measurable_nearPair φ hφ γ).comp hm).aemeasurable (μ := P)
  have mD := fun ε => ((measurable_derivativePair U ε φ).comp hm).aemeasurable (μ := P)
  have mA := fun ε => ((measurable_additivePair U ε φ).comp hm).aemeasurable (μ := P)
  have mS := fun ε => ((measurable_shPair U φ ε).comp hm).aemeasurable (μ := P)
  have mc := hc.aemeasurable (μ := P)
  have me := ((hc.const_mul 2).exp).aemeasurable (μ := P)
  have he := tendstoInMeasure_constant (l := 𝓝[>] (0 : ℝ)) me
  have hc0 := tendstoInMeasure_constant (l := 𝓝[>] (0 : ℝ)) mc
  have hmexp : ∀ γ : ℝ, AEMeasurable (fun ω => Real.exp (γ * c ω)) P :=
    fun γ => ((hc.const_mul γ).exp).aemeasurable
  have Hexp : TendstoInMeasure P (fun γ ω => Real.exp (γ * c ω)) (𝓝[<] (2 : ℝ))
      (fun ω => Real.exp (2 * c ω)) :=
    tendstoInMeasure_of_ae hmexp (ae_of_all _ fun ω =>
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (c ω)).rexp)
  have hpair : ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      additivePair (IGBlueprint.shift (h ω) (c ω)) ε φ = Real.exp (2 * c ω) * additivePair (h ω) ε φ ∧
      derivativePair (IGBlueprint.shift (h ω) (c ω)) ε φ =
        Real.exp (2 * c ω) * (derivativePair (h ω) ε φ - c ω * additivePair (h ω) ε φ) :=
    hpatch.mono fun ω hω => P42.pair_shift hω _ φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [nearPair_shift, critPair_shift, Function.comp_apply] using
      tendstoInMeasure_binop hmexp mN Hexp H.near (b := fun p => p.1 * p.2)
        (continuous_fst.mul continuous_snd)
  · have hca := tendstoInMeasure_binop (fun _ => mc) mA hc0 H.zero
      (b := fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
    have hsub := tendstoInMeasure_binop mD (fun ε => mc.mul (mA ε)) H.derivative hca
      (b := fun p => p.1 - p.2) (continuous_fst.sub continuous_snd)
    have hmul := tendstoInMeasure_binop (fun _ => me)
      (fun ε => (mD ε).sub (mc.mul (mA ε))) he hsub
      (b := fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
    simp only [mul_zero, sub_zero] at hmul
    rw [show (fun ω => critPair φ (IGBlueprint.shift (h ω) (c ω))) =
      (fun ω => Real.exp (2 * c ω) * critPair φ (h ω)) from funext fun _ => critPair_shift _ _ _]
    exact tendstoInMeasure_ae_eventually_eq
      (fun ε => ((measurable_derivativePair U ε φ).comp hs).aemeasurable) hmul
      (hpair.mono fun ω hω => hω.mono fun ε he => he.2.symm)
  · have hmul := tendstoInMeasure_binop (fun _ => me) mS he H.sh
      (b := fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
    have heq : (fun ω => Real.exp (2 * c ω) * (Real.sqrt (2 / Real.pi) * critPair φ (h ω))) =
        (fun ω => Real.sqrt (2 / Real.pi) * critPair φ (IGBlueprint.shift (h ω) (c ω))) := by
      funext ω
      rw [critPair_shift]
      ring
    rw [heq] at hmul
    exact tendstoInMeasure_ae_eventually_eq
      (fun ε => ((measurable_shPair U φ ε).comp hs).aemeasurable) hmul
      (hpair.mono fun ω hω => hω.mono fun ε he => by
        dsimp only [Function.comp_apply, shPair]
        rw [he.1]
        ring)
  · have hmul := tendstoInMeasure_binop (fun _ => me) mA he H.zero
      (b := fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
    simp only [mul_zero] at hmul
    exact tendstoInMeasure_ae_eventually_eq
      (fun ε => ((measurable_additivePair U ε φ).comp hs).aemeasurable) hmul
      (hpair.mono fun ω hω => hω.mono fun ε he => he.1.symm)

end CriticalFK.P53
