import CriticalFK.P54EndChart
import IGBlueprint.Lib.N25_5BankRandomPull

/-! Fixed and jointly measurable multiplication of pinned free fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03F1 MoT.S03S2

theorem wholePlane_free : IsFree ⊤ kerC wholePlaneLaw id :=
  (free_pinned .plane circ_pin.1).2

theorem pinnedReference_eq_gauss (V : Window) (ρ : Test V)
    (hρ : (∫ z, ρ z) = 1) :
    pinnedReference V ρ = MoT.gaussField V (pinT kerC ρ) :=
  (free_pin_smooth_aux (ker_kerC V) ρ hρ (wholePlane_free.restrict le_top)).map_eq

theorem reference_mul (V : Window) (ρ : Test V) (hρ : (∫ z, ρ z) = 1)
    {x : ℂ} (hx : x ≠ 0) :
    wholePlaneLaw.map (fun h => pin ρ (comp V (fun z => x * z) h)) =
      pinnedReference V ρ := by
  have hc : MoT.Conf (fun z => x * z) V ⊤ := conf_mul hx (fun _ _ => mem_univ _)
  have hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w →
      kerC (x * z) (x * w) = kerC z w + (-Real.log ‖x‖ / 2) + (-Real.log ‖x‖ / 2) := by
    intro z _ w _ hzw
    rw [kerC, ← mul_sub, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw)), kerC]
    ring
  have hf := comp_free hc (ker_kerC V) continuousOn_const hk wholePlane_free
  rw [pinnedReference_eq_gauss V ρ hρ]
  exact (free_pin_smooth_aux (ker_kerC V) ρ hρ hf).map_eq

theorem pinnedReference_mul {U V : Window} {x : ℂ}
    (hc : MoT.Conf (fun z => x * z) V U) (hx : x ≠ 0)
    (ρ : Test U) (σ : Test V) (hσ : (∫ z, σ z) = 1) :
    (pinnedReference U ρ).map (fun h => pin σ (comp V (fun z => x * z) h)) =
      pinnedReference V σ := by
  change (wholePlaneLaw.map (fun h => pin ρ (restrictField U h))).map
    (pin σ ∘ comp V (fun z => x * z)) = _
  rw [Measure.map_map
    ((P40.measurable_pin σ).comp (measurable_comp hc))
    (P40.measurable_pin_restrict le_top ρ)]
  simp only [Function.comp_def, P53.pin_comp_pin hc ρ σ hσ, comp_rest hc le_top]
  exact reference_mul V σ hσ hx

/-- Extend a multiplication pullback from any set of valid parameters to one
Borel map. Its values outside the valid set are immaterial. -/
theorem exists_measurable_mul_on {U V : Window} {S : Set ℂ}
    (hc : ∀ x ∈ S, x ≠ 0 ∧ MapsTo (fun z => x * z) (points V) (points U)) :
    ∃ R : ℂ × Fld U → Fld V, Measurable R ∧
      ∀ x ∈ S, ∀ h, R (x, h) = comp V (fun z => x * z) h := by
  let E : Set (ℂ × ℂ) := {p | p.2 / p.1 ∈ points V}
  have hE : MeasurableSet E := V.isOpen.measurableSet.preimage
    (measurable_snd.div measurable_fst)
  apply Lib.N25_5BankRandomPull.exists_pullback_on hE
    (measurable_snd.div measurable_fst)
    (fun x hx => (conf_mul (hc x hx).1 (hc x hx).2).diff)
    (fun x hx => (conf_mul (hc x hx).1 (hc x hx).2).inj)
    (fun x hx => (hc x hx).2)
  · intro x hx z
    change z / x ∈ points V ↔ z ∈ (fun w => x * w) '' points V
    constructor
    · intro hz
      exact ⟨z / x, hz, mul_div_cancel₀ _ (hc x hx).1⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [mul_div_cancel_left₀ _ (hc x hx).1] using hw
  · intro x hx z _
    exact mul_div_cancel_left₀ z (hc x hx).1

/-- The Fubini step for a sample-dependent chart on a separated location patch. -/
theorem joint_mul_ac {U V : Window} {S : Set ℂ} (hS : MeasurableSet S)
    (hc : ∀ x ∈ S, x ≠ 0 ∧ MapsTo (fun z => x * z) (points V) (points U))
    (ρ : Test U) (σ : Test V) (hσ : (∫ z, σ z) = 1)
    (ν : Measure ℂ) [SFinite ν] {P : Measure (Fld U × ℂ)}
    (hP : P ≪ (pinnedReference U ρ).prod (ν.restrict S)) :
    ∃ R : Fld U × ℂ → Fld V, Measurable R ∧
      (∀ h x, x ∈ S → R (h, x) = pin σ (comp V (fun z => x * z) h)) ∧
      P.map R ≪ pinnedReference V σ := by
  obtain ⟨T, hT, he⟩ := exists_measurable_mul_on hc
  let R : Fld U × ℂ → Fld V := fun p => pin σ (T (p.2, p.1))
  have hR : Measurable R := (P40.measurable_pin σ).comp (hT.comp measurable_swap)
  refine ⟨R, hR, fun h x hx => congrArg (pin σ) (he x hx h), ?_⟩
  apply (hP.map hR).trans
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.map_apply hR hA]
  letI := P53.wholePlane_probability
  haveI : IsProbabilityMeasure (pinnedReference U ρ) :=
    (Measure.isProbabilityMeasure_map_iff
      (P40.measurable_pin_restrict le_top ρ).aemeasurable).mpr inferInstance
  have hsections : ∀ᵐ x ∂ν.restrict S, ∀ᵐ h ∂pinnedReference U ρ, R (h, x) ∉ A := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hlaw := pinnedReference_mul (conf_mul (hc x hx).1 (hc x hx).2)
      (hc x hx).1 ρ σ hσ
    have hm := (P40.measurable_pin σ).comp
      (measurable_comp (conf_mul (hc x hx).1 (hc x hx).2))
    have hn : ∀ᵐ y ∂pinnedReference V σ, y ∉ A := measure_eq_zero_iff_ae_notMem.mp hnull
    rw [← hlaw] at hn
    filter_upwards [ae_of_ae_map hm.aemeasurable hn] with h hh
    simpa only [R, he x hx h, Function.comp_apply] using hh
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact (Measure.ae_prod_iff_ae_ae ((hA.preimage hR).compl)).mpr
    ((Measure.ae_ae_comm ((hA.preimage hR).compl)).mpr hsections)

end CriticalFK.P54
