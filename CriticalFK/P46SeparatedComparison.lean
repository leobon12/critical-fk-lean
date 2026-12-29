import CriticalFK.P46ChargedReference
import CriticalFK.P53SmoothClass

/-! Local metric comparisons under the joint field-and-sample law of L2.8. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 S01

theorem chargeOn_pin {W : Window} (ρ : Test W) (h : Fld W) :
    chargeOn W (pin ρ h) = shift (chargeOn W h) (-(h ρ)) := by
  exact P53.shift_add_field h _ _

theorem chg_shift {U W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f U W)
    (h : Fld W) (c : ℝ) :
    MoT.chg 2 U f (shift h c) = shift (MoT.chg 2 U f h) c :=
  Lib.N21_2.pullAdd_shift_window hf.diff hf.inj hf.maps (hf.corr_cont 2) h c

theorem chargedCylinder_restrict {W : Window} (hW : W ≤ deletedPlane)
    (h : CylinderField) :
    restrictField W (chargedCylinder 2 h) = chargeOn W (restrictField W h) := by
  have hl : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) :=
    (contDiffOn_const.mul contDiffOn_lognorm_deleted).continuousOn
  have hn : LocallyIntegrableOn (fun z : ℂ => -(2 * Real.log ‖z‖))
      (points deletedPlane) := hl.neg.locallyIntegrableOn deletedPlane.isOpen.measurableSet
  rw [chargedCylinder, sub_eq_add_neg,
    ← MoT.S03S2.reg_neg (hl.locallyIntegrableOn deletedPlane.isOpen.measurableSet),
    MoT.S03S2.rest_add hW,
    MoT.S03S2.rest_reg hW hn]
  rfl

/-- The fixed-parameter comparison is integrated before applying joint absolute
continuity. The same pin constant multiplies both sides and cancels exactly. -/
theorem separated_chart_domination
    (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    (q : ℝ → ℝ) (hq : SmoothTranslationDensity q)
    (k : ℕ) (hk : 1 ≤ k) (A : Fin k → Set ℂ) (B : Fin k → Window)
    (U V W : Window) (ρ : Test W)
    (hsep : SeparatedPatches A B (fun _ : Fin 1 => W))
    (hρ : (∫ z : ℂ, ρ z) = 1)
    (f g ψ : (Fin k → ℂ) → ℂ → ℂ)
    (hf : ∀ p, MoT.Conf (f p) U W) (hg : ∀ p, MoT.Conf (g p) V W)
    (hψ : ∀ p, MoT.Conf (ψ p) V U)
    (he : ∀ p, EqOn (f p ∘ ψ p) (g p) (points V))
    (hfm : ∀ z ∈ points U, Measurable fun p => f p z)
    (hgm : ∀ z ∈ points V, Measurable fun p => g p z)
    (hψm : ∀ z ∈ points V, Measurable fun p => ψ p z) :
    ∀ᵐ (xp : (ShapeSample × ℝ) × (Fin k → ℂ))
      ∂(translatedLaw shapeLaw q).bind (sampleKernel k translatedCriticalArea),
      (∀ i, xp.2 i ∈ A i) → ∀ x y : V,
        M U (MoT.chg 2 U (f xp.2)
          (restrictField W (chargedCylinder 2 (translatedCriticalField xp.1))))
            (⟨ψ xp.2 x, (hψ xp.2).maps x.2⟩,
             ⟨ψ xp.2 y, (hψ xp.2).maps y.2⟩) ≤
        M V (MoT.chg 2 V (g xp.2)
          (restrictField W (chargedCylinder 2 (translatedCriticalField xp.1)))) (x, y) := by
  have hW : W ≤ deletedPlane := subset_closure.trans (hsep.2.2.1 0).2
  let E : Set ((Fin 1 → Fld W) × (Fin k → ℂ)) := {hp | ∀ x y : V,
    M U (MoT.chg 2 U (f hp.2) (chargeOn W (hp.1 0)))
      (⟨ψ hp.2 x, (hψ hp.2).maps x.2⟩, ⟨ψ hp.2 y, (hψ hp.2).maps y.2⟩) ≤
    M V (MoT.chg 2 V (g hp.2) (chargeOn W (hp.1 0))) (x, y)}
  have hE : MeasurableSet E :=
    (measurableSet_chart_domination 2 f g ψ hf hg
      (fun p => (hψ p).diff.continuousOn) (fun p => (hψ p).maps)
      hfm hgm hψm (M U) (M V) (hM.measurable U) (hM.measurable V)).preimage
        (measurable_snd.prodMk ((measurable_chargeOn W).comp
          ((measurable_pi_apply 0).comp measurable_fst)))
  have hfixed (p : Fin k → ℂ) :
      ∀ᵐ h ∂wholePlaneLaw, (jointPin (fun _ : Fin 1 => W) (fun _ => ρ) h, p) ∈ E := by
    haveI : IsProbabilityMeasure wholePlaneLaw := P40.ReferenceObjects_of.1
    exact fixed_chart_domination ξ D M hM hcov wholePlaneLaw _
      (charged_pinned_reference_locallyAC W hW ρ)
      (f p) (g p) (ψ p) (hf p) (hg p) (hψ p) (he p)
  have H := separated_sample_transfer h28 q hq k 1 hk A B (fun _ => W)
    (fun _ => ρ) hsep (fun _ => hρ) E hE hfixed
  have hA : MeasurableSet {hp : (Fin 1 → Fld W) × (Fin k → ℂ) |
      ∀ i, hp.2 i ∈ A i} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => (hsep.1 i).1.measurableSet.preimage
      ((measurable_pi_apply i).comp measurable_snd)
  have H' := (ae_restrict_iff' hA).mp H
  have H'' := ae_of_ae_map
    (P51.measurable_observationSampleMap (fun _ : Fin 1 => W) (fun _ => ρ)
      (fun _ => hW)).aemeasurable H'
  filter_upwards [H''] with xp hxp ha x y
  have Hxy := hxp ha x y
  change M U (MoT.chg 2 U (f xp.2)
    (chargeOn W (pin ρ (restrictField W (translatedCriticalField xp.1))))) _ ≤
    M V (MoT.chg 2 V (g xp.2)
    (chargeOn W (pin ρ (restrictField W (translatedCriticalField xp.1))))) _ at Hxy
  rw [chargeOn_pin, chg_shift (hf xp.2), chg_shift (hg xp.2),
    hM.homogeneous, hM.homogeneous] at Hxy
  rw [chargedCylinder_restrict hW]
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp Hxy

/-- A chart family need only be valid on a measurable configuration neighborhood.
Outside it a fixed valid parameter supplies the measurable default. -/
theorem separated_chart_domination_on
    (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    (q : ℝ → ℝ) (hq : SmoothTranslationDensity q)
    (k : ℕ) (hk : 1 ≤ k) (A : Fin k → Set ℂ) (B : Fin k → Window)
    (U V W : Window) (ρ : Test W)
    (hsep : SeparatedPatches A B (fun _ : Fin 1 => W))
    (hρ : (∫ z : ℂ, ρ z) = 1)
    (S : Set (Fin k → ℂ)) (hS : MeasurableSet S) (hne : S.Nonempty)
    (hAS : ∀ p, (∀ i, p i ∈ A i) → p ∈ S)
    (f g ψ : (Fin k → ℂ) → ℂ → ℂ)
    (hf : ∀ p ∈ S, MoT.Conf (f p) U W) (hg : ∀ p ∈ S, MoT.Conf (g p) V W)
    (hψ : ∀ p ∈ S, MoT.Conf (ψ p) V U)
    (he : ∀ p ∈ S, EqOn (f p ∘ ψ p) (g p) (points V))
    (hfm : ∀ z ∈ points U, Measurable fun p => f p z)
    (hgm : ∀ z ∈ points V, Measurable fun p => g p z)
    (hψm : ∀ z ∈ points V, Measurable fun p => ψ p z) :
    ∀ᵐ (xp : (ShapeSample × ℝ) × (Fin k → ℂ))
      ∂(translatedLaw shapeLaw q).bind (sampleKernel k translatedCriticalArea),
      ∀ hp : (∀ i, xp.2 i ∈ A i), ∀ x y : V,
        M U (MoT.chg 2 U (f xp.2)
          (restrictField W (chargedCylinder 2 (translatedCriticalField xp.1))))
            (⟨ψ xp.2 x, (hψ xp.2 (hAS xp.2 hp)).maps x.2⟩,
             ⟨ψ xp.2 y, (hψ xp.2 (hAS xp.2 hp)).maps y.2⟩) ≤
        M V (MoT.chg 2 V (g xp.2)
          (restrictField W (chargedCylinder 2 (translatedCriticalField xp.1)))) (x, y) := by
  obtain ⟨p₀, hp₀⟩ := hne
  let r : (Fin k → ℂ) → (Fin k → ℂ) := fun p => if p ∈ S then p else p₀
  have hr (p) : r p ∈ S := by
    dsimp [r]
    split_ifs with hp
    · exact hp
    · exact hp₀
  have hrm : Measurable r := Measurable.ite hS measurable_id measurable_const
  have H := separated_chart_domination h28 ξ D M hM hcov q hq k hk A B U V W ρ
    hsep hρ (fun p => f (r p)) (fun p => g (r p)) (fun p => ψ (r p))
    (fun p => hf _ (hr p)) (fun p => hg _ (hr p)) (fun p => hψ _ (hr p))
    (fun p => he _ (hr p)) (fun z hz => (hfm z hz).comp hrm)
    (fun z hz => (hgm z hz).comp hrm) (fun z hz => (hψm z hz).comp hrm)
  filter_upwards [H] with xp hxp hp x y
  have hrp : r xp.2 = xp.2 := if_pos (hAS xp.2 hp)
  simpa only [hrp] using hxp hp x y

end CriticalFK.P46
