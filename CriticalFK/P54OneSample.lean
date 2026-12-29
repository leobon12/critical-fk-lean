import CriticalFK.P54MulPatches
import CriticalFK.P46Transfer
import CriticalFK.P51Probability

/-! Absolute continuity after normalizing one area sample to one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P54
open S01 MoT.S03F1 MoT.S03S2

theorem exists_measurable_mulField :
    ∃ R : CylinderField × ℂ → CylinderField, Measurable R ∧
      ∀ h x, x ≠ 0 → R (h, x) = comp deletedPlane (fun z => x * z) h := by
  obtain ⟨T, hT, he⟩ := exists_measurable_mul_on
    (S := ({0} : Set ℂ)ᶜ) (U := deletedPlane) (V := deletedPlane)
    (fun x hx => ⟨hx, (conf_mul_deleted hx).maps⟩)
  exact ⟨fun p => T (p.2, p.1), hT.comp measurable_swap, fun h x hx => he x hx h⟩

def mulField : CylinderField × ℂ → CylinderField :=
  exists_measurable_mulField.choose

theorem measurable_mulField : Measurable mulField :=
  exists_measurable_mulField.choose_spec.1

theorem mulField_eq (h : CylinderField) {x : ℂ} (hx : x ≠ 0) :
    mulField (h, x) = comp deletedPlane (fun z => x * z) h :=
  exists_measurable_mulField.choose_spec.2 h x hx

def translatedOneSampleLaw (q : ℝ → ℝ) :
    Measure ((ShapeSample × ℝ) × (Fin 1 → ℂ)) :=
  (translatedLaw shapeLaw q).bind (sampleKernel 1 translatedCriticalArea)

def normalizedTranslatedField (p : (ShapeSample × ℝ) × (Fin 1 → ℂ)) : CylinderField :=
  mulField (translatedCriticalField p.1, p.2 0)

theorem measurable_normalizedTranslatedField : Measurable normalizedTranslatedField :=
  measurable_mulField.comp ((P51.measurable_translatedCriticalField.comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd))

theorem single_observation_transfer (h28 : S01.L2_8)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q)
    {S : Set ℂ} {D O : Window}
    (hs : SeparatedPatches (fun _ : Fin 1 => S) (fun _ => D) (fun _ : Fin 1 => O))
    (ρ : Test O) (hρ : (∫ z, ρ z) = 1)
    (E : Set (Fld O × ℂ)) (hE : MeasurableSet E)
    (hfixed : ∀ x, ∀ᵐ h ∂wholePlaneLaw, (pin ρ (restrictField O h), x) ∈ E) :
    ∀ᵐ p ∂translatedOneSampleLaw q, p.2 0 ∈ S →
      (pin ρ (restrictField O (translatedCriticalField p.1)), p.2 0) ∈ E := by
  let F : Set ((Fin 1 → Fld O) × (Fin 1 → ℂ)) :=
    {p | (p.1 0, p.2 0) ∈ E}
  have hF : MeasurableSet F := hE.preimage
    (((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  have ht := P46.separated_sample_transfer h28 q hq 1 1 le_rfl
    (fun _ => S) (fun _ => D) (fun _ => O) (fun _ => ρ) hs (fun _ => hρ)
    F hF (fun p => hfixed (p 0))
  have hS : MeasurableSet S := (hs.1 0).1.measurableSet
  have hrest : MeasurableSet {p : (Fin 1 → Fld O) × (Fin 1 → ℂ) | ∀ i, p.2 i ∈ S} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => hS.preimage ((measurable_pi_apply i).comp measurable_snd)
  have hm := P51.measurable_observationSampleMap (k := 1)
    (fun _ : Fin 1 => O) (fun _ => ρ) (fun i => subset_closure.trans (hs.2.2.1 i).2)
  have ht' := ae_of_ae_map hm.aemeasurable ((ae_restrict_iff' hrest).mp ht)
  filter_upwards [ht'] with p hp hpS
  exact hp (fun i => by simpa only [Subsingleton.elim i (0 : Fin 1)] using hpS)

theorem normalized_patch_null (h28 : S01.L2_8)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q)
    {S : Set ℂ} {D O V : Window}
    (hs : SeparatedPatches (fun _ : Fin 1 => S) (fun _ => D) (fun _ : Fin 1 => O))
    (hc : ∀ x ∈ S, x ≠ 0 ∧ MapsTo (fun z => x * z) (points V) (points O))
    (hV : V ≤ deletedPlane) (ρ : Test O) (hρ : (∫ z, ρ z) = 1)
    (σ : Test V) (hσ : (∫ z, σ z) = 1)
    {A : Set (Fld V)} (hA : MeasurableSet A) (hn : pinnedReference V σ A = 0) :
    ∀ᵐ p ∂translatedOneSampleLaw q, p.2 0 ∈ S →
      pin σ (restrictField V (normalizedTranslatedField p)) ∉ A := by
  obtain ⟨R, hR, he⟩ := exists_measurable_mul_on hc
  let E : Set (Fld O × ℂ) := {p | p.2 ∈ S → pin σ (R (p.2, p.1)) ∉ A}
  have hE : MeasurableSet E := by
    convert
      ((hs.1 0).1.measurableSet.preimage measurable_snd).compl.union
      ((hA.preimage ((P40.measurable_pin σ).comp (hR.comp measurable_swap))).compl) using 1
    ext p
    simp [E, imp_iff_not_or, Prod.swap]
  have hfix (x : ℂ) : ∀ᵐ h ∂wholePlaneLaw, (pin ρ (restrictField O h), x) ∈ E := by
    by_cases hx : x ∈ S
    · have ht : ∀ᵐ h ∂wholePlaneLaw, pin σ (comp V (fun z => x * z) h) ∉ A := by
        have hl := reference_mul V σ hσ (hc x hx).1
        rw [← hl] at hn
        exact ae_of_ae_map ((P40.measurable_pin σ).comp
          (measurable_comp (conf_mul (hc x hx).1 (fun _ _ => mem_univ _)))).aemeasurable
            (measure_eq_zero_iff_ae_notMem.mp hn)
      filter_upwards [ht] with h hh
      change x ∈ S → pin σ (R (x, pin ρ (restrictField O h))) ∉ A
      intro _
      rw [he x hx, P53.pin_comp_pin (conf_mul (hc x hx).1 (hc x hx).2) ρ σ hσ,
        comp_rest (conf_mul (hc x hx).1 (hc x hx).2) le_top]
      exact hh
    · exact ae_of_all _ fun _ => fun hx' => (hx hx').elim
  have ht := single_observation_transfer h28 hq hs ρ hρ E hE hfix
  filter_upwards [ht] with p hp hx
  have hh := hp hx hx
  change pin σ (R (p.2 0, pin ρ (restrictField O (translatedCriticalField p.1)))) ∉ A at hh
  rw [he _ hx, P53.pin_comp_pin (conf_mul (hc _ hx).1 (hc _ hx).2) ρ σ hσ,
    comp_rest (conf_mul (hc _ hx).1 (hc _ hx).2)
      (subset_closure.trans (hs.2.2.1 0).2)] at hh
  simpa only [normalizedTranslatedField, mulField_eq _ (hc _ hx).1,
    P53.rest_comp (conf_mul_deleted (hc _ hx).1) hV] using hh

theorem normalized_translated_pinned_ac (h28 : S01.L2_8)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q)
    (hzero : ∀ᵐ p ∂translatedOneSampleLaw q, p.2 0 ≠ 0)
    {V : Window} (hV : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points sampledPlaneWindow)
    (σ : Test V) (hσ : (∫ z, σ z) = 1) (hne : (points V).Nonempty) :
    (translatedOneSampleLaw q).map
      (fun p => pin σ (restrictField V (normalizedTranslatedField p))) ≪
      pinnedReference V σ := by
  have hVD : V ≤ deletedPlane := by
    intro z hz
    apply (P50.mem_deleted z).mpr
    have hh := interior_subset (hVW (subset_closure hz))
    exact fun he => hh (by simp [he])
  have hm : Measurable (fun p => pin σ (restrictField V (normalizedTranslatedField p))) :=
    (P40.measurable_pin_restrict hVD σ).comp measurable_normalizedTranslatedField
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hn
  rw [Measure.map_apply hm hA]
  obtain ⟨B, D, O, hcover, hsep, hc⟩ := countable_mul_patches hV hVW
  have hlocal (n : ℕ) : ∀ᵐ p ∂translatedOneSampleLaw q,
      p.2 0 ∈ closure (points (B n)) →
      pin σ (restrictField V (normalizedTranslatedField p)) ∉ A := by
    by_cases hB : (points (B n)).Nonempty
    · obtain ⟨x, hx⟩ := hB
      obtain ⟨z, hz⟩ := hne
      have hO : (points (O n)).Nonempty := ⟨x * z, (hc n x (subset_closure hx)).2 hz⟩
      obtain ⟨ρ, hρ⟩ := P40.exists_pin (O n) hO
      exact normalized_patch_null h28 hq (hsep n) (hc n) hVD ρ hρ σ hσ hA hn
    · have he : closure (points (B n)) = ∅ := by
        rw [not_nonempty_iff_eq_empty.mp hB, closure_empty]
      exact ae_of_all _ fun p hp => (he ▸ hp).elim
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_all_iff.mpr hlocal, hzero] with p hp hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover ((P50.mem_deleted _).mpr hz))
  exact hp n (subset_closure hn)

end CriticalFK.P54
