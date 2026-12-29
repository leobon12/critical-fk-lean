import CriticalFK.P02Restriction
import CriticalFK.P02MetricCore
import SupercriticalConformalCovariance.Domain.Axioms

/-! Compact path ranges justify exhaustion on all open windows. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem internalDistance_anti {U : Window} (d : Distance U) {A B : Set U}
    (hAB : A ⊆ B) (x y : U) : internalDistance d B x y ≤ internalDistance d A x y := by
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
  exact iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
    iInf_le_of_le (fun t => hAB (hA t)) le_rfl

theorem length_eq_iInf_internal {U : Window} (d : Distance U)
    (hl : ∀ x y, internalDistance d univ x y = d (x, y))
    (W : ℕ → Set ℂ)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) → ∃ n, K ⊆ W n)
    (x y : U) :
    d (x, y) = ⨅ (n : ℕ) (_ : x.1 ∈ W n) (_ : y.1 ∈ W n),
      internalDistance d {z : U | z.1 ∈ W n} x y := by
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun _ => le_iInf fun _ => ?_
    rw [← hl]
    exact internalDistance_anti d (subset_univ _) x y
  · rw [← hl]
    refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    have hc : Continuous (fun t => (p t : ℂ)) := continuous_subtype_val.comp p.continuous
    obtain ⟨n, hn⟩ := hex (range fun t => (p t : ℂ)) (isCompact_range hc)
      (by rintro z ⟨t, rfl⟩; exact (p t).2)
    have hp : ∀ t, (p t : ℂ) ∈ W n := fun t => hn ⟨t, rfl⟩
    have hx : x.1 ∈ W n := by simpa only [h0] using hp 0
    have hy : y.1 ∈ W n := by simpa only [h1] using hp 1
    refine iInf_le_of_le n <| iInf_le_of_le hx <| iInf_le_of_le hy ?_
    exact iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le hp le_rfl

theorem restrictField_eq_restrictOn {V U : Window} (hVU : V ≤ U) (h : Fld U) :
    restrictField V h = SupercriticalConformalCovariance.Domain.restrictOn hVU h := by
  ext φ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hVU,
    IGBlueprint.Lib.N2_3R.asTest_eq hVU]
  rfl

/-- A locally absolutely continuous domain realization has exactly the selected
metric. Only reference agreement and restriction are used; no covariance is assumed. -/
theorem localMetric_eq_domainMetric
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hac : LocallyAC U P h)
    (h₀ : Ω → LQGMetric.DistC) (f : Ω → C(U, ℝ))
    (hR : SupercriticalConformalCovariance.IsDomainRealization U P h h₀ f) :
    ∀ᵐ ω ∂P, ∀ x y : U, M U (h ω) (x, y) =
      SupercriticalConformalCovariance.domainMetric (ξ : ℝ) D U (h₀ ω) (f ω) (x, y) := by
  let W := SupercriticalConformalCovariance.Domain.exWO U
  let g : ℕ → Ω → LQGMetric.DistC := fun n ω =>
    LQGMetric.addFun (h₀ ω) (SupercriticalConformalCovariance.Domain.cutF U n (f ω))
  have hg : ∀ n, LQGMetric.IsGFFPlusCont (g n) P := fun n =>
    SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable hR.2.1
      (SupercriticalConformalCovariance.Domain.measurable_cutExt U.isOpen _ hR.2.2.1)
  have hfield : ∀ n, ∀ᵐ ω ∂P,
      LQGMetric.restrictTo (W n) (g n ω) = restrictField (W n) (h ω) := by
    intro n
    filter_upwards [SupercriticalConformalCovariance.Domain.ae_restrictTo_cutF hR n]
      with ω hω
    rw [restrictField_eq_restrictOn (SupercriticalConformalCovariance.Domain.exWO_le U n)]
    exact DFunLike.ext _ _ hω
  have hres := fun n => hM.restriction P U (W n)
    (SupercriticalConformalCovariance.Domain.exWO_le U n) h hac
  have href := fun n => hM.reference P (g n) (hg n) (W n)
  filter_upwards [hM.local_length P U h hac, ae_all_iff.mpr hres,
    ae_all_iff.mpr href, ae_all_iff.mpr hfield,
    SupercriticalConformalCovariance.Domain.ae_domainMetric_eq_iInf_internal
      hD.2 U P h h₀ f hR] with ω hl hr he hf hd
  intro x y
  rw [length_eq_iInf_internal _ hl.length
    (SupercriticalConformalCovariance.Domain.exW U)
    (fun K hK hKU => SupercriticalConformalCovariance.Domain.exists_subset_exW
      U.isOpen hK hKU) x y, hd (x, y)]
  refine iInf_congr fun n => iInf_congr fun hx => iInf_congr fun hy => ?_
  have h1 := hr n ⟨x, hx⟩ ⟨y, hy⟩
  have h2 := he n ⟨x, hx⟩ ⟨y, hy⟩
  rw [hf n] at h2
  exact h1.trans h2

end CriticalFK.P02
