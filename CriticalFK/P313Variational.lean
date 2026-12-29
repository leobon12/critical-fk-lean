import CriticalFK.S13StatementsSpatial
import CriticalFK.P30EL

/-! P313: family monotonicity and confinement of extremal length, pp. 127–128. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P313
open S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A confined curve has no arclength outside the region, without any
rectifiability assumption. -/
theorem arcMeasure_compl_eq_zero {V : Set X} (hV : MeasurableSet V)
    {γ : Curve X} (hγ : range γ ⊆ V) : arcMeasure γ Vᶜ = 0 := by
  rw [arcMeasure, withDensity_apply _ hV.compl]
  rw [setLIntegral_congr_fun (g := fun _ => 0) hV.compl]
  · simp
  · intro x hx
    have he : γ ⁻¹' {x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hx (hγ ⟨t, ht⟩)
    simp [S15.multiplicity, he]

/-- Cutting off outside the region preserves the density on every confined
curve, including curves lying on area-null boundaries. -/
theorem lineIntegral_indicator {V : Set X} (hV : MeasurableSet V)
    (ρ : X → ℝ≥0∞) {γ : Curve X} (hγ : range γ ⊆ V) :
    lineIntegral (V.indicator ρ) γ = lineIntegral ρ γ :=
  P30.lineIntegral_congr_on (arcMeasure_compl_eq_zero hV hγ)
    (fun _ hx => indicator_of_mem hx ρ)

omit [MetricSpace X] [BorelSpace X] in
theorem energy_indicator (area : Measure X) {V : Set X} (hV : MeasurableSet V)
    (ρ : X → ℝ≥0∞) : energy area (V.indicator ρ) = energy (area.restrict V) ρ := by
  classical
  unfold energy
  rw [← lintegral_indicator hV]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ V <;> simp [hx]

/-- Restricting area can only increase extremal length when the restricted
measure admits a density. P30's bound also covers zero restricted energy. -/
theorem extremalLength_le_restrict (area : Measure X) (F : Set (Curve X))
    (V : Set X) (hd : ∃ ρ, AdmissibleDensity (area.restrict V) ρ) :
    extremalLength area F ≤ extremalLength (area.restrict V) F := by
  refine iSup₂_le fun ρ hρ => ?_
  exact P30.le_extremalLength hd hρ.1 hρ.2.1.ne' hρ.2.2.ne
    (lintegral_mono' Measure.restrict_le_self le_rfl)
    (fun γ hγ => iInf₂_le γ hγ)

/-- The variational supremum for confined curves can be taken over supported
densities. Finite positive area supplies the nonempty density class. -/
theorem extremalLength_supported (area : Measure X) (F : Set (Curve X))
    {V : Set X} (hV : MeasurableSet V) (hVpos : 0 < area V) (hVfin : area V < ∞)
    (hF : ∀ γ ∈ F, range γ ⊆ V) :
    extremalLength area F =
      ⨆ (ρ : X → ℝ≥0∞) (_ : AdmissibleDensity area ρ) (_ : ∀ x ∉ V, ρ x = 0),
        (⨅ γ ∈ F, lineIntegral ρ γ) ^ 2 / energy area ρ := by
  have hd : ∃ ρ, AdmissibleDensity (area.restrict V) ρ := by
    refine ⟨fun _ => 1, measurable_const, ?_, ?_⟩
    · simpa [energy] using hVpos
    · simpa [energy] using hVfin
  apply le_antisymm
  · apply (extremalLength_le_restrict area F V hd).trans
    refine iSup₂_le fun ρ hρ => ?_
    have hρV : AdmissibleDensity area (V.indicator ρ) := by
      rw [AdmissibleDensity, energy_indicator area hV]
      exact ⟨hρ.1.indicator hV, hρ.2⟩
    refine le_iSup_of_le (V.indicator ρ) (le_iSup_of_le hρV
      (le_iSup_of_le (fun x hx => indicator_of_notMem hx ρ) ?_))
    have hL : (⨅ γ ∈ F, lineIntegral (V.indicator ρ) γ) =
        ⨅ γ ∈ F, lineIntegral ρ γ := by
      apply iInf_congr
      intro γ
      apply iInf_congr
      intro hγ
      exact lineIntegral_indicator hV ρ (hF γ hγ)
    rw [hL, energy_indicator area hV]
  · refine iSup₂_le fun ρ hρ => iSup_le fun _ => ?_
    unfold extremalLength
    exact le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl)

/-- Both inclusion inequalities and the confinement identity, with no
additional statement hypotheses. -/
theorem U7_4_envelope_variational_of : S13.U7_4_envelope_variational := by
  constructor
  · intro W F G cost hFG
    exact biInf_mono hFG
  · intro X _ _ _ area F G
    exact ⟨P30.extremalLength_anti area,
      fun V hV hVpos hVfin hF => extremalLength_supported area F hV hVpos hVfin hF⟩

#print axioms P30.le_extremalLength
#print axioms P30.lineIntegral_congr_on
#print axioms P30.extremalLength_anti
#print axioms U7_4_envelope_variational_of

end CriticalFK.P313
