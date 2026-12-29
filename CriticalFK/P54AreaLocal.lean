import CriticalFK.P54AreaReader

/-! The local reader ignores finitely many marked singularities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem goodChaos_restrict {U V : Window} (hVU : V ≤ U) {μ : Measure ℂ}
    (hμ : GoodChaos U μ) : GoodChaos V (μ.restrict (points V)) := by
  refine ⟨⟨?_, fun K hK hKV => ?_⟩, ?_, ?_⟩
  · rw [Measure.restrict_apply (show MeasurableSet (points V)ᶜ from V.isOpen.measurableSet.compl)]
    simp
  · rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKV]
    exact hμ.1.2 K hK (hKV.trans hVU)
  · intro z
    exact le_antisymm ((Measure.restrict_le_self (μ := μ) (s := points V) {z}).trans_eq
      (hμ.2.1 z)) zero_le
  · intro O hO hOV hn
    rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.mpr hOV]
    exact hμ.2.2 O hO (hOV.trans hVU) hn

theorem goodChaos_ne_zero {U : Window} (hU : (points U).Nonempty) {μ : Measure ℂ}
    (hμ : GoodChaos U μ) : μ ≠ 0 := by
  have hp := hμ.2.2 (points U) U.isOpen subset_rfl hU
  intro he
  simpa [he] using hp

theorem diffuse_finite_null {μ : Measure ℂ} (hμ : ∀ z, μ {z} = 0)
    {E : Set ℂ} (hE : E.Finite) : μ E = 0 := by
  letI : NullSingletonClass μ := ⟨hμ⟩
  exact hE.measure_zero μ

theorem restrict_cofinite_eq {μ : Measure ℂ} (hμ : ∀ z, μ {z} = 0)
    {U : Window} (hU : (points U)ᶜ.Finite) : μ.restrict (points U) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (measure_eq_zero_iff_ae_notMem.mp (diffuse_finite_null hμ hU)).mono
    fun _ hz => not_not.mp hz

theorem criticalChaos_empty {U : Window} (hU : ¬ (points U).Nonempty) (h : Fld U) :
    criticalChaos h = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  have he := P53.criticalChaos_localMeasure h |>.1
  simpa only [Set.not_nonempty_iff_eq_empty.mp hU, compl_empty] using he

theorem cofinite_localArea_eq {h : PlaneField} {U : Window}
    (hU : (points U)ᶜ.Finite)
    (hg : GoodChaos U (criticalChaos (restrictField U h)))
    (hn : criticalChaos (restrictField U h) ≠ 0)
    (n : ℕ) (ha : areaActive h n) :
    localArea h n = (criticalChaos (restrictField U h)).restrict (points (areaWindow n)) := by
  by_cases hD : (points (areaWindow n)).Nonempty
  · have hm : localArea h n ≠ 0 := goodChaos_ne_zero hD ha
    have h1 := criticalChaos_restrict_nonzero (inf_le_left : areaWindow n ⊓ U ≤ areaWindow n) hm
    have h2 := criticalChaos_restrict_nonzero (inf_le_right : areaWindow n ⊓ U ≤ U) hn
    rw [rest_rest inf_le_left le_top] at h1
    rw [rest_rest inf_le_right le_top] at h2
    have he := h1.symm.trans h2
    have hμ : (localArea h n).restrict (points (areaWindow n) ∩ points U) = localArea h n := by
      rw [inter_comm, ← Measure.restrict_restrict (show MeasurableSet (points U) from U.isOpen.measurableSet),
        Measure.restrict_eq_self_of_ae_mem
          ((measure_eq_zero_iff_ae_notMem.mp ha.1.1).mono fun _ hz => not_not.mp hz),
        restrict_cofinite_eq ha.2.1 hU]
    change (localArea h n).restrict (points (areaWindow n) ∩ points U) =
      (criticalChaos (restrictField U h)).restrict (points (areaWindow n) ∩ points U) at he
    rw [hμ, ← Measure.restrict_restrict (show MeasurableSet (points (areaWindow n)) from
      (areaWindow n).isOpen.measurableSet), restrict_cofinite_eq hg.2.1 hU] at he
    exact he
  · rw [localArea, criticalChaos_empty hD]
    simp only [Set.not_nonempty_iff_eq_empty.mp hD, Measure.restrict_empty]

theorem gluedArea_cofinite {h : PlaneField} {U : Window}
    (hU : (points U)ᶜ.Finite)
    (hg : GoodChaos U (criticalChaos (restrictField U h)))
    (hn : criticalChaos (restrictField U h) ≠ 0) :
    gluedArea h = criticalChaos (restrictField U h) := by
  apply gluedArea_eq (cofinite_localArea_eq hU hg hn)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hg.1.1] with z hz
  obtain ⟨n, hzn, hnU⟩ := areaWindow_basis U.isOpen (not_not.mp hz)
  have he := criticalChaos_restrict_nonzero hnU hn
  rw [rest_rest hnU le_top] at he
  have ha : areaActive h n := by
    change GoodChaos (areaWindow n) (criticalChaos (restrictField (areaWindow n) h))
    rw [he]
    exact goodChaos_restrict hnU hg
  exact mem_iUnion.mpr ⟨n, by simpa [activeRegion, ha] using hzn⟩

end CriticalFK.P54
