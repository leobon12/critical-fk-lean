import CriticalFK.P51CylinderCovariance
import CriticalFK.P51NormalizedRestriction
import CriticalFK.P53LocalClass
import MoT.S12NB

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

/-- The local properties used by the separated sampling argument. -/
structure AreaReader where
  read : (U : Window) → Fld U → Measure ℂ
  measurable : ∀ U, Measurable (read U)
  localMeasure : ∀ U h, LocalMeasure U (read U h)
  restrict_ac : ∀ {U V : Window}, V ≤ U → ∀ h,
    (read U h).restrict (points V) ≪ read V (restrictField V h)
  pin_ac : ∀ U (ρ : Test U) h, read U h ≪ read U (pin ρ h)
  charge_ac : ∀ q h, read deletedPlane (chargedCylinder q h) ≪ read deletedPlane h
  null : ∀ U (P : Measure (Fld U)), IsProbabilityMeasure P → LocalAC U P →
    ∀ K, IsCompact K → K ⊆ points U → ∀ N, MeasurableSet N → N ⊆ K →
      volume N = 0 → ∀ᵐ h ∂P, read U h N = 0

theorem normalizedChaos_restrict_ac {U V : Window} (hVU : V ≤ U) (γ : ℝ)
    (h : Fld U) : (normalizedChaos γ h).restrict (points V) ≪
      normalizedChaos γ (restrictField V h) := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ h) μ
  · rw [normalizedChaos_restrict hVU (MoT.qArea_eq H.choose_spec)]
  · have he : MoT.qArea γ h = 0 := by simp [MoT.qArea, H]
    simp [normalizedChaos, he]

def criticalReader (hN : S01.U2_5_NullSets) : AreaReader where
  read := fun _ => criticalChaos
  measurable := P53.measurable_criticalChaos
  localMeasure := fun _ => P53.criticalChaos_localMeasure
  restrict_ac := criticalChaos_restrict_ac
  pin_ac := fun _ ρ h => (criticalChaos_pin_equivalent ρ h).2
  charge_ac := by
    intro q h
    have hm : Measurable (fun z : ℂ => -(q * Real.log ‖z‖)) :=
      (measurable_const.mul measurable_norm.log).neg
    have hc : ContinuousOn (fun z : ℂ => -(q * Real.log ‖z‖))
        (points deletedPlane) := (continuousOn_const.mul P52.continuousOn_lognorm).neg
    rw [P47.chargedCylinder_eq_add, P52.criticalChaos_weyl h hm hc]
    exact withDensity_absolutelyContinuous _ _
  null := fun U P hp H K hK hKU => (hN.2 U P hp H K hK hKU).2

def subcriticalReader {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : AreaReader where
  read := fun _ => normalizedChaos γ
  measurable := P53.measurable_normalizedChaos γ
  localMeasure := fun _ => P53.normalizedChaos_localMeasure hγ.2
  restrict_ac := fun hVU => normalizedChaos_restrict_ac hVU γ
  pin_ac := by
    intro U ρ h
    rw [pin, P52.normalizedChaos_shift]
    exact Measure.absolutelyContinuous_smul
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  charge_ac := by
    intro q h
    have hc : ContinuousOn (fun z : ℂ => -(q * Real.log ‖z‖))
        (points deletedPlane) := (continuousOn_const.mul P52.continuousOn_lognorm).neg
    rw [P47.chargedCylinder_eq_add, P52.normalizedChaos_weyl γ h hc]
    exact withDensity_absolutelyContinuous _ _
  null := by
    intro U P hp H K hK hKU N hNm hNK h0
    letI := hp
    filter_upwards [MoT.S12N.area_null hγ (P53.localAC_locGFF H) h0] with h hh
    simp only [normalizedChaos, Measure.smul_apply, hh, smul_zero]

theorem AreaReader.local_domination (A : AreaReader) (q : ℝ) {D : Window}
    (hD : D ≤ deletedPlane) {K : Set ℂ} (hK : MeasurableSet K)
    (hKD : K ⊆ points D) (h : CylinderField) :
    (A.read deletedPlane (chargedCylinder q h)).restrict K ≪
      (A.read D (pin (unitTest D) (restrictField D h))).restrict K := by
  have hr := (A.restrict_ac hD h).restrict K
  rw [Measure.restrict_restrict hK, inter_eq_left.mpr hKD] at hr
  exact ((A.charge_ac q h).restrict K).trans
    (hr.trans ((A.pin_ac D (unitTest D) (restrictField D h)).restrict K))

end CriticalFK.P51
