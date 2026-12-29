import CriticalFK.P51CylinderCovariance
import CriticalFK.P63Dilations
import CriticalFK.P94Convergence
import CriticalFK.P44TailSeries

/-! P619: the lateral field does not change its law under dilations; charts and the critical area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S01 MoT.S03S2

/-- The sample with the lateral field read at `e^s z`. -/
def mv (s : ℝ) (ω : ShapeSample) : ShapeSample := (ω.1, ω.2.1, P63.lat s ω.2.2)

theorem mp_mv (s : ℝ) : MeasurePreserving (mv s) shapeLaw shapeLaw :=
  (MeasurePreserving.id vectorWiener).prod ((MeasurePreserving.id vectorWiener).prod (P63.mp_lat s))

/-- Lateral field with the charge. -/
abbrev Lat (ω : ShapeSample) : CylinderField := chargedCylinder 2 (lateralField ω)

theorem measurable_Lat : Measurable Lat := (P47.measurable_chargedCylinder 2).comp P47.measurable_lateralField

theorem conf_dil (s : ℝ) : Conf (fun z : ℂ => (Real.exp s : ℂ) * z) deletedPlane deletedPlane := by
  simpa using P50.conf_translate (-s)

theorem onto_dil (s : ℝ) : ConfOnto (fun z : ℂ => (Real.exp s : ℂ) * z) deletedPlane deletedPlane := by
  simpa using P51.confOnto_translate (-s)

theorem lateral_mv (s : ℝ) (ω : ShapeSample) : lateralField (mv s ω) = translateCylinder (-s) (lateralField ω) := by
  have h : (fun z : ℂ => (Real.exp (- -s) : ℂ) * z) = mulChart (Real.exp s : ℝ) := by funext z; simp [mulChart]
  unfold translateCylinder lateralField
  have hc : Conf (mulChart (Real.exp s : ℝ)) deletedPlane deletedPlane := conf_dil s
  rw [h, comp_rest hc le_top]
  exact Lib.N21_2.restrictField_pullAdd le_top (P63.conf_e s).diff (P63.conf_e s).inj (P63.conf_e s).maps continuousOn_const _

theorem Lat_mv (s : ℝ) (ω : ShapeSample) : Lat (mv s ω) = chg 2 deletedPlane (fun z : ℂ => (Real.exp s : ℂ) * z) (Lat ω) := by
  have hQ : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have h := P51.charged_translate 2 (-s) (lateralField ω)
  rw [hQ, neg_neg] at h
  rw [Lat, lateral_mv, ← h]

/-- A chart moved by `e^s` reads the moved sample. -/
theorem chg_mv {V : Window} {f : ℂ → ℂ} (hf : Conf f V deletedPlane) (s : ℝ) (ω : ShapeSample) :
    chg 2 V (fun u => (Real.exp s : ℂ) * f u) (Lat ω) = chg 2 V f (Lat (mv s ω)) := by
  rw [Lat_mv, chg_comp 2 (conf_dil s) hf]; rfl

theorem crit_mv (s : ℝ) : ∀ᵐ ω ∂shapeLaw, (lateralCritical (mv s ω)).map (fun z : ℂ => (Real.exp s : ℂ) * z) = lateralCritical ω := by
  have h := ae_of_ae_map measurable_Lat.aemeasurable
    (P51.critical_covariance_locGFF P94.E2_1_proved (P47.charged_lateral_locGFF 2) (onto_dil s))
  filter_upwards [h] with ω hω
  rw [← Lat_mv] at hω; exact hω

theorem lat_apply_mv (s : ℝ) : ∀ᵐ ω ∂shapeLaw, ∀ S : Set ℂ, MeasurableSet S →
    lateralCritical ω S = lateralCritical (mv s ω) ((fun z : ℂ => (Real.exp s : ℂ) * z) ⁻¹' S) := by
  filter_upwards [crit_mv s] with ω hω S hS
  conv_lhs => rw [← hω]
  exact Measure.map_apply (measurable_const.mul measurable_id) hS

theorem slab_pre (s u v : ℝ) : (fun z : ℂ => (Real.exp s : ℂ) * z) ⁻¹' cylinderSlab u v = cylinderSlab (u - s) (v - s) := by
  ext z
  simp only [cylinderSlab, mem_preimage, mem_ofPred_eq, mul_ne_zero_iff, mem_Icc]
  have h : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  constructor
  · rintro ⟨⟨-, hz⟩, h1⟩
    have h2 : Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖ = Real.log ‖z‖ + s := P63.log_dil s hz
    rw [h2] at h1; exact ⟨hz, by linarith [h1.1], by linarith [h1.2]⟩
  · rintro ⟨hz, h1⟩
    have h2 : Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖ = Real.log ‖z‖ + s := P63.log_dil s hz
    exact ⟨⟨h, hz⟩, by rw [h2]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

theorem measurable_latS {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun ω => lateralCritical ω S :=
  (Measure.measurable_coe hS).comp P47.measurable_lateralCritical

/-- The mass of a slab has the same law for all places. -/
theorem slab_law {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) (s u v : ℝ) :
    ∫⁻ ω, F (lateralCritical ω (cylinderSlab u v)) ∂shapeLaw = ∫⁻ ω, F (lateralCritical ω (cylinderSlab (u - s) (v - s))) ∂shapeLaw := by
  rw [← (mp_mv s).lintegral_comp (f := fun ω => F (lateralCritical ω (cylinderSlab (u - s) (v - s))))
    (hF.comp (measurable_latS (P44.measurableSet_slab _ _)))]
  refine lintegral_congr_ae ?_
  filter_upwards [lat_apply_mv s] with ω hω
  rw [hω _ (P44.measurableSet_slab u v), slab_pre]

end CriticalFK.P619
