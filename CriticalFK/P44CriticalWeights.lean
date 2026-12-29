import CriticalFK.P44Coupling
import CriticalFK.P53Weights
import CriticalFK.P47Shift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01 MoT.S03A2

/-- Changing the cylinder charge is an explicit logarithmic density. -/
theorem cylinder_charge_density {γ : ℝ} {ω : ShapeSample}
    (H : AreaWeyl γ (lateralField ω)) :
    cylinderChaos γ (lateralField ω) =
      (normalizedChaos γ (chargedCylinder 2 (lateralField ω))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (γ * (2 - MoT.Q γ) * Real.log ‖z‖))) := by
  have hc (q : ℝ) : ContinuousOn (fun z : ℂ => -(q * Real.log ‖z‖)) (points deletedPlane) :=
    (continuousOn_const.mul log_norm_continuousOn).neg
  have hq (q : ℝ) : MoT.qArea γ (chargedCylinder q (lateralField ω)) =
      (MoT.qArea γ (lateralField ω)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (γ * -(q * Real.log ‖z‖)))) := by
    have he : chargedCylinder q (lateralField ω) = lateralField ω +
        regular deletedPlane (fun z => -(q * Real.log ‖z‖)) := by
      have hi : LocallyIntegrableOn (fun z : ℂ => q * Real.log ‖z‖) (points deletedPlane) :=
        MoT.S03S2.loc_cont (continuousOn_const.mul log_norm_continuousOn)
      rw [regular_neg hi]
      rfl
    rw [he]
    exact H.weyl _ (hc q)
  unfold cylinderChaos normalizedChaos
  rw [hq, hq, withDensity_smul_measure, ← withDensity_mul]
  · congr 2
    funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    simp only [ST2.QGamma, MoT.Q, QuantumZipper.Qc]
    ring
  · exact ((measurable_norm.log.const_mul _).neg.const_mul _).exp.ennreal_ofReal
  · exact (measurable_norm.log.const_mul _).exp.ennreal_ofReal

/-- Wherever the critical selector succeeds, the zero-drift cylinder measures
converge locally along its defining sequence. -/
theorem shape_vague_of_critical {ω : ShapeSample}
    (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0)
    (hY : ∀ n, AreaWeyl (nearParameter (chaosSubsequence n)) (lateralField ω))
    (hM : lateralCritical ω ≠ 0) :
    Vg (points deletedPlane) (fun n => shapeMeasure (nearParameter (chaosSubsequence n)) 0 ω)
      (criticalCylinderMeasure ω) := by
  let γ : ℕ → ℝ := fun n => nearParameter (chaosSubsequence n)
  let m : ℕ → Measure ℂ := fun n => normalizedChaos (γ n) (chargedCylinder 2 (lateralField ω))
  have hm (n : ℕ) : LocalMeasure deletedPlane (m n) :=
    P53.normalizedChaos_localMeasure (P53.nearParameter_mem _).2 _
  have H : Vg (points deletedPlane) m (lateralCritical ω) :=
    (P53.chaosSequenceLimit_iff _ _ _).1 (P53.criticalChaos_limit_of_ne_zero hM)
  have hc : Tendsto (fun n => γ n * (2 - MoT.Q (γ n))) atTop (𝓝 0) := by
    have h := P53.criticalCharge_tendsto.neg
    convert h using 1
    · funext n
      dsimp [γ]
      norm_num [MoT.Q, QuantumZipper.Qc]
      ring
    · norm_num
  have hv := P53.vague_weight_tendsto_zero hm H hc log_norm_continuousOn
  have he (n : ℕ) : (m n).withDensity
      (fun z => ENNReal.ofReal (Real.exp (γ n * (2 - MoT.Q (γ n)) * Real.log ‖z‖))) =
        cylinderChaos (γ n) (lateralField ω) := (cylinder_charge_density (hY n)).symm
  simp only [he] at hv
  have hlocal (n : ℕ) : LocalMeasure deletedPlane (cylinderChaos (γ n) (lateralField ω)) :=
    P53.normalizedChaos_localMeasure (P53.nearParameter_mem _).2 _
  have hγ : Tendsto γ atTop (𝓝 2) :=
    P53.nearParameter_tendsto.comp P53.chaosSubsequence_strictMono.tendsto_atTop
  have hr : ContinuousOn (fun z => radialDeficit 0 ω (Real.log ‖z‖)) (points deletedPlane) :=
    (radial_continuous hω 0).1.comp_continuousOn log_norm_continuousOn
  have hv' := P47.vague_exp_mul hlocal hv hγ.neg hr
  have hw (n : ℕ) : shapeMeasure (γ n) 0 ω =
      (cylinderChaos (γ n) (lateralField ω)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-γ n * radialDeficit 0 ω (Real.log ‖z‖)))) := by
    have h := MoT.S04C3.area_rad (X := fun t => -radialDeficit 0 ω t)
      (hY n) MoT.S03A6B.del_ne0 (radial_continuous hω 0).1.neg
    unfold shapeMeasure cylinderChaos normalizedChaos
    rw [charged_shape_eq_rad, charged_lateral_eq_lat, withDensity_smul_measure, h]
    congr 2
    funext z
    congr 2
    ring
  simpa only [← hw, γ, criticalCylinderMeasure] using hv'

end CriticalFK.P44
