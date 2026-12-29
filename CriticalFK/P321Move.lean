import CriticalFK.S14StatementsArea
import CriticalFK.P315
import CriticalFK.P47
import CriticalFK.P50Main

/-! P321, part 2: moving the lateral coordinate of a shape sample, and the total area as a function of
the amplitude. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P321
open S01

/-- Add `u g` to the lateral coordinate. -/
def move (g : ℂ → ℝ) (u : ℝ) (ω : ShapeSample) : ShapeSample :=
  (ω.1, ω.2.1, ω.2.2 + regular ⊤ (fun z => u * g z))

/-- The normalizing constant of the critical cylinder field. -/
def oldC (ω : ShapeSample) : ℝ := -Real.log (criticalTotal ω).toReal / 2

theorem measurable_oldC : Measurable oldC :=
  ((P47.measurable_criticalTotal P47.measurable_lateralCritical).ennreal_toReal.log.neg).div_const 2

theorem loc_mul {W : Window} {g : ℂ → ℝ} (hg : Continuous g) (u : ℝ) :
    LocallyIntegrableOn (fun z => u * g z) (points W) :=
  MoT.S03S2.loc_cont (continuous_const.mul hg).continuousOn

theorem measurable_move {g : ℂ → ℝ} (hg : Continuous g) :
    Measurable (fun p : ShapeSample × ℝ => move g p.2 p.1) := by
  refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ?_)
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  have e : ∀ p : ShapeSample × ℝ, (p.1.2.2 + regular ⊤ (fun z => p.2 * g z)) φ =
      p.1.2.2 φ + p.2 * ∫ z, g z * φ z := by
    intro p
    rw [MoT.S03S2.add_app, MoT.S03S2.reg_apply (loc_mul hg p.2), ← integral_const_mul]
    simp only [mul_assoc]
  simp only [e]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst.snd.snd).add
    (measurable_snd.mul_const _)

theorem move_neg {g : ℂ → ℝ} (hg : Continuous g) (u : ℝ) (ω : ShapeSample) :
    move g (-u) (move g u ω) = ω := by
  have e : regular ⊤ (fun z => u * g z) + regular ⊤ (fun z => -u * g z) = 0 := by
    rw [← MoT.S03S2.reg_add (loc_mul hg u) (loc_mul hg (-u))]
    have : (fun z => u * g z + -u * g z) = fun _ => (0 : ℝ) := by funext z; ring
    rw [this, Lib.N25_2.regular_zero]
  unfold move
  simp only [add_assoc, e, add_zero]

theorem lateralField_move {g : ℂ → ℝ} (hg : Continuous g) (u : ℝ) (ω : ShapeSample) :
    lateralField (move g u ω) = lateralField ω + regular deletedPlane (fun z => u * g z) := by
  unfold lateralField move
  rw [MoT.S03S2.rest_add le_top, MoT.S03S2.rest_reg le_top (loc_mul hg u)]

theorem cylinderShape_move {g : ℂ → ℝ} (hg : Continuous g) (a u : ℝ) (ω : ShapeSample) :
    cylinderShape a (move g u ω) =
      cylinderShape a ω + regular deletedPlane (fun z => u * g z) := by
  have hr : (fun z : ℂ => radialDeficit a (move g u ω) (Real.log ‖z‖)) =
      fun z => radialDeficit a ω (Real.log ‖z‖) := rfl
  unfold cylinderShape
  rw [lateralField_move hg, hr]
  abel

theorem lateralCritical_move {g : ℂ → ℝ} (hg : Continuous g) {ω : ShapeSample}
    (H : P47.CriticalGood (chargedCylinder 2 (lateralField ω))) (u : ℝ) :
    lateralCritical (move g u ω) =
      (lateralCritical ω).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * (u * g z)))) := by
  have e : chargedCylinder 2 (lateralField (move g u ω)) =
      chargedCylinder 2 (lateralField ω) + regular deletedPlane (fun z => u * g z) := by
    rw [lateralField_move hg]
    unfold chargedCylinder
    abel
  unfold lateralCritical
  rw [e]
  exact P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 (continuous_const.mul hg).continuousOn)

theorem criticalMeasure_move {g : ℂ → ℝ} (hg : Continuous g) {ω : ShapeSample}
    (H : P47.CriticalGood (chargedCylinder 2 (lateralField ω))) (u : ℝ) :
    criticalCylinderMeasure (move g u ω) =
      (criticalCylinderMeasure ω).withDensity
        (fun z => ENNReal.ofReal (Real.exp (2 * (u * g z)))) := by
  have h1 : Measurable (fun z => ENNReal.ofReal (Real.exp (2 * (u * g z)))) := by
    have := hg.measurable
    fun_prop
  have h2 : Measurable (fun z : ℂ =>
      ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖)))) :=
    (((P47.measurable_radial_plane 0).comp
      (measurable_const.prodMk measurable_id)).const_mul (-2)).exp.ennreal_ofReal
  have hr : (fun z : ℂ => ENNReal.ofReal
      (Real.exp (-2 * radialDeficit 0 (move g u ω) (Real.log ‖z‖)))) =
      fun z => ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))) := rfl
  unfold criticalCylinderMeasure
  rw [lateralCritical_move hg H, hr, ← withDensity_mul _ h1 h2, ← withDensity_mul _ h2 h1, mul_comm]

/-- The samples for which the area is known for all amplitudes at once. -/
def Good (ω : ShapeSample) : Prop :=
  P47.CriticalGood (chargedCylinder 2 (lateralField ω)) ∧
    GoodChaos deletedPlane (criticalCylinderMeasure ω) ∧ positiveFinite (criticalTotal ω)

theorem ae_good (hE : S01.E2_1) : ∀ᵐ ω ∂shapeLaw, Good ω := by
  filter_upwards [P47.lateral_criticalGood hE, P47.criticalCylinder_good hE P44.U2_2_Coupling_of,
    P47.critical_positiveFinite hE (P44.U2_3_Tail_of (P08.L2_4_of hE))] with ω h1 h2 h3
  exact ⟨h1, h2.2, h3⟩

/-- The old constant along the amplitude is the scalar map of L7.27b. -/
theorem oldC_move {g : ℂ → ℝ} (hg : Continuous g)
    {ω : ShapeSample} (H : Good ω) (u : ℝ) :
    oldC (move g u ω) = S14.oldConstant (criticalCylinderMeasure ω) g u := by
  have e : (criticalTotal (move g u ω)).toReal =
      S14.perturbationArea (criticalCylinderMeasure ω) g u := by
    unfold criticalTotal S14.perturbationArea
    rw [criticalMeasure_move hg H.1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        ((by fun_prop : Continuous fun z => Real.exp (2 * u * g z)).aestronglyMeasurable)]
    simp only [mul_assoc]
  unfold oldC S14.oldConstant S14.areaConstant
  rw [e]
  split_ifs with h
  · rfl
  · have h0 : 0 ≤ S14.perturbationArea (criticalCylinderMeasure ω) g u :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    rw [le_antisymm (not_lt.1 h) h0]
    simp

/-- For a good sample the old constant has a density when the amplitude is Gaussian. -/
theorem oldC_ac {g : ℂ → ℝ} (hg : Continuous g) (hb : ∃ M : ℝ, ∀ z, |g z| ≤ M)
    (hn : ∃ z, g z ≠ 0) {ω : ShapeSample} (H : Good ω) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ u ∂gaussianReal 0 1, oldC (move g u ω) ∉ N := by
  have : IsFiniteMeasure (criticalCylinderMeasure ω) := ⟨H.2.2.2⟩
  have hs : ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < criticalCylinderMeasure ω U := by
    intro U hU hne
    obtain ⟨z, hz, hz0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty U hU hne
    exact (H.2.1.2.2 (U ∩ points deletedPlane) (hU.inter deletedPlane.isOpen) inter_subset_right
      ⟨z, hz, (P50.mem_deleted z).2 hz0⟩).trans_le (measure_mono inter_subset_left)
  obtain ⟨hm, hac, -⟩ := P315.L7_27b_of ℂ (criticalCylinderMeasure ω) g hg hb hn hs
    0 0 1 1 one_pos one_pos
  have h0 := ae_of_ae_map hm.aemeasurable
    (hac.ae_le (measure_eq_zero_iff_ae_notMem.1 hN))
  filter_upwards [h0] with u hu
  rwa [oldC_move hg H]

end CriticalFK.P321
