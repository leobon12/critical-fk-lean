import CriticalFK.P44CouplingPaths
import CriticalFK.P53Selector

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- The logarithmic coordinate is continuous away from the puncture. -/
theorem log_norm_continuousOn : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) := by
  apply continuous_norm.continuousOn.log
  intro z hz
  exact norm_ne_zero_iff.mpr (by simpa [points, deletedPlane, win,
    isOpen_compl_singleton.interior_eq] using hz)

theorem radial_nonneg (a : ℝ) (ω : ShapeSample) (t : ℝ) : 0 ≤ radialDeficit a ω t := by
  unfold radialDeficit
  split_ifs <;> exact MoT.condPos_nonneg _ _ _ _

theorem measurable_radial_plane : Measurable (fun x : (ℝ × ShapeSample) × ℂ =>
    radialDeficit x.1.1 x.1.2 (Real.log ‖x.2‖)) := by
  have hg : Measurable (fun x : (ℝ × ShapeSample) × ℂ => (x.1.1, x.1.2, Real.log ‖x.2‖)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.norm.log)
  exact measurable_radialDeficit.comp hg

theorem measurable_radial_fixed (a : ℝ) : Measurable
    (fun x : ShapeSample × ℂ => radialDeficit a x.1 (Real.log ‖x.2‖)) := by
  have hp : Measurable (fun x : ShapeSample × ℂ =>
      MoT.condPos 1 a x.1.1 (Real.log ‖x.2‖).toNNReal) :=
    measurable_condPos_general _ _ _ measurable_const measurable_fst.fst
      measurable_snd.norm.log.real_toNNReal
  have hn : Measurable (fun x : ShapeSample × ℂ =>
      MoT.condPos 1 a x.1.2.1 (-Real.log ‖x.2‖).toNNReal) :=
    measurable_condPos_general _ _ _ measurable_const measurable_fst.snd.fst
      measurable_snd.norm.log.neg.real_toNNReal
  exact hp.ite (measurableSet_le measurable_const measurable_snd.norm.log) hn

/-- Even samples with unmatched starting values define locally integrable fields. -/
theorem radial_locallyIntegrable (a : ℝ) (ω : ShapeSample) :
    LocallyIntegrableOn (fun z : ℂ => radialDeficit a ω (Real.log ‖z‖)) (points deletedPlane) := by
  let f : ℂ → ℝ := fun z => MoT.condPos 1 a ω.1 (Real.log ‖z‖).toNNReal
  let g : ℂ → ℝ := fun z => MoT.condPos 1 a ω.2.1 (-Real.log ‖z‖).toNNReal
  have hf : ContinuousOn f (points deletedPlane) :=
    (MoT.continuous_condPos 1 a ω.1).comp_continuousOn
      (continuous_real_toNNReal.comp_continuousOn log_norm_continuousOn)
  have hg : ContinuousOn g (points deletedPlane) :=
    (MoT.continuous_condPos 1 a ω.2.1).comp_continuousOn
      (continuous_real_toNNReal.comp_continuousOn log_norm_continuousOn.neg)
  apply ((hf.add hg).locallyIntegrableOn deletedPlane.isOpen.measurableSet).mono
    (((measurable_radial_fixed a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  apply ae_of_all
  intro z
  have hf0 : 0 ≤ f z := MoT.condPos_nonneg _ _ _ _
  have hg0 : 0 ≤ g z := MoT.condPos_nonneg _ _ _ _
  change ‖radialDeficit a ω (Real.log ‖z‖)‖ ≤ ‖f z + g z‖
  rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg _ _ _),
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg hf0 hg0)]
  unfold radialDeficit
  split_ifs <;> dsimp [f, g] at * <;> linarith

theorem measurable_field_sub {A : Type} [MeasurableSpace A] {U : Window}
    {f g : A → Fld U} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a - g a) := by
  apply Lib.N2_3R.measurable_fld_iff.2
  intro φ
  exact (Lib.N2_3R.measurable_fld_iff.1 hf φ).sub (Lib.N2_3R.measurable_fld_iff.1 hg φ)

/-- Joint, everywhere measurability is stronger than the almost-sure path property. -/
theorem measurable_cylinderShape : Measurable (fun x : ℝ × ShapeSample => cylinderShape x.1 x.2) := by
  apply measurable_field_sub
  · exact (Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)).comp measurable_snd.snd.snd
  · exact MoT.S03S2.meas_reg measurable_radial_plane (fun x => radial_locallyIntegrable x.1 x.2)

theorem measurable_chargedCylinder (q : ℝ) : Measurable (chargedCylinder q) :=
  measurable_field_sub measurable_id measurable_const

theorem measurable_cylinderShape_fixed (a : ℝ) : Measurable (cylinderShape a) := by
  apply measurable_field_sub
  · exact (Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)).comp measurable_snd.snd
  · exact MoT.S03S2.meas_reg (measurable_radial_fixed a) (radial_locallyIntegrable a)

theorem measurable_charged_shape (γ a : ℝ) :
    Measurable (fun ω => chargedCylinder (ST2.QGamma γ) (cylinderShape a ω)) :=
  (measurable_chargedCylinder _).comp (measurable_cylinderShape_fixed a)

theorem measurable_shapeMeasure (γ a : ℝ) : Measurable (shapeMeasure γ a) := by
  unfold shapeMeasure cylinderChaos
  exact (P53.measurable_normalizedChaos γ deletedPlane).comp (measurable_charged_shape γ a)

/-- Linearity of regular distributions under negation on locally integrable inputs. -/
theorem regular_neg {U : Window} {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U)) :
    regular U (fun z => -f z) = -regular U f := by
  apply MoT.S03S2.fext
  intro φ
  change regular U (fun z => -f z) φ = -(regular U f φ)
  rw [MoT.S03S2.reg_apply (g := fun z => -f z) hf.neg, MoT.S03S2.reg_apply hf]
  simp only [neg_mul, integral_neg]

/-- The charged cylinder field is the library radial field. -/
theorem charged_shape_eq_rad (γ a : ℝ) (ω : ShapeSample) :
    chargedCylinder (ST2.QGamma γ) (cylinderShape a ω) =
      MoT.radField γ (fun t => -radialDeficit a ω t) (lateralField ω) := by
  have hr := radial_locallyIntegrable a ω
  have hq (c : ℝ) : LocallyIntegrableOn (fun z : ℂ => c * Real.log ‖z‖) (points deletedPlane) :=
    (continuousOn_const.mul log_norm_continuousOn).locallyIntegrableOn deletedPlane.isOpen.measurableSet
  change lateralField ω - regular deletedPlane _ - regular deletedPlane _ =
    lateralField ω + regular deletedPlane (fun z => -radialDeficit a ω (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖)
  simp only [sub_eq_add_neg]
  rw [MoT.S03S2.reg_add (f := fun z => -radialDeficit a ω (Real.log ‖z‖))
    (g := fun z => -(MoT.Q γ * Real.log ‖z‖)) hr.neg (hq (MoT.Q γ)).neg, regular_neg hr, regular_neg (hq (MoT.Q γ))]
  change lateralField ω + -regular deletedPlane _ + -regular deletedPlane _ = _
  simp only [ST2.QGamma, MoT.Q]
  abel

theorem charged_lateral_eq_lat (γ : ℝ) (ω : ShapeSample) :
    chargedCylinder (ST2.QGamma γ) (lateralField ω) = MoT.Anc.latField γ (lateralField ω) := by
  have hq (c : ℝ) : LocallyIntegrableOn (fun z : ℂ => c * Real.log ‖z‖) (points deletedPlane) :=
    (continuousOn_const.mul log_norm_continuousOn).locallyIntegrableOn deletedPlane.isOpen.measurableSet
  change lateralField ω - regular deletedPlane _ =
    lateralField ω + regular deletedPlane (fun z => 0 - MoT.Q γ * Real.log ‖z‖)
  simp only [zero_sub]
  rw [regular_neg (hq (MoT.Q γ))]
  rfl

/-- Weyl scaling on the common full-measure set. -/
theorem shapeMeasure_weyl {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (a : ℝ) :
    ∀ᵐ ω ∂shapeLaw, shapeMeasure γ a ω =
      (cylinderChaos γ (lateralField ω)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-γ * radialDeficit a ω (Real.log ‖z‖)))) := by
  have hy : ∀ᵐ ω ∂shapeLaw, MoT.S03A2.AreaWeyl γ (lateralField ω) :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (MoT.S04C3.ae_plane hγ))
  filter_upwards [radial_starts_ae, hy] with ω hω hY
  have he := MoT.S04C3.area_rad (X := fun t => -radialDeficit a ω t) hY MoT.S03A6B.del_ne0 (radial_continuous hω a).1.neg
  unfold shapeMeasure cylinderChaos normalizedChaos
  rw [charged_shape_eq_rad, charged_lateral_eq_lat, withDensity_smul_measure, he]
  congr 2
  funext z
  congr 2
  ring

end CriticalFK.P44
