import CriticalFK.F12Sphere
import CriticalFK.S01StatementsCylinder

/-! The S01 Brownian shape samples and the existing MoT maximum-zero sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.F12

def shapeProjection (p : TwoSided × PlaneField) : S01.ShapeSample :=
  (p.1.2.2, p.1.2.1, p.2)

theorem shapeProjection_preserving :
    MeasurePreserving shapeProjection (fieldSample ⊤ latC) S01.shapeLaw := by
  have hd : MeasurePreserving
      (fun p : TwoSided × PlaneField => (p.1.2, p.2))
      (fieldSample ⊤ latC) ((S01.vectorWiener.prod S01.vectorWiener).prod S01.lateralLaw) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  have hs : MeasurePreserving
      (fun p : (S01.VectorPath × S01.VectorPath) × PlaneField => (p.1.swap, p.2))
      ((S01.vectorWiener.prod S01.vectorWiener).prod S01.lateralLaw)
      ((S01.vectorWiener.prod S01.vectorWiener).prod S01.lateralLaw) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)
  exact (measurePreserving_prodAssoc _ _ _).comp (hs.comp hd)

theorem shape_good : ∀ᵐ ω ∂S01.shapeLaw,
    S06O2.GoodTwo ((0 : MoT.HalfPath), ω.2.1, ω.1) := by
  have h3 : ∀ᵐ b ∂S01.vectorWiener, ∀ i, S06O2.GoodHalf (b i) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval
      (μ := fun _ : Fin 3 => wiener) i).ae S06O2.ae_goodHalf
  have h₁ := (Measure.quasiMeasurePreserving_fst
    (μ := S01.vectorWiener) (ν := S01.vectorWiener.prod S01.lateralLaw)).ae h3
  have h₂ := (Measure.quasiMeasurePreserving_snd
    (μ := S01.vectorWiener) (ν := S01.vectorWiener.prod S01.lateralLaw)).ae
      (Measure.quasiMeasurePreserving_fst.ae h3)
  filter_upwards [h₁, h₂] with ω h₁ h₂
  exact ⟨⟨rfl, 0, le_rfl, fun _ => by simp⟩, h₂, h₁⟩

theorem shape_hat (a : ℝ) (ω : S01.ShapeSample) :
    hat 1 a ((0 : MoT.HalfPath), ω.2.1, ω.1) = fun t => -S01.radialDeficit a ω t := by
  funext t
  simp only [hat, S01.radialDeficit]
  split_ifs <;> rfl

theorem shape_good_path (a : ℝ) : ∀ᵐ ω ∂S01.shapeLaw,
    S06O2.GoodPath (fun t => -S01.radialDeficit a ω t) := by
  filter_upwards [shape_good] with ω hω
  rw [← shape_hat]
  exact SRO3.hat_good zero_le_one a hω

theorem planeShape_aemeasurable (γ a : ℝ) :
    AEMeasurable (S01.planeShape γ a) S01.shapeLaw := by
  apply SRO3.aemeasurable_radField (X := fun ω t => -S01.radialDeficit a ω t)
    γ _ measurable_snd.snd (shape_good_path a)
  have hm : Measurable (fun p : S01.ShapeSample × ℝ =>
      (((0 : MoT.HalfPath), p.1.2.1, p.1.1), p.2)) := by fun_prop
  simpa only [Function.comp_def, shape_hat] using (measurable_hat 1 a).comp hm

theorem planeShape_projection (γ : ℝ) (p : TwoSided × PlaneField) :
    S01.planeShape γ (S01.drift γ) (shapeProjection p) =
      radField γ (hat 1 (radialDrift γ) p.1) p.2 := by
  have he : (fun z : ℂ => -S01.radialDeficit (S01.drift γ) (shapeProjection p)
      (Real.log ‖z‖) - ST2.QGamma γ * Real.log ‖z‖) =
      (fun z => hat 1 (radialDrift γ) p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) := by
    funext z
    dsimp [shapeProjection, S01.radialDeficit, hat, ST2.QGamma, Q,
      S01.drift, radialDrift]
    split_ifs <;> rfl
  exact congrArg (fun f => p.2 + regular ⊤ f) he

theorem shapeLaw_map_planeShape (γ : ℝ) :
    S01.shapeLaw.map (S01.planeShape γ (S01.drift γ)) = maximumZeroLaw γ := by
  rw [← shapeProjection_preserving.map_eq,
    AEMeasurable.map_map_of_aemeasurable
      (by rw [shapeProjection_preserving.map_eq]; exact planeShape_aemeasurable γ _)
      shapeProjection_preserving.measurable.aemeasurable,
    maximum_zero_representation]
  congr 1
  funext p
  exact planeShape_projection γ p

theorem shape_restriction (γ a : ℝ) : ∀ᵐ ω ∂S01.shapeLaw,
    restrictField deletedPlane (S01.planeShape γ a ω) =
      S01.chargedCylinder (ST2.QGamma γ) (S01.cylinderShape a ω) := by
  filter_upwards [shape_good_path a] with ω hω
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
    continuous_norm.continuousOn.log (fun z hz => norm_ne_zero_iff.2 (by simpa only [S03A6B.points_del, mem_compl_iff, mem_singleton_iff] using hz))
  have hc : ContinuousOn (fun z : ℂ => S01.radialDeficit a ω (Real.log ‖z‖))
      (points deletedPlane) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hω.1.neg.comp_continuousOn hlog
  have hq : ContinuousOn (fun z : ℂ => ST2.QGamma γ * Real.log ‖z‖)
      (points deletedPlane) := hlog.const_mul _
  change restrictField deletedPlane (radField γ (fun t => -S01.radialDeficit a ω t) ω.2.2) = _
  rw [S04C3.rest_rad le_top hω]
  change (restrictField deletedPlane ω.2.2) + regular deletedPlane
    (fun z => -S01.radialDeficit a ω (Real.log ‖z‖) - ST2.QGamma γ * Real.log ‖z‖) =
    ((restrictField deletedPlane ω.2.2) - regular deletedPlane
      (fun z => S01.radialDeficit a ω (Real.log ‖z‖))) - regular deletedPlane
      (fun z => ST2.QGamma γ * Real.log ‖z‖)
  simp_rw [sub_eq_add_neg]
  have he := S03S2.reg_add (S03S2.loc_cont hc.neg) (S03S2.loc_cont hq.neg)
  simp only [Pi.neg_apply] at he
  rw [he]
  simp only [Pi.neg_def]
  rw [S03S2.reg_neg (S03S2.loc_cont hc), S03S2.reg_neg (S03S2.loc_cont hq)]
  abel

end CriticalFK.F12
