import CriticalFK.P02WeightedLength
import CriticalFK.P02ReferenceGeometry
import CriticalFK.P02MetricCore
import CriticalFK.P02Restriction
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.WeylLength.WeylLength
import SupercriticalConformalCovariance.Domain.Axioms

/-! Weyl scaling of the reference metric, expressed by P02's lower sums. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

theorem curveLength_internal_code (D : PositiveQMetric.ExtMetric ℂ)
    (d : Distance U) (he : ∀ p, d p = D.internal U p)
    (p : C(unitInterval, U)) (hc : Continuous D.pt) :
    curveLength d p = D.len (fun t => (extendCurve p t : ℂ)) 0 1 := by
  rw [curveLength_code_eq d (D.internalMetric (U : Set ℂ)).pt
    (fun x y => he (x, y))]
  exact D.len_internalMetric (U : Set ℂ) (extendCurve p) 0 1
    (hc.comp (continuous_subtype_val.comp (continuous_extendCurve p))).continuousOn

theorem weightedLength_internal_code (D : PositiveQMetric.ExtMetric ℂ)
    (d : Distance U) (he : ∀ p, d p = D.internal U p)
    (ξ : ℝ) (f : ℂ → ℝ) (p : C(unitInterval, U)) (hc : Continuous D.pt) :
    weightedLength ξ f d p = D.weightedLen (fun z => Real.exp (ξ * f z))
      (fun t => (extendCurve p t : ℂ)) 0 1 := by
  rw [weightedLength_eq_library]
  apply HigherDimLQGMetric.partitionSup_congr
  intro a b _ _ _
  apply congrArg₂ (· * ·) rfl
  have hi : HigherDimLQGMetric.curveLengthWith (fun x y : U => d (x, y))
      (extendCurve p) a b = (D.internalMetric (U : Set ℂ)).len (extendCurve p) a b := by
    rw [PositiveQMetric.ExtMetric.len, ← HigherDimLQGMetric.curveLengthWith_edist]
    simp only [HigherDimLQGMetric.curveLengthWith, he]
    rfl
  rw [hi]
  exact D.len_internalMetric (U : Set ℂ) (extendCurve p) a b
    (hc.comp (continuous_subtype_val.comp (continuous_extendCurve p))).continuousOn

theorem reference_curve_weyl
    (D E : SupercriticalLQGUniqueness.LSCMetric) (ξ : ℝ) (f : C(ℂ, ℝ))
    (hD : IsHomeomorph D.pt) (hE : Continuous E.pt)
    (hw : SupercriticalLQGUniqueness.weylScale ξ f D = E.1)
    (d e : Distance U) (hd : ∀ p, d p = D.internal U p)
    (he : ∀ p, e p = E.internal U p) (p : C(unitInterval, U)) :
    curveLength e p = weightedLength ξ f d p := by
  let A := (PositiveQMetric.LSCMetric.ofPlanar D).toExtMetric
  let B := (PositiveQMetric.LSCMetric.ofPlanar E).toExtMetric
  have ha : ∀ q, d q = A.internal U q := fun q =>
    (hd q).trans (PositiveQMetric.LSCMetric.ofPlanar_internal D U q).symm
  have hb : ∀ q, e q = B.internal U q := fun q =>
    (he q).trans (PositiveQMetric.LSCMetric.ofPlanar_internal E U q).symm
  rw [curveLength_internal_code B e hb p hE,
    weightedLength_internal_code A d ha ξ f p hD.continuous]
  have hv : Continuous (fun x : D.Space => (show ℂ from x)) := by
    have hi : ⇑(hD.homeomorph D.pt).symm = (fun x : D.Space => (show ℂ from x)) := by
      funext x
      exact hD.injective ((hD.homeomorph D.pt).apply_symm_apply x)
    rw [← hi]
    exact (hD.homeomorph D.pt).symm.continuous
  have h := SupercriticalLQGUniqueness.Uniqueness.Toolkit.WeylLength.weylCurveLength_eq_weightedLength
    D ξ f hv (P := fun t => (extendCurve p t : ℂ))
    ⟨zero_le_one, (hD.continuous.comp
      (continuous_subtype_val.comp (continuous_extendCurve p))).continuousOn⟩
  rw [hw] at h
  rw [PositiveQMetric.ExtMetric.len, ← HigherDimLQGMetric.curveLengthWith_edist]
  exact h

theorem restrictTo_add_regular (g : LQGMetric.DistC) (f : C(ℂ, ℝ)) (U : Window) :
    LQGMetric.restrictTo U (LQGMetric.addFun g f) =
      LQGMetric.restrictTo U g + regular U f := by
  ext φ
  change g _ + LQGMetric.ofCont f _ = g _ + regular U f φ
  congr 1
  rw [LQGMetric.ofCont_apply, Lib.N25_2.regular_apply
    (f.continuous.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  funext z
  have he := congrFun
    (SupercriticalConformalCovariance.Domain.coe_monoCLM (V := ⊤) le_top φ) z
  exact (congrArg (· * f z) he).trans (mul_comm _ _)

theorem reference_weyl (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsGFFPlusCont g P)
    (U : Window) (f : C(ℂ, ℝ)) :
    ∀ᵐ ω ∂P, ∀ x y : U,
      M U (LQGMetric.restrictTo U (g ω) + regular U f) (x, y) =
        weylDistance ξ f (M U (LQGMetric.restrictTo U (g ω))) x y := by
  let k := fun ω => LQGMetric.addFun (g ω) f
  have hk : LQGMetric.IsGFFPlusCont k P :=
    SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable hg
      (measurable_const (a := f))
  filter_upwards [hM.reference P g hg U, hM.reference P k hk U,
    P01.critical_topology hD.1 hD.2 P g hg,
    P01.critical_topology hD.1 hD.2 P k hk,
    reference_internal_local_length ξ D hD P k hk,
    hD.2.2.2.2.1 P g hg] with ω hbase hshift htop htop' hgeom hw
  simp only [k, restrictTo_add_regular] at hshift
  have hgeometry : IsLocalLengthMetric
      (M U (LQGMetric.restrictTo U (g ω) + regular U f)) := by
    obtain ⟨e, he, hge⟩ := hgeom U
    have heq : M U (LQGMetric.restrictTo U (g ω) + regular U f) = e :=
      ContinuousMap.ext (fun p => (hshift p.1 p.2).trans (he p).symm)
    rw [heq]
    exact hge
  intro x y
  rw [← hgeometry.length]
  simp only [internalDistance, mem_univ, implies_true, iInf_pos, weylDistance]
  refine iInf_congr fun p => iInf_congr fun _ => iInf_congr fun _ => ?_
  exact reference_curve_weyl _ _ ξ f htop.2 htop'.2.continuous (hw f)
    _ _ (fun p => hbase p.1 p.2) (fun p => hshift p.1 p.2) p

end CriticalFK.P02
