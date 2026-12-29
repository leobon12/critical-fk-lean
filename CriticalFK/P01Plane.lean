import CriticalFK.P01Perturb
import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.ShlMain
import GeodesicThickness.StatementCheckPlane

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open AlmostSureLFPP (ofPlane toPlane planeIso)
open StrongConfluence.Plane (toSpace rot)
open SupercriticalLQGUniqueness (IsLFPPExponent IsStrongLQGMetric)
open LQGMetric (DistC IsGFFPlusCont)
open scoped ENNReal
namespace CriticalFK.P01.Plane

 theorem qd_two : SubcriticalLimit.Mx.qd 2 = 2 := by
  norm_num [SubcriticalLimit.Mx.qd]

 theorem strong {ξ : Ioi (0 : ℝ)} {D : DistC → SupercriticalLQGUniqueness.LSCMetric}
    (hD : IsStrongLQGMetric ξ 2 D) :
    IsStrongMetric (ξ : ℝ) (SubcriticalLimit.Mx.qd 2) (ofPlane D) := by
  rw [qd_two, AlmostSureLFPP.Shl.ofPlane_eq_carry]
  exact GeodesicThickness.PlaneSt.isStrongMetric_of_planar hD

 theorem fixed_finite {ξ : Ioi (0 : ℝ)} (hQ : IsLFPPExponent ξ 2)
    {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ 2 D) :
    Internal.FixedFinite (ofPlane D) := by
  intro Ω _ P _ h hh U hU x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · exact Eventually.of_forall fun ω => by
      rw [NonposCharge.Proofs.Bind.intDist_self _ hx]
      exact ENNReal.zero_lt_top
  let V := AlmostSureLFPP.Nzr.pullOpen U
  have hx' : planeIso.symm x ∈ V := ⟨x, hx, rfl⟩
  have hy' : planeIso.symm y ∈ V := ⟨y, hy, rfl⟩
  have hc : IsConnected (V : Set ℂ) := hU.image _ planeIso.symm.continuous.continuousOn
  filter_upwards [AlmostSureLFPP.Nzr.ae_internal_lt_top_plane hQ hD hc ⟨_, hx'⟩ ⟨_, hy'⟩
    (fun he => hxy (planeIso.symm.injective he)) P (fun ω => toPlane (h ω))
    (AlmostSureLFPP.ST.isWholePlaneGFF_toPlane hh.1)] with ω hw
  change AllChargeCovariance.intDist (ofPlane D (h ω)).toExtMetric (U : Set (Space 2)) x y < ∞
  rw [AlmostSureLFPP.Nzr.intDist_ofPlane]
  exact (LSCMetric.ofPlanar_internal (D (toPlane (h ω))) (V : Set ℂ)
    (⟨_, hx'⟩, ⟨_, hy'⟩)).trans_lt hw

/-- Pull a planar distribution to the Euclidean two-dimensional library. -/
def liftField (h : DistC) : Distribution 2 := rot toSpace.symm h

 theorem plus_cont_lift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    HigherDimLQGMetric.IsLGFPlusCont (fun ω => liftField (h ω)) P := by
  exact (AllChargeCovariance.ST.isAdmissible_iff_LGF _ _).1
    (GeodesicThickness.PlaneSt.isAdmissible_rot StrongConfluence.Plane.measurePreserving_toSpace_symm
      ((AllChargeCovariance.ST.isAdmissible_iff_GFF _ _).2 hh))

 theorem toPlane_lift (h : DistC) : toPlane (liftField h) = h := by
  exact StrongConfluence.Plane.rot_rot_symm toSpace h

 theorem metric_lift (D : DistC → SupercriticalLQGUniqueness.LSCMetric)
    (h : DistC) (x y : ℂ) :
    ofPlane D (liftField h) (planeIso x, planeIso y) = (D h).1 (x, y) := by
  change (D (toPlane (liftField h))).1 (planeIso.symm (planeIso x), planeIso.symm (planeIso y)) = _
  rw [toPlane_lift, planeIso.symm_apply_apply, planeIso.symm_apply_apply]

 theorem ae_log_bound {ξ : Ioi (0 : ℝ)} (hQ : IsLFPPExponent ξ 2)
    {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ, 0 < θ → θ < (ξ : ℝ) / 4 →
      Internal.LogBound (ofPlane D (liftField (h ω))) θ := by
  have hrat : ∀ᵐ ω ∂P, ∀ θ : ℚ, 0 < (θ : ℝ) → (θ : ℝ) < (ξ : ℝ) / 4 →
      Internal.LogBound (ofPlane D (liftField (h ω))) θ := ae_all_iff.2 fun θ => by
    by_cases hθ : 0 < (θ : ℝ) ∧ (θ : ℝ) < (ξ : ℝ) / 4
    · have hc : (θ : ℝ) < (ξ : ℝ) / (2 * SubcriticalLimit.Mx.qd 2) := by simpa only [qd_two, show (2 : ℝ) * 2 = 4 by norm_num] using hθ.2
      filter_upwards [Internal.plus_cont_bound le_rfl ξ.2 (strong hD) (fixed_finite hQ hD)
        hθ.1 hc P _ (plus_cont_lift hh)] with ω hw _ _ using hw.log hθ.1
    · exact Eventually.of_forall fun _ h1 h2 => (hθ ⟨h1, h2⟩).elim
  filter_upwards [hrat] with ω hw θ hθ hθc
  obtain ⟨θ', h1, h2⟩ := exists_rat_btwn hθc
  exact (hw θ' (hθ.trans h1) h2).weaken h1.le

end CriticalFK.P01.Plane
