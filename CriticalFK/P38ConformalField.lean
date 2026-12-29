import CriticalFK.P38HeightShift
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

/-! Scalar conformal transport of the constant-boundary GFF used by the
nesting construction. There is no imaginary-geometry charge term. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38

theorem conformal_localCoord {U V : Window} {f : ST3.Sphere → ST3.Sphere}
    (hf : IsUniformization f (onSphere U) (onSphere V)) :
    IsConformalBijection (localCoord f) U V := by
  obtain ⟨_, _, hb, _, hd⟩ := hf
  have hm (z : ℂ) (hz : z ∈ points U) : f (pt z) ∈ onSphere V :=
    hb.mapsTo ⟨z, hz, rfl⟩
  have hl (z : ℂ) (hz : z ∈ points U) : f (pt z) = pt (localCoord f z) := by
    obtain ⟨w, _, hw⟩ := hm z hz
    change f (pt z) = pt (value (f (pt z)))
    rw [← hw]
    rfl
  have hinj : Function.Injective pt := OnePoint.coe_injective
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩
  · apply (hd z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt
    rw [hl z hz]
    exact OnePoint.coe_ne_infty _
  · obtain ⟨w, hw, he⟩ := hm z hz
    rw [hl z hz] at he
    exact hinj he ▸ hw
  · apply hinj (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_)
    rw [hl z hz, hl w hw, he]
  · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn ⟨w, hw, rfl⟩
    exact ⟨z, hz, hinj ((hl z hz).symm.trans he)⟩

theorem distPullback_regular_const {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (c : ℝ) :
    distPullback hf (regular V (fun _ => c)) = regular U (fun _ => c) := by
  apply Lib.N25_2.fld_ext
  intro φ
  change regular V (fun _ => c) (confPushTest hf φ) = regular U (fun _ => c) φ
  rw [Lib.N25_2.regular_apply (P202.locInt_const _ _),
    Lib.N25_2.regular_apply (P202.locInt_const _ _), integral_mul_confPushTest]

theorem gff_map_distPullback_const {U V : Window} {f : ℂ → ℂ}
    (hU : LQGMetric.ZBAdmissible U) (hV : LQGMetric.ZBAdmissible V)
    (hf : IsConformalBijection f U V) (c : ℝ) :
    (gffLaw V (fun _ => c)).map (distPullback hf) = gffLaw U (fun _ => c) := by
  apply Lib.N27_1Fin.map_eq_gff hU (P202.locInt_const _ _)
  apply (Lib.N25_2.gff_iff (P202.locInt_const _ _)).2
  refine ⟨P202.isProbability_gff hV c, measurable_distPullback hf, ?_⟩
  have he : (fun T : Fld V => distPullback hf T - regular U (fun _ => c)) =
      fun T => distPullback hf (T - regular V (fun _ => c)) := by
    funext T
    rw [← distPullback_regular_const hf c]
    apply Lib.N25_2.fld_ext
    intro φ
    rfl
  rw [he]
  exact isZeroBoundaryGFF_distPullback hf
    (Lib.N25_2.isZeroBoundaryGFF_gffLaw hV (P202.locInt_const _ _))

#print axioms conformal_localCoord
#print axioms gff_map_distPullback_const

end CriticalFK.P38
