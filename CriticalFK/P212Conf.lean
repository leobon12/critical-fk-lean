import CriticalFK.P212Reflect
import CriticalFK.S10DefsEnergy
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.Reversal.Inverse
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

/-! P212: the free field with constant mean under a conformal bijection. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal
namespace CriticalFK.P212
open S10

variable {U V : Window} {f g : ℂ → ℂ}

/-- The pulled back field. -/
def pull (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) (T : Fld V) : Fld U :=
  distPullback hf T

theorem pull_apply (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) (T : Fld V) (φ : Test U) :
    pull hf T φ = T (confPushTest hf φ) := rfl

theorem measurable_pull (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) : Measurable (pull hf) :=
  measurable_distPullback hf

theorem test_zero (φ : Test U) {z : ℂ} (hz : z ∉ points U) : φ z = 0 := by
  by_contra h
  exact hz (φ.tsupport_subset (subset_tsupport _ h))

theorem push_push (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ))
    (hg : IsConformalBijection g (V : Set ℂ) (U : Set ℂ)) (h : ∀ z ∈ points U, g (f z) = z) (φ : Test U) :
    confPushTest hg (confPushTest hf φ) = φ := by
  set χ := confPushTest hg (confPushTest hf φ) with hχ
  have key : ∀ u : ℂ → ℝ, ∫ x, u x * χ x = ∫ x, u x * φ x := fun u => by
    rw [hχ, integral_mul_confPushTest hg _ u, integral_mul_confPushTest hf _ fun x => u (g x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ points U
    · show u (g (f z)) * φ z = _; rw [h z hz]
    · show u (g (f z)) * φ z = u z * φ z; rw [test_zero φ hz]; ring
  have hs := key fun x => χ x - φ x
  have hc : Continuous fun x => χ x - φ x := χ.continuous.sub φ.continuous
  have hcs : HasCompactSupport fun x => χ x - φ x := χ.hasCompactSupport.sub φ.hasCompactSupport
  have i1 : Integrable fun x => (χ x - φ x) * χ x :=
    (hc.mul χ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have i2 : Integrable fun x => (χ x - φ x) * φ x :=
    (hc.mul φ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have h0 : ∫ x, (χ x - φ x) * (χ x - φ x) = 0 := by
    have : ∫ x, ((χ x - φ x) * χ x - (χ x - φ x) * φ x) = 0 := by
      rw [integral_sub i1 i2, hs, sub_self]
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    ((hc.mul hc).integrable_of_hasCompactSupport hcs.mul_right)).1 h0
  have h2 := (Continuous.ae_eq_iff_eq volume (hc.mul hc) continuous_const).1 h1
  ext z
  have := congrFun h2 z
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

theorem pull_pull (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ))
    (hg : IsConformalBijection g (V : Set ℂ) (U : Set ℂ)) (h : ∀ z ∈ points U, g (f z) = z) (T : Fld U) :
    pull hf (pull hg T) = T := by
  apply DFunLike.ext
  intro φ
  rw [pull_apply, pull_apply, push_push hf hg h]

/-- The pulled back field has the law of the field with the same constant mean. -/
theorem pull_law (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) (hV : ZBAdmissible V) (m : ℝ) :
    (gffLaw V fun _ => m).map (pull hf) = gffLaw U fun _ => m := by
  have := P202.isProbability_gff hV m
  have hU := zbAdmissible_of_conf hf hV
  refine Lib.N27_1Fin.map_eq_gff hU (P202.locInt_const _ _)
    (Lib.N26_1Fin.gff_of_char hU (P202.locInt_const _ _) (measurable_pull hf) fun φ => ?_)
  have h := P202.gff_char_const hV m (confPushTest hf φ)
  have e := integral_mul_confPushTest hf φ fun _ => m
  have hc := Lib.N4_1.greenCov_subdomain_transport hf (D := points U) (E := points V) Subset.rfl
    U.isOpen V.isOpen hf.2.image_eq φ φ
  simp only [pull_apply]
  rw [h, hc, ← e, integral_const_mul]

theorem ae_pull (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) (hV : ZBAdmissible V) {m : ℝ}
    {p : Fld U → Prop} (h : ∀ᵐ T ∂gffLaw U (fun _ => m), p T) :
    ∀ᵐ T ∂gffLaw V (fun _ => m), p (pull hf T) := by
  rw [← pull_law hf hV m] at h
  exact ae_of_ae_map (measurable_pull hf).aemeasurable h

end CriticalFK.P212
