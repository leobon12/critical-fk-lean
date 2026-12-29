import CriticalFK.P11SphereBasic
import MoT.Pf.S23_I1ra

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open MoT MoT.Anc MoT.SRO3 MoT.S06O2

theorem hat_firstHit_nonpos {b : TwoSided} (hb : GoodTwo b) (d x : ℝ) (hx : x ≤ 0) :
    hat 1 d b x = firstHit 1 d b x := by
  rcases lt_or_eq_of_le hx with hx | rfl
  · simp only [hat, firstHit, not_le.2 hx, ite_false]
  · have h1 := (condPos_good (d := d) zero_le_one hb.2.1).1
    have h2 := (condPos_good (d := d) zero_le_one hb.2.2).1
    simp [hat, firstHit, h1, h2, hb.1.1]

def radialDifference (d : ℝ) (b : TwoSided) (z : ℂ) : ℝ :=
  hat 1 d b (Real.log (max ‖z‖ 1)) - firstHit 1 d b (Real.log (max ‖z‖ 1))

theorem continuous_radialDifference {b : TwoSided} (hb : GoodTwo b) (d : ℝ) :
    Continuous (radialDifference d b) := by
  have hm : Continuous fun z : ℂ => Real.log (max ‖z‖ 1) :=
    (continuous_norm.max continuous_const).log fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact ((hat_good zero_le_one d hb).1.comp hm).sub ((firstHit_good zero_le_one d hb).1.comp hm)

theorem radialDifference_eq {b : TwoSided} (hb : GoodTwo b) (d : ℝ) (z : ℂ) :
    radialDifference d b z = hat 1 d b (Real.log ‖z‖) - firstHit 1 d b (Real.log ‖z‖) := by
  unfold radialDifference
  by_cases hz : 1 ≤ ‖z‖
  · rw [max_eq_left hz]
  · have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) (not_le.1 hz).le
    rw [max_eq_right (not_le.1 hz).le, Real.log_one,
      hat_firstHit_nonpos hb d 0 le_rfl, hat_firstHit_nonpos hb d _ hlog]
    simp only [sub_self]

theorem maxField_eq_cone_add {b : TwoSided} (hb : GoodTwo b) (γ d : ℝ) (Y : PlaneField) :
    radField γ (hat 1 d b) Y = radField γ (firstHit 1 d b) Y + regular ⊤ (radialDifference d b) := by
  ext φ
  rw [radField_eval γ (hat_good zero_le_one d hb)]
  change _ = radField γ (firstHit 1 d b) Y φ + regular ⊤ (radialDifference d b) φ
  rw [radField_eval γ (firstHit_good zero_le_one d hb),
    Lib.N25_2.regular_apply ((continuous_radialDifference hb d).locallyIntegrable.locallyIntegrableOn _)]
  have hi : Integrable (fun z => radialDifference d b z * φ z) := by
    simpa only [smul_eq_mul] using
      ((continuous_radialDifference hb d).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        φ.continuous φ.hasCompactSupport)
  rw [add_assoc, ← integral_add (integrable_rad γ (firstHit_good zero_le_one d hb) φ) hi]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [radialDifference_eq hb]
  unfold rad
  ring

theorem maxZero_area_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), AreaRule γ ⊤ h := by
  have hcone : ∀ᵐ p ∂fieldSample ⊤ latC,
      AreaRule γ ⊤ (radField γ (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1) p.2) :=
    ae_of_ae_map (aemeasurable_firstHit latC γ zero_le_one _) (MoT.Pf.S23_I1r.cone_rule hγ)
  apply MoT.S15O3.ae_map_law (MoT.S04C3.aem_zero latC γ zero_le_one _)
  filter_upwards [hcone, ae_good_sample latC] with p hp hb
  change AreaRule γ ⊤ (radField γ (fun x => 0 + hat 1 (coneDrift γ (4 - γ ^ 2)) p.1 x) p.2)
  simp only [zero_add]
  rw [maxField_eq_cone_add hb]
  exact MoT.Pf.S23_I1r.rule_add hp (continuous_radialDifference hb _)

theorem sphere_area_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (A : ℝ) :
    ∀ᵐ h ∂sphereAt γ (4 - γ ^ 2) A, AreaRule γ ⊤ h := by
  apply withSize_ae (MoT.S04C3.meas_sphere γ)
  filter_upwards [maxZero_area_rule hγ] with h hh
  intro c
  exact MoT.Pf.S23_I1r.rule_add hh (continuous_const : Continuous fun _ : ℂ => c)

end CriticalFK.P11
