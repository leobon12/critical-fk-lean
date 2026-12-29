import CriticalFK.S10DefsRegularity
import IGBlueprint.Lib.N30_2AnnulusSequence
import InteractingSLE.Spec.Sobolev.GFFRegularity
import LQGMetric.Field.MarkovGermVer3A
import IGBlueprint.Lib.N26_1FinPlate

/-! P202: two bounds for the variance of a bump of size `r`. If a connected set of the complement meets the small
ball and leaves the large one, the variance is bounded; in a domain which contains the ball of radius `R` it is at
least a multiple of `log (R / 4 r)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric QuantumZipper LQGMetric InteractingSLE.GFF
open scoped ENNReal

namespace CriticalFK.P202
open Lib.N30_2AnnulusBumps

/-- The constant of the upper bound. -/
def upC : ℝ := (2 * Real.pi) ^ 3 * (64 * expNegInvGlue 1 / bumpMass)

theorem upC_nonneg : 0 ≤ upC :=
  mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)) bumpMass_pos.le)

/-- `t` times the bump. -/
def bump {U : Window} (z : ℂ) (r : ℝ) (hr : 0 < r) (hB : closedBall z (2 * r) ⊆ U) (t : ℝ) : Test U :=
  t • annulusBump z r hr hB

variable {U : Window} {z : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall z (2 * r) ⊆ (U : Set ℂ)) (t : ℝ)

theorem bump_apply (w : ℂ) : bump z r hr hB t w = t * annulusBump z r hr hB w := rfl

theorem tsupport_bump : tsupport (bump z r hr hB t : ℂ → ℝ) ⊆ {w : ℂ | ‖w - z‖ ∈ Ioo (r / 2) (2 * r)} :=
  (tsupport_smul_subset_right (fun _ : ℂ => t) (annulusBump z r hr hB : ℂ → ℝ)).trans
    (tsupport_annulusBump z r hr hB)

theorem integral_bump : ∫ w, bump z r hr hB t w = t := by
  simp only [bump_apply]
  rw [integral_const_mul, integral_annulusBump, mul_one]

theorem exists_sphere_mem {K : Set ℂ} (hK : IsPreconnected K) {z : ℂ} {a b : ℝ}
    (h1 : ∃ w ∈ K, dist w z ≤ a) (h2 : ∃ w ∈ K, b ≤ dist w z) {s : ℝ} (hs : s ∈ Ioo a b) :
    ∃ w ∈ sphere z s, w ∈ K := by
  have hI := (hK.image (fun w => dist w z) (continuous_id.dist continuous_const).continuousOn).ordConnected
  obtain ⟨u, hu, hua⟩ := h1
  obtain ⟨v, hv, hvb⟩ := h2
  obtain ⟨w, hw, he⟩ := hI.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨hua.trans hs.1.le, hs.2.le.trans hvb⟩
  exact ⟨w, mem_sphere.2 he, hw⟩

theorem cov_le_of_hit {A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) {K : Set ℂ} (hKA : K ⊆ (A : Set ℂ)ᶜ)
    (hK : IsPreconnected K) (h1 : ∃ w ∈ K, dist w z ≤ r / 2) (h2 : ∃ w ∈ K, 2 * r ≤ dist w z) :
    greenCov (points A) (bump z r hr hB t) (bump z r hr hB t) ≤ t ^ 2 * upC := by
  refine (Lib.N30_2AnnulusPairing.ambient_cov_le_annulus hU hAU (bump z r hr hB t) (by positivity)
    (tsupport_bump hr hB t) fun s hs => ?_).trans ?_
  · obtain ⟨w, hw, hwK⟩ := exists_sphere_mem hK h1 h2 hs
    exact ⟨w, hw, hKA hwK⟩
  · have h := annulusBump_weighted_sq_le z r hr hB
    have e : ∫ w, (bump z r hr hB t w * ‖w - z‖) ^ 2 =
        t ^ 2 * ∫ w, (annulusBump z r hr hB w * ‖w - z‖) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show (t * annulusBump z r hr hB w * ‖w - z‖) ^ 2 = _
      ring
    rw [e]
    unfold upC
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t ^ 2 * (2 * Real.pi) ^ 3)
    linarith

theorem le_cov {R : ℝ} (hU : ZBAdmissible U) (hR : 4 * r < R) (hBR : closedBall z R ⊆ (U : Set ℂ)) :
    t ^ 2 * (Real.log (R / (4 * r)) / 64) ≤ greenCov (points U) (bump z r hr hB t) (bump z r hr hB t) := by
  have h2r : 0 < 2 * r := by positivity
  have h4 : 2 * (2 * r) < R := by linarith
  let f : ℂ → ℝ := fun x => MarkovGermVer.logInf (2 * r) R (x - z)
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (MarkovGermVer.contDiff_logInf h2r h4).comp (contDiff_id.sub contDiff_const)
  have hsub : tsupport f ⊆ closedBall z R := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall, dist_eq_norm, not_le] at h
    exact hx (MarkovGermVer.logInf_eq_zero h2r h4 h.le)
  have hf : f ∈ zeroSpace (U : Set ℂ) :=
    ⟨hfs, (isCompact_closedBall z R).of_isClosed_subset (isClosed_tsupport f) hsub, hsub.trans hBR⟩
  have hL : 0 < Real.log (R / (4 * r)) := Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hE : dirichletEnergyOn (U : Set ℂ) f ≤ 64 / Real.log (R / (4 * r)) := by
    have e1 : ∫ x, ‖fderiv ℝ f x‖ ^ 2 = ∫ x, ‖fderiv ℝ (MarkovGermVer.logInf (2 * r) R) x‖ ^ 2 := by
      rw [← integral_sub_right_eq_self (fun y => ‖fderiv ℝ (MarkovGermVer.logInf (2 * r) R) y‖ ^ 2) z]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ‖fderiv ℝ f x‖ ^ 2 = _
      rw [show fderiv ℝ f x = fderiv ℝ (MarkovGermVer.logInf (2 * r) R) (x - z) by
        simpa using (fderiv_comp_sub (f := MarkovGermVer.logInf (2 * r) R) (x := x) z)]
    rw [K3.energy_eq_of_tsupport_subset hf.2.2, e1]
    have h := MarkovGermVer.integral_norm_fderiv_logInf_sq_le h2r h4
    rw [show 2 * (2 * r) = 4 * r by ring] at h
    calc (2 * Real.pi)⁻¹ * ∫ x, ‖fderiv ℝ (MarkovGermVer.logInf (2 * r) R) x‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * K3.logCutoffConst ^ 2 / Real.log (R / (4 * r))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 64 / Real.log (R / (4 * r)) := by
          rw [K3.logCutoffConst]; field_simp; norm_num
  have hI : ∫ x, f x * bump z r hr hB t x = t := by
    refine Eq.trans ?_ (integral_bump hr hB t)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show f x * bump z r hr hB t x = bump z r hr hB t x
    by_cases hx : bump z r hr hB t x = 0
    · rw [hx, mul_zero]
    · have h := tsupport_bump hr hB t (subset_tsupport _ hx)
      rw [show f x = 1 from MarkovGermVer.logInf_eq_one h2r h4 (by have := h.2; linarith), one_mul]
  have h := InteractingSLE.Sobolev.abs_integral_mul_le_sqrt hU (bump z r hr hB t) hf
  rw [hI] at h
  set G := greenCov (points U) (bump z r hr hB t) (bump z r hr hB t) with hG
  have hG0 : 0 ≤ G := Lib.N26_1Fin.greenCov_nonneg hU le_rfl _
  have hE0 : 0 ≤ dirichletEnergyOn (U : Set ℂ) f := by unfold dirichletEnergyOn; positivity
  have h5 : t ^ 2 ≤ G * dirichletEnergyOn (U : Set ℂ) f := by
    have := pow_le_pow_left₀ (abs_nonneg t) h 2
    rw [sq_abs, mul_pow] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.sq_sqrt hE0]
    congr 1
    exact Real.sq_sqrt hG0
  have h6 : t ^ 2 ≤ G * (64 / Real.log (R / (4 * r))) := h5.trans (mul_le_mul_of_nonneg_left hE hG0)
  calc t ^ 2 * (Real.log (R / (4 * r)) / 64)
      ≤ G * (64 / Real.log (R / (4 * r))) * (Real.log (R / (4 * r)) / 64) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = G := by field_simp

end CriticalFK.P202
