import CriticalFK.F01SphericalDisk
import CriticalFK.F01ChartRegions
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! A circular chart exterior is an actual topological disk. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole invert)
open IGBlueprint.Lib.SphereTopology

namespace CriticalFK.F01

theorem invert_image_openDisk :
    invertHomeo '' (pt '' ball (0 : ℂ) 1) = (pt '' closedBall (0 : ℂ) 1)ᶜ := by
  have hpt (A : Set ℂ) (z : ℂ) : pt z ∈ pt '' A ↔ z ∈ A := by
    constructor
    · rintro ⟨w, hw, he⟩
      rwa [OnePoint.coe_injective he] at hw
    · exact fun hz => ⟨z, hz, rfl⟩
  rw [invertHomeo.image_eq_preimage_symm]
  ext y
  induction y using OnePoint.rec with
  | infty =>
      change invert pole ∈ pt '' ball (0 : ℂ) 1 ↔ pole ∉ pt '' closedBall (0 : ℂ) 1
      rw [invert_pole]
      constructor
      · rintro _ ⟨z, _, he⟩
        exact OnePoint.coe_ne_infty z he
      · intro _
        exact ⟨0, mem_ball_self one_pos, rfl⟩
  | coe z =>
      change invert (pt z) ∈ pt '' ball (0 : ℂ) 1 ↔ pt z ∉ pt '' closedBall (0 : ℂ) 1
      by_cases hz : z = 0
      · subst z
        rw [invert_pt_zero]
        constructor
        · rintro ⟨w, _, he⟩
          exact (OnePoint.coe_ne_infty w he).elim
        · intro hn
          exact (hn ⟨0, mem_closedBall_self zero_le_one, rfl⟩).elim
      · rw [invert_pt_of_ne hz]
        rw [hpt, hpt, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_inv, not_le]
        exact inv_lt_one₀ (norm_pos_iff.mpr hz)

theorem invert_image_closedDisk :
    invertHomeo '' (pt '' closedBall (0 : ℂ) 1) = (pt '' ball (0 : ℂ) 1)ᶜ := by
  have he := congrArg (fun A : Set Sph => invertHomeo '' A) invert_image_openDisk
  rw [invertHomeo.image_compl] at he
  have hid : invertHomeo '' (invertHomeo '' (pt '' ball (0 : ℂ) 1)) =
      pt '' ball (0 : ℂ) 1 := by
    have hfun : (fun x : Sph => invertHomeo (invertHomeo x)) = id := funext invert_invert
    rw [image_image, hfun, image_id]
  rw [hid] at he
  simpa only [compl_compl] using (congrArg (fun A : Set Sph => Aᶜ) he).symm

variable {X : Type*} [TopologicalSpace X]

theorem chart_model_images (c : OpenPartialHomeomorph X ℂ) (hct : c.target = ball 0 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (H : Sph ≃ₜ X)
    (hH : ∀ z ∈ closedBall (0 : ℂ) 1, H (pt z) = c.symm ((r : ℂ) * z)) :
    H '' (pt '' ball (0 : ℂ) 1) = chartDisk c r ∧
      H '' (pt '' closedBall (0 : ℂ) 1) = chartClosedDisk c r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsmall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : (r : ℂ) * z ∈ c.target := by
    rw [hct, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [mem_closedBall_zero_iff.mp hz]
  constructor
  · ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hH z (ball_subset_closedBall hz)]
      refine ⟨c.map_target (hsmall (ball_subset_closedBall hz)), ?_⟩
      change c (c.symm ((r : ℂ) * z)) ∈ ball 0 r
      rw [c.right_inv (hsmall (ball_subset_closedBall hz)), mem_ball_zero_iff,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    · rintro ⟨hx, hxr⟩
      have hz : c x / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact (div_lt_one hr).mpr (mem_ball_zero_iff.mp hxr)
      refine ⟨pt (c x / r), ⟨_, hz, rfl⟩, ?_⟩
      rw [hH _ (ball_subset_closedBall hz), mul_div_cancel₀ _ hrC, c.left_inv hx]
  · ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hH z hz]
      refine ⟨c.map_target (hsmall hz), ?_⟩
      change c (c.symm ((r : ℂ) * z)) ∈ closedBall 0 r
      rw [c.right_inv (hsmall hz), mem_closedBall_zero_iff,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [mem_closedBall_zero_iff.mp hz]
    · rintro ⟨hx, hxr⟩
      have hz : c x / (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hxr)
      refine ⟨pt (c x / r), ⟨_, hz, rfl⟩, ?_⟩
      rw [hH _ hz, mul_div_cancel₀ _ hrC, c.left_inv hx]

theorem exists_exterior_model (S : X ≃ₜ Sph) (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ E : Sph ≃ₜ X,
      E '' (pt '' ball (0 : ℂ) 1) = chartExterior c r ∧
      E '' (pt '' closedBall (0 : ℂ) 1) = chartClosedExterior c r := by
  obtain ⟨H, hH⟩ := sphere_homeo_extending_chart S c hct hr hr1
  obtain ⟨hB, hK⟩ := chart_model_images c hct hr hr1 H hH
  refine ⟨invertHomeo.trans H, ?_, ?_⟩
  · change (fun z => H (invertHomeo z)) '' (pt '' ball (0 : ℂ) 1) = _
    rw [← image_image H invertHomeo, invert_image_openDisk, H.image_compl, hK]
    rfl
  · change (fun z => H (invertHomeo z)) '' (pt '' closedBall (0 : ℂ) 1) = _
    rw [← image_image H invertHomeo, invert_image_closedDisk, H.image_compl, hB]
    rfl

theorem chartExterior_simplyConnected (S : X ≃ₜ Sph) (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsSimplyConnected (chartExterior c r) := by
  obtain ⟨E, hE, _⟩ := exists_exterior_model S c hct hr hr1
  rw [← hE, E.isSimplyConnected_image]
  have hp : IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  exact hp.isSimplyConnected_image.mpr (InteractingSLE.isSimplyConnected_ball 0 one_pos)

end CriticalFK.F01
