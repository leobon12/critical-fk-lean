import InteractingSLE.Foundations.Complex.RiemannMap
import IGBlueprint.Lib.N30_1AffineDiskEmbedding

/-! # Enclosing a compact set by an embedded disk in a simply connected domain -/

namespace CriticalFK.F06

open Set Metric
open SupercriticalConformalCovariance InteractingSLE

/-- A compact set in a simply connected planar domain fits strictly inside an ambient
image of a round disk whose closed disk remains in the domain. -/
theorem planar_disk_enclosure {K U : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hc : IsConnected U) (hsc : IsSimplyConnected U) (hKU : K ⊆ U) :
    ∃ A : ℂ ≃ₜ ℂ, ∃ r : ℝ, 0 < r ∧ K ⊆ A '' ball 0 r ∧
      A '' closedBall 0 r ⊆ U := by
  by_cases hu : U = univ
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have hr0 : 0 < r := by
      obtain ⟨z, hz⟩ := hne
      exact (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 (hr hz))
    refine ⟨Homeomorph.refl ℂ, r, hr0, ?_, ?_⟩
    · simpa using hr
    · rw [hu]; exact subset_univ _
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨F, hF, -⟩ := exists_isConformalBijection_ball hU hc hsc hu (hKU hz₀)
  let G := Function.invFunOn F U
  have hG := isConformalBijection_invFunOn hU hF
  have hL : IsCompact (F '' K) := hK.image_of_continuousOn (hF.1.continuousOn.mono hKU)
  obtain ⟨z, hz, hmax⟩ := hL.exists_isMaxOn
    ⟨F z₀, mem_image_of_mem F hz₀⟩ continuous_norm.continuousOn
  have hzD : z ∈ ball (0 : ℂ) 1 := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact hF.2.mapsTo (hKU hw)
  let r := (‖z‖ + 1) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.1 hzD]
  have hLr : F '' K ⊆ ball 0 r := by
    intro w hw
    apply mem_ball_zero_iff.2
    have hm : ‖w‖ ≤ ‖z‖ := hmax hw
    dsimp [r]
    linarith [mem_ball_zero_iff.1 hzD]
  have hb : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  obtain ⟨A, hA⟩ := IGBlueprint.Lib.N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hG.1.continuousOn.mono hcl) (hG.2.injOn.mono hcl)
    (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hG.1.mono hb)
      (hG.2.injOn.mono hb))
  refine ⟨A, r, hr, ?_, ?_⟩
  · intro w hw
    have hf := hLr (mem_image_of_mem F hw)
    refine ⟨F w, hf, (hA (ball_subset_closedBall hf)).trans ?_⟩
    exact hF.2.injOn.leftInvOn_invFunOn (hKU hw)
  · rintro _ ⟨w, hw, rfl⟩
    rw [hA hw]
    exact hG.2.mapsTo (hcl hw)

end CriticalFK.F06
