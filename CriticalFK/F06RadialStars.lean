import CriticalFK.F06EmbeddedDisk

/-! # Radial stars inside the embedded vertex disks -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore
open scoped unitInterval

def radialSpoke (z : ℂ) : Set ℂ := range (fun t : I => (t : ℝ) • z)

theorem radialSpoke_arc {z : ℂ} (hz : z ≠ 0) : IsArc (radialSpoke z) 0 z := by
  refine ⟨fun t : I => (t : ℝ) • z, by fun_prop, ?_, by simp, by simp, rfl⟩
  intro s t h
  exact Subtype.ext (smul_left_injective ℝ hz h)

theorem radialSpoke_closedBall {z : ℂ} {r : ℝ} (hz : z ∈ sphere 0 r) :
    radialSpoke z ⊆ closedBall 0 r := by
  rintro _ ⟨t, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1,
    mem_sphere_zero_iff_norm.1 hz]
  exact mul_le_of_le_one_left ((mem_sphere_zero_iff_norm.1 hz) ▸ norm_nonneg z) t.2.2

theorem radialSpoke_sphere {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ sphere 0 r) :
    radialSpoke z ∩ sphere 0 r = {z} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    have he := mem_sphere_zero_iff_norm.1 ht
    rw [norm_smul, Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.1 hz] at he
    have ht1 : (t : ℝ) = 1 := by nlinarith
    simp [ht1]
  · rintro _ rfl
    exact ⟨⟨1, by simp⟩, hz⟩

theorem radialSpoke_inter {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ sphere 0 r) (hw : w ∈ sphere 0 r) (hzw : z ≠ w) :
    radialSpoke z ∩ radialSpoke w = {0} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    dsimp only at ht
    have he := congrArg norm ht
    rw [norm_smul, norm_smul, Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg s.2.1,
      mem_sphere_zero_iff_norm.1 hw, mem_sphere_zero_iff_norm.1 hz] at he
    have hst : (s : ℝ) = t := by nlinarith
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · rw [← hst] at ht
      have hwz : w = z := smul_right_injective ℂ hs ht
      exact (hzw hwz.symm).elim
  · rintro _ rfl
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem radialSpoke_sdiff_endpoint {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ sphere 0 r) : radialSpoke z \ {z} ⊆ ball 0 r := by
  intro x hx
  have hle := mem_closedBall_zero_iff.1 (radialSpoke_closedBall hz hx.1)
  apply mem_ball_zero_iff.2
  apply lt_of_le_of_ne hle
  intro he
  have hm : x ∈ radialSpoke z ∩ sphere 0 r := ⟨hx.1, mem_sphere_zero_iff_norm.2 he⟩
  exact hx.2 ((radialSpoke_sphere hr hz) ▸ hm)

/-- Distinct boundary endpoints have spokes meeting only at the center. -/
theorem embedded_radialSpoke_inter {X : Type*} [TopologicalSpace X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ sphere 0 r) (hw : w ∈ sphere 0 r) (hzw : z ≠ w) :
    (ψ '' radialSpoke z) ∩ (ψ '' radialSpoke w) = {ψ 0} := by
  rw [← image_inter hψ.injective, radialSpoke_inter hr hz hw hzw, image_singleton]

end CriticalFK.F06
