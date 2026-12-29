import CriticalFK.F06GridBuffers
import CriticalFK.F06SphereTopology
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Metric control near the omitted point of a sphere chart -/

namespace CriticalFK.F06

open Set Function Metric Topology MoT.Top.Moore

theorem sphere_chart {Y : Type*} [TopologicalSpace Y] (hY : IsTopSphere Y) (p : Y) :
    ∃ ψ : ℂ → Y, IsOpenEmbedding ψ ∧ range ψ = {p}ᶜ := by
  obtain ⟨e⟩ := hY
  obtain ⟨φ,hφ,hr⟩ := MoT.Pf.S01_M2.exists_chart (e p)
  refine ⟨e.symm ∘ φ,e.symm.isOpenEmbedding.comp hφ,?_⟩
  rw [range_comp,hr,image_compl_eq e.symm.bijective]
  simp

theorem chart_outer_control {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ) (p : Y) (hrange : range ψ = {p}ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧
      (ψ '' openRect (-R+1) (R-1) (-R+1) (R-1))ᶜ ⊆ ball p ε := by
  have hK : IsCompact ((ball p ε)ᶜ) := isOpen_ball.isClosed_compl.isCompact
  have hKr : (ball p ε)ᶜ ⊆ range ψ := by
    rw [hrange]
    intro y hy he
    have : y = p := he
    subst y
    exact hy (mem_ball_self hε)
  have hpre := hψ.isEmbedding.isInducing.isCompact_preimage' hK hKr
  obtain ⟨M,hM,hbound⟩ := hpre.isBounded.subset_ball_lt 0 (0 : ℂ)
  refine ⟨M+2,by linarith,?_⟩
  intro y hy
  by_contra hyn
  obtain ⟨z,rfl⟩ := hKr hyn
  apply hy
  refine ⟨z,?_,rfl⟩
  have hz : ‖z‖ < M := by simpa only [mem_ball,dist_zero_right] using hbound hyn
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  change (_ < z.re ∧ z.re < _) ∧ (_ < z.im ∧ z.im < _)
  constructor <;> constructor <;> linarith [hre'.1,hre'.2,him'.1,him'.2]

end CriticalFK.F06
