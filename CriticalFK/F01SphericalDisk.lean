import CriticalFK.F01Invariance
import IGBlueprint.Lib.N30_1DiskEmbedding

/-! A prescribed closed-disk embedding into the sphere extends topologically. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem exists_sphere_homeo_extending_disk {v : ℂ → Sph}
    (hc : ContinuousOn v (closedBall 0 1)) (hi : InjOn v (closedBall 0 1))
    (q : Sph) (hq : q ∉ v '' closedBall 0 1) :
    ∃ H : Sph ≃ₜ Sph, ∀ z ∈ closedBall (0 : ℂ) 1, H (pt z) = v z := by
  obtain ⟨M, _, hM⟩ := exists_mobius_to_pole q
  have hfin {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : M (v z) ≠ pole := by
    intro he
    exact hq ⟨z, hz, M.injective (he.trans hM.symm)⟩
  let w : ℂ → ℂ := fun z => value (M (v z))
  have hwc : ContinuousOn w (closedBall 0 1) := by
    intro z hz
    exact (MoT.S16C7.value_cont (hfin hz)).comp_continuousWithinAt
      (f := fun t => M (v t)) ((M.continuous.comp_continuousOn hc) z hz)
  have hwi : InjOn w (closedBall 0 1) := by
    intro z hz t ht he
    apply hi hz ht
    apply M.injective
    exact (MoT.S16C7.pt_value (hfin hz)).symm.trans
      ((congrArg pt he).trans (MoT.S16C7.pt_value (hfin ht)))
  have hwo : IsOpen (w '' ball 0 1) := IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball
    (hwc.mono ball_subset_closedBall) (hwi.mono ball_subset_closedBall)
  obtain ⟨E, hE⟩ := IGBlueprint.Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hwc hwi hwo
  refine ⟨E.onePointCongr.trans M.symm, ?_⟩
  intro z hz
  change M.symm (pt (E z)) = v z
  rw [hE hz]
  change M.symm (pt (value (M (v z)))) = v z
  rw [MoT.S16C7.pt_value (hfin hz), M.symm_apply_apply]

theorem sphere_homeo_extending_chart {X : Type*} [TopologicalSpace X]
    (S : X ≃ₜ Sph) (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ H : Sph ≃ₜ X, ∀ z ∈ closedBall (0 : ℂ) 1,
      H (pt z) = c.symm ((r : ℂ) * z) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have htarget {z : ℂ} (hz : ‖z‖ < 1) : z ∈ c.target := by
    rw [hct]
    exact mem_ball_zero_iff.mpr hz
  have hsmall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
      ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [mem_closedBall_zero_iff.mp hz]
  let v : ℂ → Sph := fun z => S (c.symm ((r : ℂ) * z))
  have hvc : ContinuousOn v (closedBall 0 1) := S.continuous.comp_continuousOn
    (c.continuousOn_symm.comp (by fun_prop) (fun z hz => htarget ((hsmall hz).trans_lt hr1)))
  have hvi : InjOn v (closedBall 0 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrC (c.symm.injOn (htarget ((hsmall hz).trans_lt hr1))
      (htarget ((hsmall hw).trans_lt hr1)) (S.injective he))
  let a : ℂ := ((r + 1) / 2 : ℝ)
  have ha : ‖a‖ = (r + 1) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (r + 1) / 2)]
  have haT : a ∈ c.target := htarget (by rw [ha]; linarith)
  let q := S (c.symm a)
  have hq : q ∉ v '' closedBall 0 1 := by
    rintro ⟨z, hz, he⟩
    have he' := c.symm.injOn (htarget ((hsmall hz).trans_lt hr1)) haT (S.injective he)
    have hn := hsmall hz
    rw [he', ha] at hn
    linarith
  obtain ⟨H, hH⟩ := exists_sphere_homeo_extending_disk hvc hvi q hq
  refine ⟨H.trans S.symm, ?_⟩
  intro z hz
  change S.symm (H (pt z)) = c.symm ((r : ℂ) * z)
  rw [hH z hz]
  exact S.symm_apply_apply _

end CriticalFK.F01
