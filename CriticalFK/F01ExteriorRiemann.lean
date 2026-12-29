import CriticalFK.F01ExteriorModel
import CriticalFK.F01EmbeddedInverse
import CriticalFK.F01HolomorphicFunctions

/-! A Riemann map of a circular exterior contained in a holomorphic chart. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

structure ExteriorDiskMap (c : OpenPartialHomeomorph P.Space ℂ) (r : ℝ)
    (q : P.Space) (G : P.Space → ℂ) : Prop where
  continuous_closed : ContinuousOn G (chartClosedExterior c r)
  holomorphic : P.IsHolomorphicOn G (chartExterior c r)
  bij_closed : BijOn G (chartClosedExterior c r) (closedBall 0 1)
  bij_open : BijOn G (chartExterior c r) (ball 0 1)
  base : G q = 0

theorem exists_exteriorDiskMap_of_chart (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ)
    (hct : c.target = ball 0 1) (hd : P.IsHolomorphicChart d)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hsub : chartClosedExterior c r ⊆ d.source) (q : P.Space) (hq : q ∈ chartExterior c r) :
    ∃ G : P.Space → ℂ, P.ExteriorDiskMap c r q G := by
  obtain ⟨E, hEB, hEK⟩ := exists_exterior_model S c hct hr hr1
  let v : ℂ → ℂ := fun z => d (E (pt z))
  have hKmap {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : E (pt z) ∈ chartClosedExterior c r :=
    hEK ▸ mem_image_of_mem E (mem_image_of_mem pt hz)
  have hvc : ContinuousOn v (closedBall 0 1) :=
    d.continuousOn.comp (E.continuous.comp OnePoint.continuous_coe).continuousOn
      (fun _ hz => hsub (hKmap hz))
  have hvi : InjOn v (closedBall 0 1) := by
    intro z hz w hw he
    exact OnePoint.coe_injective (E.injective (d.injOn (hsub (hKmap hz)) (hsub (hKmap hw)) he))
  have hvB : v '' ball (0 : ℂ) 1 = d '' chartExterior c r := by
    calc
      _ = d '' (E '' (pt '' ball (0 : ℂ) 1)) := by simp only [image_image]; rfl
      _ = _ := by rw [hEB]
  have hvK : v '' closedBall (0 : ℂ) 1 = d '' chartClosedExterior c r := by
    calc
      _ = d '' (E '' (pt '' closedBall (0 : ℂ) 1)) := by simp only [image_image]; rfl
      _ = _ := by rw [hEK]
  have hp : d q ∈ v '' ball (0 : ℂ) 1 := hvB.symm ▸ mem_image_of_mem d hq
  obtain ⟨ψ, hψc, hψK, hψd, hψB, hψ0⟩ := exists_inverse_disk_map_for_embedding hvc hvi hp
  have hV : IsOpen (v '' ball (0 : ℂ) 1) := IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball
    (hvc.mono ball_subset_closedBall) (hvi.mono ball_subset_closedBall)
  have hdK : BijOn d (chartClosedExterior c r) (v '' closedBall (0 : ℂ) 1) := by
    rw [hvK]
    exact ⟨mapsTo_image _ _, d.injOn.mono hsub, surjOn_image _ _⟩
  have hdB : BijOn d (chartExterior c r) (v '' ball (0 : ℂ) 1) := by
    rw [hvB]
    exact ⟨mapsTo_image _ _, d.injOn.mono ((chartExterior_subset_closedExterior c r).trans hsub),
      surjOn_image _ _⟩
  refine ⟨ψ ∘ d, ?_⟩
  refine ⟨hψc.comp (d.continuousOn.mono hsub) hdK.mapsTo, ?_, hψK.comp hdK, hψB.comp hdB, hψ0⟩
  have hdh : P.IsHolomorphicOn d (chartExterior c r) :=
    IsHolomorphicOn.mono P (hd.isHolomorphicOn P S)
      ((chartExterior_subset_closedExterior c r).trans hsub)
  exact IsHolomorphicOn.comp P hdh hV hψd hdB.mapsTo

theorem ExteriorDiskMap.norm_boundary {c : OpenPartialHomeomorph P.Space ℂ} {r : ℝ}
    {q : P.Space} {G : P.Space → ℂ} (hG : P.ExteriorDiskMap c r q G)
    {x : P.Space} (hx : x ∈ c.source) (hxr : ‖c x‖ = r) : ‖G x‖ = 1 := by
  have hxC : x ∈ chartClosedExterior c r := (mem_chartClosedExterior_of_source c hx).mpr hxr.ge
  have hle : ‖G x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hG.bij_closed.mapsTo hxC)
  apply le_antisymm hle
  by_contra hn
  have hlt : G x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
  obtain ⟨y, hy, he⟩ := hG.bij_open.surjOn hlt
  have hyx : y = x := hG.bij_closed.injOn (chartExterior_subset_closedExterior c r hy) hxC he
  have hxE : x ∈ chartExterior c r := hyx ▸ hy
  exact ((mem_chartExterior_of_source c hx).mp hxE).ne hxr.symm

theorem ExteriorDiskMap.nonzero_in_chart {c : OpenPartialHomeomorph P.Space ℂ} {r : ℝ}
    {q : P.Space} {G : P.Space → ℂ} (hG : P.ExteriorDiskMap c r q G)
    (hq : q ∉ c.source) {x : P.Space} (hx : x ∈ c.source ∩ chartExterior c r) : G x ≠ 0 := by
  intro he
  have hqE : q ∈ chartExterior c r := chartExterior_contains_outside c r hq
  have hxq : x = q := hG.bij_open.injOn hx.2 hqE (he.trans hG.base.symm)
  exact hq (hxq ▸ hx.1)

end CriticalFK.F01.SidePairing
