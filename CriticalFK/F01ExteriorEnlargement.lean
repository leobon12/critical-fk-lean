import CriticalFK.F01ExteriorRiemann
import CriticalFK.F01SurfaceReflection

/-! Enlarging a uniformized exterior by reflection and a new planar Riemann map. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem ExteriorDiskMap.enlarge (S : P.Space ≃ₜ Sph)
    {c : OpenPartialHomeomorph P.Space ℂ} (hc : P.IsHolomorphicChart c)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {q : P.Space} (hq : q ∉ c.source) {G : P.Space → ℂ} (hG : P.ExteriorDiskMap c r q G)
    {t : ℝ} (hrt : r ^ 2 < t) (ht1 : t < 1) :
    ∃ F : P.Space → ℂ, P.ExteriorDiskMap c t q F := by
  let : T2Space P.Space := S.isEmbedding.t2Space
  have hsr : r ^ 2 < 1 := by nlinarith
  have hclosed : closedBall (0 : ℂ) (r ^ 2) ⊆ c.target := by
    rw [hct]
    exact closedBall_subset_ball hsr
  obtain ⟨hFh, hFi⟩ := P.reflected_exterior_function S c hc hct hr hr1 G
    hG.continuous_closed hG.holomorphic hG.bij_closed.injOn
    (fun _ hx hxr => hG.norm_boundary P hx hxr)
    (fun _ hx => mem_ball_zero_iff.mp (hG.bij_open.mapsTo hx))
    (fun _ hx => hG.nonzero_in_chart P hq hx)
  let d := P.chartFromInjection S (chartExterior_open c hclosed) hFh.1 hFi
  have hd : P.IsHolomorphicChart d :=
    P.chartFromInjection_holomorphic S (chartExterior_open c hclosed) hFh hFi
  have hsub : chartClosedExterior c t ⊆ d.source := chartClosedExterior_subset_exterior c hrt
  exact P.exists_exteriorDiskMap_of_chart S c d hct hd
    ((sq_nonneg r).trans_lt hrt) ht1 hsub q (chartExterior_contains_outside c t hq)

end CriticalFK.F01.SidePairing
