import CriticalFK.F01ChartRegions
import CriticalFK.F01HolomorphicFunctions
import CriticalFK.F01ScaledReflection

/-! The disk-enlargement step, on the actual triangle quotient. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01
variable {X : Type*} [TopologicalSpace X]

def surfaceReflect (c : OpenPartialHomeomorph X ℂ) (r : ℝ) (G : X → ℂ) (x : X) : ℂ := by
  classical
  exact if x ∈ c.source then scaledReflect r (G ∘ c.symm) (c x) else G x

theorem surfaceReflect_on_closedExterior (c : OpenPartialHomeomorph X ℂ) {r : ℝ}
    (hr : 0 < r) (G : X → ℂ) {x : X} (hx : x ∈ chartClosedExterior c r) :
    surfaceReflect c r G x = G x := by
  by_cases hxc : x ∈ c.source
  · rw [surfaceReflect, if_pos hxc,
      scaledReflect_outer hr _ ((mem_chartClosedExterior_of_source c hxc).mp hx)]
    simp only [Function.comp_apply, c.left_inv hxc]
  · simp only [surfaceReflect, if_neg hxc]

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem reflected_exterior_function (S : P.Space ≃ₜ Sph)
    (c : OpenPartialHomeomorph P.Space ℂ) (hc : P.IsHolomorphicChart c)
    (hct : c.target = ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (G : P.Space → ℂ)
    (hGc : ContinuousOn G (chartClosedExterior c r))
    (hGh : P.IsHolomorphicOn G (chartExterior c r))
    (hGi : InjOn G (chartClosedExterior c r))
    (hGb : ∀ x ∈ c.source, ‖c x‖ = r → ‖G x‖ = 1)
    (hGs : ∀ x ∈ chartExterior c r, ‖G x‖ < 1)
    (hGn : ∀ x ∈ c.source ∩ chartExterior c r, G x ≠ 0) :
    P.IsHolomorphicOn (surfaceReflect c r G) (chartExterior c (r ^ 2)) ∧
      InjOn (surfaceReflect c r G) (chartExterior c (r ^ 2)) := by
  let : T2Space P.Space := S.isEmbedding.t2Space
  have hclosed : closedBall (0 : ℂ) r ⊆ c.target := by
    rw [hct]
    exact closedBall_subset_ball hr1
  have hEO := chartExterior_open c hclosed
  let g : ℂ → ℂ := G ∘ c.symm
  have htarget {z : ℂ} (hz : ‖z‖ < 1) : z ∈ c.target := by
    rw [hct]
    exact mem_ball_zero_iff.mpr hz
  have hcg {z : ℂ} (hz : r ≤ ‖z‖ ∧ ‖z‖ < 1) :
      c.symm z ∈ chartClosedExterior c r := by
    apply (mem_chartClosedExterior_of_source c (c.map_target (htarget hz.2))).mpr
    simpa only [c.right_inv (htarget hz.2)] using hz.1
  have heg {z : ℂ} (hz : r < ‖z‖ ∧ ‖z‖ < 1) : c.symm z ∈ chartExterior c r := by
    apply (mem_chartExterior_of_source c (c.map_target (htarget hz.2))).mpr
    simpa only [c.right_inv (htarget hz.2)] using hz.1
  have hgc : ContinuousOn g {z | r ≤ ‖z‖ ∧ ‖z‖ < 1} :=
    hGc.comp (c.continuousOn_symm.mono (fun _ hz => htarget hz.2)) (fun _ hz => hcg hz)
  have hgd : DifferentiableOn ℂ g {z | r < ‖z‖ ∧ ‖z‖ < 1} :=
    fun z hz => (hGh.2 c hc z (htarget hz.2) (heg hz)).differentiableWithinAt
  have hgi : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ < 1} :=
    fun z hz w hw he => c.symm.injOn (htarget hz.2) (htarget hw.2)
      (hGi (hcg hz) (hcg hw) he)
  have hgb : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ = 1 := by
    intro z hz
    have hzt := htarget (hz.trans_lt hr1)
    exact hGb _ (c.map_target hzt) (by rwa [c.right_inv hzt])
  have hgs : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → 0 < ‖g z‖ ∧ ‖g z‖ < 1 := by
    intro z hzl hzu
    exact ⟨norm_pos_iff.mpr (hGn _ ⟨c.map_target (htarget hzu), heg ⟨hzl, hzu⟩⟩),
      hGs _ (heg ⟨hzl, hzu⟩)⟩
  obtain ⟨hFd, hFi, hFside⟩ := scaledReflect_holomorphic hr hr1 hgc hgd hgi hgb hgs
  have hFold : P.IsHolomorphicOn (surfaceReflect c r G) (chartExterior c r) :=
    IsHolomorphicOn.congr P hGh hEO
      (fun _ hx => surfaceReflect_on_closedExterior c hr G (chartExterior_subset_closedExterior c r hx))
  have hFcollar : P.IsHolomorphicOn (surfaceReflect c r G) (chartCollar c (r ^ 2) 1) := by
    have hA : IsOpen {z : ℂ | r ^ 2 < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hh := P.holomorphicOn_chart_comp S c hc hA hFd
    apply IsHolomorphicOn.congr P hh (chartCollar_open c (r ^ 2) 1)
    intro x hx
    simp only [surfaceReflect, if_pos hx.1, Function.comp_apply]
    rfl
  have hsq : r ^ 2 ≤ r := by nlinarith
  have hFH : P.IsHolomorphicOn (surfaceReflect c r G) (chartExterior c (r ^ 2)) := by
    rw [chartExterior_eq_union_collar c hsq hr1]
    exact IsHolomorphicOn.union P hFold hFcollar hEO (chartCollar_open c (r ^ 2) 1)
  have hGle {x : P.Space} (hx : x ∈ chartClosedExterior c r) : ‖G x‖ ≤ 1 := by
    by_cases hxc : x ∈ c.source
    · have hn := (mem_chartClosedExterior_of_source c hxc).mp hx
      rcases hn.eq_or_lt with hn | hn
      · exact (hGb x hxc hn.symm).le
      · exact (hGs x ((mem_chartExterior_of_source c hxc).mpr hn)).le
    · exact (hGs x (chartExterior_contains_outside c r hxc)).le
  have hinner {x : P.Space} (hx : x ∈ chartExterior c (r ^ 2))
      (hn : x ∉ chartClosedExterior c r) :
      x ∈ chartCollar c (r ^ 2) 1 ∧ 1 < ‖surfaceReflect c r G x‖ := by
    have hxd : x ∈ chartDisk c r := not_not.mp hn
    have hl := (mem_chartExterior_of_source c hxd.1).mp hx
    have hu : ‖c x‖ < r := mem_ball_zero_iff.mp hxd.2
    refine ⟨⟨hxd.1, hl, hu.trans hr1⟩, ?_⟩
    rw [surfaceReflect, if_pos hxd.1]
    exact hFside _ hl hu
  refine ⟨hFH, ?_⟩
  intro x hx y hy he
  by_cases hxo : x ∈ chartClosedExterior c r <;> by_cases hyo : y ∈ chartClosedExterior c r
  · rw [surfaceReflect_on_closedExterior c hr G hxo,
      surfaceReflect_on_closedExterior c hr G hyo] at he
    exact hGi hxo hyo he
  · have hny := (hinner hy hyo).2
    rw [← he, surfaceReflect_on_closedExterior c hr G hxo] at hny
    exact (hny.not_ge (hGle hxo)).elim
  · have hnx := (hinner hx hxo).2
    rw [he, surfaceReflect_on_closedExterior c hr G hyo] at hnx
    exact (hnx.not_ge (hGle hyo)).elim
  · have hxc := (hinner hx hxo).1
    have hyc := (hinner hy hyo).1
    rw [surfaceReflect, if_pos hxc.1, surfaceReflect, if_pos hyc.1] at he
    exact c.injOn hxc.1 hyc.1 (hFi hxc.2 hyc.2 he)

end SidePairing
end CriticalFK.F01
