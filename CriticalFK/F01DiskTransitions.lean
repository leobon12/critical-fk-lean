import CriticalFK.F01DiskExhaustion

/-! Transition maps and a common derivative normalization for nested disk charts. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing.DiskExhaustion
variable {n : ℕ} {P : SidePairing n} {q : P.Space} {U : Set P.Space}
  (E : P.DiskExhaustion q U)

def transition (k m : ℕ) (z : ℂ) : ℂ := E.chart m ((E.chart k).symm z)

theorem target_mem (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ∈ (E.chart k).target := by
  rwa [E.target]

theorem symm_zero (k : ℕ) : (E.chart k).symm 0 = q := by
  rw [← E.base_zero k, (E.chart k).left_inv (E.base_mem k)]

theorem transition_zero (k m : ℕ) : E.transition k m 0 = 0 := by
  rw [transition, E.symm_zero, E.base_zero]

theorem transition_differentiable (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    DifferentiableOn ℂ (E.transition k m) (ball 0 1) := by
  apply (P.holomorphicChart_compatible S (E.chart k) (E.chart m) (E.holomorphic k) (E.holomorphic m)).mono
  intro z hz
  have hzt := E.target_mem k hz
  exact ⟨hzt, E.source_mono hkm ((E.chart k).map_target hzt)⟩

theorem transition_injOn {k m : ℕ} (hkm : k ≤ m) : InjOn (E.transition k m) (ball 0 1) := by
  intro z hz w hw he
  have hzt := E.target_mem k hz
  have hwt := E.target_mem k hw
  exact (E.chart k).symm.injOn hzt hwt ((E.chart m).injOn
    (E.source_mono hkm ((E.chart k).map_target hzt))
    (E.source_mono hkm ((E.chart k).map_target hwt)) he)

theorem transition_mapsTo {k m : ℕ} (hkm : k ≤ m) :
    MapsTo (E.transition k m) (ball 0 1) (ball 0 1) := by
  intro z hz
  have hx := (E.chart m).map_source (E.source_mono hkm ((E.chart k).map_target (E.target_mem k hz)))
  rwa [E.target m] at hx

theorem transition_deriv_ne_zero (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    deriv (E.transition k m) 0 ≠ 0 :=
  IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_ball
    (E.transition_differentiable S hkm) (E.transition_injOn hkm) (mem_ball_self one_pos)

theorem transition_comp {i j k : ℕ} (hij : i ≤ j) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    E.transition i k z = E.transition j k (E.transition i j z) := by
  simp only [transition]
  rw [(E.chart j).left_inv (E.source_mono hij ((E.chart i).map_target (E.target_mem i hz)))]

def coefficient (m : ℕ) : ℂ := deriv (E.transition 0 m) 0

theorem coefficient_ne_zero (S : P.Space ≃ₜ Sph) (m : ℕ) : E.coefficient m ≠ 0 :=
  E.transition_deriv_ne_zero S (Nat.zero_le m)

theorem coefficient_chain (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    E.coefficient m = deriv (E.transition k m) 0 * E.coefficient k := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have h₁ := (E.transition_differentiable S (Nat.zero_le k)).differentiableAt (isOpen_ball.mem_nhds h0)
  have h₂ := (E.transition_differentiable S hkm).differentiableAt (isOpen_ball.mem_nhds h0)
  have h₂' : HasDerivAt (E.transition k m) (deriv (E.transition k m) 0) (E.transition 0 k 0) := by
    rw [E.transition_zero]
    exact h₂.hasDerivAt
  have hcomp := h₂'.comp 0 h₁.hasDerivAt
  have he : E.transition 0 m =ᶠ[𝓝 0] fun z => E.transition k m (E.transition 0 k z) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact E.transition_comp (Nat.zero_le k) hz
  exact (hcomp.congr_of_eventuallyEq he).deriv

def normalized (m : ℕ) (x : P.Space) : ℂ := E.chart m x / E.coefficient m

def normalizedTransition (k m : ℕ) (z : ℂ) : ℂ := E.normalized m ((E.chart k).symm z)

theorem normalizedTransition_eq (k m : ℕ) (z : ℂ) :
    E.normalizedTransition k m z = E.transition k m z / E.coefficient m := rfl

theorem normalizedTransition_zero (k m : ℕ) : E.normalizedTransition k m 0 = 0 := by
  rw [E.normalizedTransition_eq, E.transition_zero, zero_div]

theorem normalizedTransition_differentiable (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    DifferentiableOn ℂ (E.normalizedTransition k m) (ball 0 1) :=
  (E.transition_differentiable S hkm).div_const _

theorem normalizedTransition_injOn (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    InjOn (E.normalizedTransition k m) (ball 0 1) := by
  intro z hz w hw he
  exact E.transition_injOn hkm hz hw ((div_left_injective₀ (E.coefficient_ne_zero S m)) he)

theorem normalizedTransition_hasDerivAt (S : P.Space ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    HasDerivAt (E.normalizedTransition k m) (E.coefficient k)⁻¹ 0 := by
  have hd := ((E.transition_differentiable S hkm).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.div_const (E.coefficient m)
  have he : deriv (E.transition k m) 0 / E.coefficient m = (E.coefficient k)⁻¹ := by
    rw [E.coefficient_chain S hkm]
    field_simp [E.transition_deriv_ne_zero S hkm, E.coefficient_ne_zero S k]
  rw [he] at hd
  exact hd

end CriticalFK.F01.SidePairing.DiskExhaustion
