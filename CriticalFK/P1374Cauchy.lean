import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! P1374: a criterion for sets which are close to each other, by subsequences of points. -/
open Set Filter Topology
namespace CriticalFK.P1374

/-- Sets are Cauchy if points of a subsequence are near a fixed point which is near all later sets. -/
theorem cauchy_of {S : Type*} [PseudoMetricSpace S] {D : ℕ → Set S}
    (h : ∀ ε : ℝ, 0 < ε → ∀ (V : Ultrafilter ℕ) (J : ℕ → ℕ), Tendsto J V atTop → ∀ z : ℕ → S,
      (∀ᶠ N in (V : Filter ℕ), z N ∈ D (J N)) → ∃ w, (∀ᶠ N in (V : Filter ℕ), dist (z N) w < ε) ∧
        ∀ᶠ j in atTop, ∃ z' ∈ D j, dist z' w < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, (∀ z ∈ D j, ∃ w ∈ D k, dist z w < ε) ∧ (∀ w ∈ D k, ∃ z ∈ D j, dist z w < ε) := by
  have key : ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ z ∈ D j, ∃ w ∈ D k, dist z w < ε := by
    by_contra hc
    push Not at hc
    choose J hJ K hK z hz hd using hc
    let V : Ultrafilter ℕ := Ultrafilter.of atTop
    have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
    have hK' : Tendsto K V atTop := (tendsto_atTop_mono hK tendsto_id).mono_left hV
    obtain ⟨w, h1, h2⟩ := h (ε / 2) (half_pos hε) V J hJ' z (Eventually.of_forall hz)
    obtain ⟨N, h3, z', h4, h5⟩ := (h1.and (hK'.eventually h2)).exists
    have := hd N z' h4
    have := dist_triangle_right (z N) z' w
    linarith
  obtain ⟨N, hN⟩ := key
  refine ⟨N, fun j hj k hk => ⟨hN j hj k hk, fun w hw => ?_⟩⟩
  obtain ⟨z, h1, h2⟩ := hN k hk j hj w hw
  exact ⟨z, h1, by rwa [dist_comm]⟩

end CriticalFK.P1374
#print axioms CriticalFK.P1374.cauchy_of
