import CriticalFK.P474ClockPrefixes
import Mathlib.Topology.Order.Monotone

/-! Inverse clocks and quantum-time traces inside a common geometric prefix. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

/-- Cutting off a set above one of its members does not change its infimum. -/
theorem inf_prefix {A : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ A) :
    sInf A = sInf (A ∩ Icc 0 s) := by
  have hb : (A ∩ Icc 0 s).Nonempty := ⟨s, hs, zero_le, le_rfl⟩
  apply le_antisymm
  · exact le_csInf hb fun r hr => csInf_le (OrderBot.bddBelow A) hr.1
  · apply le_csInf ⟨s, hs⟩
    intro r hr
    by_cases hrs : r ≤ s
    · exact csInf_le (OrderBot.bddBelow _) ⟨hr, zero_le, hrs⟩
    · exact (csInf_le (OrderBot.bddBelow _) (show s ∈ A ∩ Icc 0 s from
        ⟨hs, zero_le, le_rfl⟩)).trans (le_of_not_ge hrs)

/-- Only a prefix reaching beyond the requested level is needed for inverse clocks. -/
theorem inverse_prefix {q q' : ℝ≥0 → ℝ} {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0) (he : ∀ r ≤ s, q r = q' (φ r))
    {t : ℝ} (ht : t < q s) :
    φ (sInf {r | t < q r}) = sInf {r | t < q' r} := by
  let A : Set ℝ≥0 := {r | t < q r} ∩ Icc 0 s
  let B : Set ℝ≥0 := {r | t < q' r} ∩ Icc 0 (φ s)
  have hA : A.Nonempty := ⟨s, ht, zero_le, le_rfl⟩
  have hB : t < q' (φ s) := by rwa [← he s le_rfl]
  have es : φ '' A = B := by
    ext r
    constructor
    · rintro ⟨u, ⟨hu, huI⟩, rfl⟩
      exact ⟨by change t < q' (φ u); rwa [← he u huI.2], zero_le,
        hm.monotoneOn huI ⟨zero_le, le_rfl⟩ huI.2⟩
    · rintro ⟨hr, hrI⟩
      have hr' : r ∈ φ '' Icc 0 s := by
        rw [prefix_image hc hm h0 le_rfl]
        exact hrI
      obtain ⟨u, hu, rfl⟩ := hr'
      exact ⟨u, ⟨by change t < q u; rwa [he u hu.2], hu⟩, rfl⟩
  rw [inf_prefix (A := {r | t < q r}) ht,
    inf_prefix (A := {r | t < q' r}) hB]
  change φ (sInf A) = sInf B
  rw [← es]
  have hInf : sInf A ∈ Icc 0 s :=
    ⟨zero_le, csInf_le (OrderBot.bddBelow _) ⟨ht, zero_le, le_rfl⟩⟩
  exact MonotoneOn.map_csInf_of_continuousWithinAt
    ((hc _ hInf).mono inter_subset_right)
    (hm.monotoneOn.mono inter_subset_right) hA (OrderBot.bddBelow _)

namespace ClockPrefix
variable {d e : S05.MarkedD} {g h : S05.Geometry}
  {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (H : ClockPrefix d e g h s φ)
include H

theorem clocks (γ : ℝ) {r : ℝ≥0} (hr : r ≤ s) :
    S05.quantumClock γ d g r = S05.quantumClock γ e h (φ r) :=
  (H.restrict hr).quantumClock γ

theorem complete (γ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < S05.quantumClock γ d g s) :
    φ (S05.completeAt γ d g t) = S05.completeAt γ e h t :=
  inverse_prefix H.cont H.mono H.zero (fun _ hr => H.clocks γ hr) ht

theorem complete_le (γ : ℝ) {t : ℝ≥0}
    (ht : (t : ℝ) < S05.quantumClock γ d g s) : S05.completeAt γ d g t ≤ s :=
  csInf_le (OrderBot.bddBelow _) ht

theorem trunk (γ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < S05.quantumClock γ d g s) :
    (S05.run γ d g).geometry.trunk t = (S05.run γ e h).geometry.trunk t := by
  change S05.parentTrace d g (S05.completeAt γ d g t) =
    S05.parentTrace e h (S05.completeAt γ e h t)
  rw [← H.complete γ ht]
  exact (H.trace _ (H.complete_le γ ht)).symm

theorem target_complete (γ : ℝ) {t : ℝ≥0}
    (ht : (t : ℝ) < S05.quantumClock γ d g s) :
    S05.targetComponent d g (S05.completeAt γ d g t) =
      S05.targetComponent e h (S05.completeAt γ e h t) := by
  rw [← H.complete γ ht]
  exact H.target _ (H.complete_le γ ht)

end ClockPrefix
end CriticalFK.P474
