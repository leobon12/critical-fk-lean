import CriticalFK.P471PrefixInverse
import CriticalFK.P471ClockContinuous

/-! Continuity and inversion transfer through finite common prefixes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05

theorem continuous_of_prefixes {f : ℝ≥0 → ℝ}
    (h : ∀ S : ℝ≥0, ∃ g : ℝ≥0 → ℝ, Continuous g ∧ EqOn f g (Icc 0 S)) :
    Continuous f := by
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨g, hg, he⟩ := h (s + 1)
  apply hg.continuousAt.congr
  filter_upwards [eventually_lt_nhds (lt_add_one s)] with t ht
  exact (he ⟨zero_le, ht.le⟩).symm

theorem CommonPrefix.continuous_clock
    {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}
    (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hc : Continuous (quantumClock 2 d' g')) :
    ContinuousOn (quantumClock 2 d g) (Icc 0 S) := by
  exact (hc.comp_continuousOn H.cont).congr fun r hr => hclock r hr.2

theorem clock_continuous_of_prefixes {d : MarkedD} {g : Geometry}
    (h : ∀ S, ∃ (d' : MarkedD) (g' : Geometry) (H : CommonPrefix d d' g g' S),
      Continuous (quantumClock 2 d' g') ∧
      ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r)) :
    Continuous (quantumClock 2 d g) := by
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨d', g', H, hc, he⟩ := h (s + 1)
  apply (H.continuous_clock he hc s ⟨zero_le, (lt_add_one s).le⟩).continuousAt
  filter_upwards [eventually_lt_nhds (lt_add_one s)] with t ht
  exact ⟨zero_le, ht.le⟩

theorem completeAt_lt_of_continuous {d : MarkedD} {g : Geometry}
    (hc : Continuous (quantumClock 2 d g)) {t S : ℝ≥0}
    (ht : (t : ℝ) < quantumClock 2 d g S) (hS : 0 < S) :
    completeAt 2 d g t < S := by
  have hn : ∀ᶠ r in 𝓝[<] S, (t : ℝ) < quantumClock 2 d g r :=
    (hc.continuousAt.eventually (eventually_gt_nhds ht)).filter_mono nhdsWithin_le_nhds
  have : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS⟩
  obtain ⟨r, hr, hrS⟩ := (hn.and self_mem_nhdsWithin).exists
  exact (csInf_le (OrderBot.bddBelow {r : ℝ≥0 | (t : ℝ) < quantumClock 2 d g r}) hr).trans_lt hrS

#print axioms clock_continuous_of_prefixes
#print axioms completeAt_lt_of_continuous
end CriticalFK.P471
