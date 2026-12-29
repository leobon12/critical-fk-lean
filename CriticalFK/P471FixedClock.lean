import CriticalFK.P471FixedSample
import CriticalFK.P471PrefixContinuity
import CriticalFK.P471Late

/-! Continuity and monotonicity of the clock at a prescribed target. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

theorem fixed_clock_regular (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      Continuous (quantumClock 2 p.1 p.2) ∧ Monotone (quantumClock 2 p.1 p.2) ∧
      ∀ r, 0 ≤ quantumClock 2 p.1 p.2 r := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := by
    have h := hv.2
    rw [ae_dirac_eq] at h
    exact fun n => ⟨(h.2.2.2.1 n).1, (h.2.2.2.1 n).2.1⟩
  have hreg : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c (v n) w
      Continuous (quantumClock 2 p.1 p.2) ∧ Monotone (quantumClock 2 p.1 p.2) ∧
      ∀ r, 0 ≤ quantumClock 2 p.1 p.2 r := by
    intro n
    have hz : (s * v n, s * (1 - v n)) ∈ F04.positiveQuadrant :=
      ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
    apply fixed_sample_ae htransport hs (hvs n) c (R := fun p =>
      Continuous (quantumClock 2 p.1 p.2) ∧ Monotone (quantumClock 2 p.1 p.2) ∧
        ∀ r, 0 ≤ quantumClock 2 p.1 p.2 r)
    filter_upwards [(hgood n).2.2, cutLaw_late hcrit hdense hz] with p hp hL
    exact ⟨clock_continuous hp.2.2.1 hp.2.2.2 hL,
      (dyadicKey_of hp.2.2.1 hp.2.2.2 hL).monotone hp.2.2.1 hL,
      (dyadicKey_of hp.2.2.1 hp.2.2.2 hL).nonneg⟩
  filter_upwards [fixed_sequence_clock happroach htransport hv c,
    ae_all_iff.2 hreg] with w hprefix hreg
  change ∀ S, ∀ᶠ n in atTop, ∃ H : CommonPrefix
    (labelSample c u w).1 (labelSample c (v n) w).1
    (labelSample c u w).2 (labelSample c (v n) w).2 S,
    ∀ r ≤ S, quantumClock 2 (labelSample c u w).1 (labelSample c u w).2 r =
      quantumClock 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2 (H.time r)
    at hprefix
  refine ⟨clock_continuous_of_prefixes (fun S => ?_), ?_, ?_⟩
  · obtain ⟨n, H, he⟩ := (hprefix S).exists
    exact ⟨_, _, H, (hreg n).1, he⟩
  · intro r t hrt
    obtain ⟨n, H, he⟩ := (hprefix t).exists
    rw [he r hrt, he t le_rfl]
    exact (hreg n).2.1 (H.mono.monotoneOn ⟨zero_le, hrt⟩ ⟨zero_le, le_rfl⟩ hrt)
  · intro r
    obtain ⟨n, H, he⟩ := (hprefix r).exists
    rw [he r le_rfl]
    exact (hreg n).2.2 _

#print axioms fixed_clock_regular
end CriticalFK.P471
