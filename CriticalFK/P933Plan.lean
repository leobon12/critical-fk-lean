import CriticalFK.P933Clock
import CriticalFK.P933Readout

/-! Four independent obligations below the capacity-to-quantum fork.
All probability statements are on the original input sample space. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933
open S07

/-- Identify the Q13_fork cut with the unique strict crossing and transport
its boundary label to the incoming-prime child chart. crossing_record (P933Cut)
already gives the negative raw/pinched record. Use fork_on_random_marks
(P474RandomFork), cutLabel_mem and crossing_unique (P933Core).
The witness records raw traces, not a length splice. -/
def Gap1 : Prop := S44.Q13_fork → S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t → Nonempty (ForkData z c a u w t)

/-- From an arbitrary capacity fork witness, match the positive cuts after
separation in the child chart and add their renormalized counts. Use the
positiveCount/quantumClock method in P474ClockPrefixes and the raw cut readers
of S05DefsRun. Treat the negative separating cut separately. The proven
lifetime_of_clocks (P933Clock) then handles finite and infinite durations. -/
def Gap2 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ForkClocks D

/-- Compare centered lengths on strict common prefixes of a capacity fork.
Use ClockPrefix on earlier endpoints only (P474ClockPrefixes), oriented cut
matching and increments_of_offspring (P474MatchedIncrements). Path recovery
is supplied by P5_3; prefix_of_ae (P933Core) extends this time-a.e. conclusion.
No proof of the cut-existence or tail-clock gaps is needed. -/
def Gap3 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ _D : ForkData z c a u w t,
          ∀ᵐ r : ℝ, 0 < r → r.toNNReal < t →
            (redirected z c a u w).2.val r.toNNReal - (redirected z c a u w).2.val 0 =
              (P474.inputPath c w).2.val r.toNNReal - (P474.inputPath c w).2.val 0

/-- In the given continuation chart, transform the inverse count clock and
transport the quantum boundary splits for a.e. positive elapsed time. Use
P474InversePrefixes as the inverse-clock model and P474PostSplits for split
readers. -/
def Gap4 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ForkClocks D → TailRaw D

theorem Gap7_plan (hf : S44.Q13_fork) (htr : S44.Q13_transport) (h : S44.P5_3)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) : P474.Gap7 := by
  intro z hz c a u hu huz
  filter_upwards [h1 hf htr h z hz c a u hu huz, h2 htr h z hz c a u hu huz,
    h3 htr h z hz c a u hu huz, h4 htr h z hz c a u hu huz]
    with w hdata hclock hpre hpost
  dsimp only
  intro t hj hlo hhi hfirst
  have hc : Crossing (P474.inputPath c w) a u t := ⟨hj, hlo, hhi, hfirst⟩
  obtain ⟨D⟩ := hdata t hc
  have H := hclock t hc D
  exact ⟨lifetime_of_clocks D H, prefix_of_ae (hpre t hc D),
    tail_of_raw D (hpost t hc D H)⟩

end CriticalFK.P933
