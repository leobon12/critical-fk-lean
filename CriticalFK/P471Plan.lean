import CriticalFK.P471Approach
import CriticalFK.P471Return
import CriticalFK.P471LocalLengths
import CriticalFK.P471Lifetime
import CriticalFK.P471PrefixGrowth
import CriticalFK.P471CriticalShorten
import CriticalFK.P471JumpStates

/-! Independent obligations for the unfinished parts of Q17.
The inputs of each obligation are explicit mathematical interfaces, never
another Gap constant. Thus their conditional proofs can be developed in parallel.
The approach and return statements already have proofs in the imported files.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44
open S07 hiding CriticalReadout_measurable

/-- The part of the good-label input needed at a separating negative jump. -/
def GoodComparisonSplit (z : ℝ × ℝ) : Prop :=
  (cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z ∧
  (∀ᵐ p ∂cutLaw z, let b := cutReadout 2 p
    CornerRegular (branchPath b) ∧ Polarity (branchPath b) ∧
      MatchedJumps b ∧ IntrinsicClock (branchPath b)) ∧
  MarkedPastLaw (cutLaw z) (cutReadout 2)

/-- A geometric comparison at separation. Read the nearby branch just after
the separating jump, and the prescribed branch just before it. The second
bound avoids assuming endpoint regularity of the prescribed branch. -/
def SeparationApproximation : Prop :=
  ∀ s u : ℝ, 0 < s → u ∈ Ioo (0 : ℝ) 1 → ∀ c : ℝ,
    ∃ v : ℕ → ℝ, LabelSequence (Measure.dirac (s, u, v)) ∧
      (∀ n, u < v n ∧ GoodComparisonSplit (s * v n, s * (1 - v n))) ∧
      ∀ᵐ w ∂(K 2 s).prod (levelLaw c), ∀ n,
        let p := labelSample c u w
        let b := branchPath (cutReadout 2 (labelSample c (v n) w))
        ∃ t r : ℝ≥0, r < t ∧ (r : ℝ≥0∞) < duration 2 p.1 p.2 ∧
          (t : ℝ≥0∞) < b.1 ∧
          min (b.2.val t).1 (b.2.val t).2 ≤ s * (v n - u) ∧
          ‖completedLengths p r‖ ≤ ‖b.2.val t‖ + ‖Function.leftLim b.2.val t‖ +
            2 * s * (v n - u)

/-- A small coordinate followed by appreciable remaining time or size.
Left limits are included: a large last negative jump must also be excluded.
Measures below are outer measures of these sets; no Borel assertion is hidden. -/
def cornerTailBad (ε δ : ℝ) : Set CornerPath :=
  {b | ∃ t : ℝ≥0, min (b.2.val t).1 (b.2.val t).2 ≤ δ ∧
    ((t : ℝ≥0∞) + ENNReal.ofReal ε < b.1 ∨
      ∃ r : ℝ≥0, t ≤ r ∧
        (ε < ‖b.2.val r‖ ∨ ε < ‖Function.leftLim b.2.val r‖))}

/-- Uniform terminal control along converging positive starting splits. -/
def CornerTailControl : Prop :=
  ∀ z : ℝ × ℝ, z ∈ F04.positiveQuadrant →
  ∀ zn : ℕ → ℝ × ℝ, (∀ n, zn n ∈ F04.positiveQuadrant) →
    Tendsto zn atTop (𝓝 z) →
  ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => cornerLaw (zn n) (cornerTailBad ε (δ n))) atTop (𝓝 0)

/-- Endpoint statement on the standard Borel disk/field sample space.
It concerns the completed lengths (`P471Version`: the right continuous path which has the
raw splits at almost every time), so it cannot be satisfied merely by
the fallback zero lengthReadout. -/
def CompletedEndpoint : Prop :=
  ∀ s u : ℝ, 0 < s → u ∈ Ioo (0 : ℝ) 1 → ∀ c : ℝ,
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      0 < duration 2 p.1 p.2 ∧ duration 2 p.1 p.2 < ⊤ ∧
        Tendsto (completedLengths p)
          (𝓝[<] (duration 2 p.1 p.2).toNNReal) (𝓝 0)

def AllLengthLaws : Prop := ∀ z ∈ F04.positiveQuadrant,
  (cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z

/-- Separate the nearby target by Q13_fork; after that negative cut the old
arc has length at most s*(v-u). Just before it, completed lengths agree up
to the label shift; approximate the left limit. Use critical_side_after
(P471CriticalShorten), ae_post_regular_all_jumps (P471JumpStates),
fixed_clock_nonterminal (P471PrefixGrowth), P114.swallow_last (P114Flow).
The strict preterminal conditions exclude killed-path junk. -/
def Gap1 : Prop :=
  CritMap_exists → CriticalReadout_measurable → Q13_transport → Q13_dense →
    Q13_fork → Q15_path → Q14_times → Q17_approach → SeparationApproximation

/-- Prove the terminal tightness estimate for the corner transform itself.
Use P149.L5_1_of (P149CornerLaw), F04.corner_lifetime_for_raw
(F04CornerLifetime), the surviving-prefix density (F04PathDefinitions),
and tendsto_lintegral_of_dominated_convergence' (Mathlib, Lebesgue/
DominatedConvergence). Localize away from the axes, then exhaust; include
left limits to exclude a large final jump. No geometry input. -/
def Gap2 : Prop := CornerTailControl

/-- Combine the two quantitative interfaces by a summable subsequence.
The separation bounds give small prescribed lengths at preterminal times;
terminal tightness controls everything afterwards, using fixed_local_shift
(P471FixedShift). Use fixed_lifetime_finite (P471Lifetime),
fixed_clock_nonterminal (P471PrefixGrowth), and Borel--Cantelli on the
disk/field source, not on geometry records. -/
def Gap3 : Prop :=
  SeparationApproximation → CornerTailControl → CritMap_exists →
    CriticalReadout_measurable → Q13_transport → Q13_dense → Q15_path →
    Q17_approach → CompletedEndpoint

/-- Remove the cadlag guard with cadlag_killed_of_extensions
(P471LocalLengths), then transfer local positivity, left positivity and
polarity using fixed_local_shift (P471FixedShift) and the tail estimate.
Use P149.cornerRegular_of_local (P149CornerLaw); for mixtures use the
standard Borel field source (P471MixSource) and P155.push (P155Push).
Endpoint links must be treated using the zero limit. -/
def Gap4 : Prop :=
  CompletedEndpoint → CornerTailControl → CritMap_exists →
    CriticalReadout_measurable → Q13_transport → Q13_dense → Q15_path →
    Q17_approach →
    ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ,
      CornerRegular (branchPath (cutReadout 2 p)) ∧
        Polarity (branchPath (cutReadout 2 p))

/-- Transfer jump matching and threshold counts on each surviving compact
interval: the constant shifts cancel in jumps. Use CommonPrefix.raw_positive
(P471PrefixClock), CommonPrefix.complete (P471PrefixInverse),
fixed_local_shift (P471FixedShift), and the cadlag guard lemma
(P471LocalLengths). Patch countably many horizons, then P155.push for
arbitrary mixtures; no endpoint jump survives the zero limit. -/
def Gap5 : Prop :=
  CompletedEndpoint → CritMap_exists → CriticalReadout_measurable →
    Q13_transport → Q13_dense → Q15_path → Q17_approach →
    ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ,
      MatchedJumps (cutReadout 2 p) ∧
        IntrinsicClock (branchPath (cutReadout 2 p))

/-- Identify the entire killed length law from finite coordinate tests,
including lifetime. Use fixed_local_shift (P471FixedShift),
fixed_sample_map (P471FixedSample), the supplied tail estimate and Q17_clock
to pass through the endpoint. Continuity of surviving densities follows
from F04.IsCornerTransform (F04PathDefinitions); finish with measure
extensionality on the cadlag coordinate sigma algebra. -/
def Gap6 : Prop :=
  CornerTailControl → CritMap_exists → CriticalReadout_measurable →
    Q13_transport → Q13_dense → Q15_path → Q17_approach → Q17_clock →
    AllLengthLaws

/-- Transfer the once-marked jump factorization. Start with finitely many
separated jumps and cylinder tests before death; CommonPrefix.raw
(P471PrefixClock) identifies the cut disks, and fixed_local_shift
(P471FixedShift) preserves their jump sizes. Use RootInvariant to remove
root changes, then a monotone class for measurable selectors and whole-path
events in FullMarkedLaw (S07DefsCanonical). -/
def Gap7 : Prop :=
  AllLengthLaws → CritMap_exists → CriticalReadout_measurable →
    Q13_transport → Q13_dense → Q15_path → Q15_marked →
    Q17_approach → Q17_clock →
    ∀ z ∈ F04.positiveQuadrant, FullMarkedLaw (cutLaw z) (cutReadout 2)

/-- Transfer the twice-marked remaining-disk factorization, first for
deterministic times and cylinder pasts, then selected stopping jumps.
Use CommonPrefix.completed_disk (P471PrefixInverse), fixed_local_shift
(P471FixedShift), P101.measurable_J (P101DiskLaw), and the stopping-time
method of P104.stopping_core (P104Main). Approximate continuous canonical disk tests
before the monotone class; arbitrary measurable tests need not be continuous.
Work on samples for random post states. -/
def Gap8 : Prop :=
  AllLengthLaws → CritMap_exists → CriticalReadout_measurable →
    Q13_transport → Q13_dense → Q15_path → Q14_times →
    Q17_approach → Q17_clock →
    ∀ z ∈ F04.positiveQuadrant, MarkedPastLaw (cutLaw z) (cutReadout 2)

theorem Q17_clock_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5)
    (hcrit : S44.CritMap_exists) (hreadout : S44.CriticalReadout_measurable)
    (htransport : S44.Q13_transport) (hdense : S44.Q13_dense)
    (hfork : S44.Q13_fork) (hpath : S44.Q15_path) (hpast : S44.Q14_times)
    (happroach : S44.Q17_approach) : S44.Q17_clock := by
  have hsep := h1 hcrit hreadout htransport hdense hfork hpath hpast happroach
  have hend := h3 hsep h2 hcrit hreadout htransport hdense hpath happroach
  intro ρ hρ
  filter_upwards [h4 hend h2 hcrit hreadout htransport hdense hpath happroach ρ hρ,
    h5 hend hcrit hreadout htransport hdense hpath happroach ρ hρ] with p hr hj
  exact ⟨hr.1, hr.2, hj.1, hj.2⟩

theorem Q17_law_plan (h2 : Gap2) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hcrit : S44.CritMap_exists) (hreadout : S44.CriticalReadout_measurable)
    (htransport : S44.Q13_transport) (hdense : S44.Q13_dense)
    (hpath : S44.Q15_path) (hmarked : S44.Q15_marked) (hpast : S44.Q14_times)
    (happroach : S44.Q17_approach) (hclock : S44.Q17_clock) : S44.Q17_law := by
  have hlength := h6 h2 hcrit hreadout htransport hdense hpath happroach hclock
  intro z hz
  exact ⟨cutLaw_probability hz, hlength z hz, cutLaw_parent z,
    h7 hlength hcrit hreadout htransport hdense hpath hmarked happroach hclock z hz,
    h8 hlength hcrit hreadout htransport hdense hpath hpast happroach hclock z hz⟩

#print axioms Q17_clock_plan
#print axioms Q17_law_plan

end CriticalFK.P471
