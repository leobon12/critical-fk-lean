import CriticalFK.S19DefsAnalysis
import CriticalFK.F14Words
import CriticalFK.F14Volume
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- L10.1, pp.172–173. The critical LFPP metric exponent is strictly above
one quarter. from: U10_1_coldboxes; X-DG-LFPP. -/
def L10_1 : Prop := ∀ ξ : Ioi (0 : ℝ),
  SupercriticalLQGUniqueness.IsLFPPExponent ξ 2 → (1 / 4 : ℝ) < ξ.val

/-- U10.1-coldboxes, p.173. The number of low heat boxes is o(1/epsilon)
in probability, with no independence assumption. The version is tied to the
pinned GFF by its actual heat test functions. from: X-Gaussian-heat. -/
def U10_1_coldboxes : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → LQGMetric.DistC),
    SupercriticalLQGUniqueness.IsNormalizedWholePlaneGFF h μ →
    ∀ X : ℝ → Ω → C(ℂ, ℝ), (∀ ε, Measurable (X ε)) →
    (∀ ε (hε : 0 < ε) z, ∀ᵐ ω ∂ μ,
      Tendsto (fun n => h ω (SupercriticalLQGUniqueness.positiveHeatTrunc
        ⟨ε ^ 2 / 2, div_pos (pow_pos hε 2) two_pos⟩ z n)) atTop (𝓝 (X ε ω z))) →
    ∀ t, Real.sqrt 2 < t → t < 2 → ∀ η > 0,
      Tendsto (fun ε => μ {ω | η < ε * coldCount ε t (X ε ω)}) (𝓝[>] 0) (𝓝 0)

/-- D10.2, p.173. Balanced exploration exists on actual disks with fair
directions, with the specified stopped word and recursion laws. Singleton
attachments retain their sites; F14 code weights are NOT substituted for maps.
from: L3_2, E3_3, L5_10, U10_2_clock. -/
def D10_2 : Prop := ∀ p : ℕ, ∃ R : DiskRealization p, RealizesBalancedDisk p R

/-- U10.2-clock, p.173. The fixed F14 clock agrees asymptotically with
(pi²/2)p/log p and always permits a first step before absorption.
from: L5_10, E5_1. -/
def U10_2_clock : Prop :=
  (∀ p : ℕ, 0 < segmentBudget p) ∧ segmentBudget 1 = 1 ∧
  Tendsto (fun p : ℕ => (segmentBudget p : ℝ) / timeUnit p) atTop (𝓝 1)

/-- L10.3, p.173. Every actual disk admits a finite exhaustive balanced
recursion and uniformly bounded Tutte transitions/access, including zero-volume
tree disks. from: D10_2, L3_2, E3_3, L5_14. -/
def L10_3 : Prop := ∃ J : ℕ, ∀ p, ∃ R : DiskRealization p,
  RealizesBalancedDisk p R ∧ ∀ᵐ x ∂ R.law,
    TutteAccess x.1 (R.recursion x) J

/-- U10.4-likelihood, pp.173–174. Exact endpoint likelihood on the full
ring-marked alphabet. Ties are included by the admissibility indicator rather
than lost multiplicity; large upward overshoots are allowed.
from: E5_1, L3_2; X-DSHPW. -/
def U10_4_likelihood : Prop :=
  (∀ p > 0, ∀ w : Word, wordMass p w =
    rawStoppedAtom p w * ENNReal.ofReal (S03.f (endPerimeter p w) / S03.f p)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ p ≥ 8, ∀ w : Word,
    IsSegment p (segmentBudget p) w → S03.f (endPerimeter p w) / S03.f p ≤ C

/-- L10.4, pp.173–174. Uniform stopped-word domination and the marked
product filling disintegration. The joint measure is the actual conditional
inverse-gluing law, whose existence on maps is part of the conclusion.
from: D10_2, L3_2, L5_10, U10_4_likelihood. -/
def L10_4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∃ p₀, ∀ p ≥ p₀, ∀ w,
    wordMass p w ≤ ENNReal.ofReal C * rawStoppedAtom p w) ∧
  (∀ p > 0, IsProbabilityMeasure (wordLaw p)) ∧
  (∀ p > 0, ∀ w, wordMass p w ≠ 0 →
    IsProbabilityMeasure (freshFillings (children p w))) ∧
  (∀ p > 0, ∃ R : DiskRealization p, RealizesBalancedDisk p R ∧
    ∀ w, ∀ A : Set FillingState, MeasurableSet A →
      R.law {x | (balancedSegment (R.code x)).word = w ∧ R.fillings x ∈ A} =
        wordMass p w * freshFillingState (children p w) A)

end CriticalFK.S19
