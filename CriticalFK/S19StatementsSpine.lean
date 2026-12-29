import CriticalFK.S19StatementsAnalytic2

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- U10.6-firsthit, p.175. ANY first-crossing branch is controlled by
its stopping-line volume; no monotonicity of V is asserted.
from: U10_5_kernel, U10_5_volume. -/
def U10_6_firsthit : Prop := ∀ (p : ℕ), 0 < p → ∀ P ≥ (p : ℝ),
  (∫⁻ t, weightedLine meanVolume t (FirstCrossing P t) ∂ treeLaw p) ≤ meanVolume p ∧
  treeLaw p {t | ∃ a, FirstCrossing P t a} ≤
    meanVolume p / (⨅ q : {q : ℕ // P < (q : ℝ)}, meanVolume q.val)

/-- U10.6-tilt, p.175. GENERAL killed kernel lemma. The overshoot
coefficient C0 is chosen BEFORE theta. Direct killing at every bounded state
is in the generic kernel contract; no FK theorem is a hypothesis.
from: L10_5 (for specialization); Taylor/optional-stopping estimates. -/
def U10_6_tilt : Prop := ∀ Q : ℕ → ℕ → ℝ≥0∞, LogKernelContract Q →
  ∃ θ₀ C₀ c₀ : ℝ, 0 < θ₀ ∧ 0 < C₀ ∧ 0 < c₀ ∧
  ∀ θ ∈ Ioo 0 θ₀, ∃ p₀ : ℕ, ∃ c C lam r : ℝ,
    0 < c ∧ 0 < C ∧ 0 < lam ∧ r < 1 ∧
    (∀ p ≥ p₀, 1 < tiltNormalizer Q θ p ∧
      c₀ * θ ≤ logMoment (tiltedKernel Q θ) p 1 ∧
      (∑' q : ℕ+, tiltedKernel Q θ p q *
        ENNReal.ofReal (Real.exp (-lam * Real.log ((q : ℝ) / p)))) ≤ ENNReal.ofReal r) ∧
    (∀ P ≥ 1, ∀ k p, InPerimeterBand P k p →
      ENNReal.ofReal (c * Real.exp (-C₀ * θ * k)) ≤
      spineLaw (upperTransition Q P) p
        {x | ∃ j ≤ ⌈C * (k + 1 : ℝ)⌉₊, x j = 0})

/-- U10.6-visittail, p.176. Safe shifted block tail, including the
initial state and m=0,1. No independent-increment claim is made.
from: U10_6_tilt, U10_5_kernel. -/
def U10_6_visittail : Prop := ∀ Q : ℕ → ℕ → ℝ≥0∞, LogKernelContract Q →
  ∃ θ₀ C₀ : ℝ, 0 < θ₀ ∧ 0 < C₀ ∧ ∀ θ ∈ Ioo 0 θ₀,
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ≥ 1, ∀ k : ℕ,
      ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ c * Real.exp (-C₀ * θ * k) ≤ q ∧
      ∀ p : ℕ, 0 < p → (p : ℝ) ≤ P → ∀ m : ℕ,
        spineLaw (upperTransition Q P) p {x | (m : ℝ≥0∞) ≤ spineVisits P k x} ≤
          ENNReal.ofReal ((1 - q) ^ ((m - 1) / max 1 ⌈C * (k + 1 : ℝ)⌉₊))

/-- U10.6-manytoone, p.176. Exact weighted occupation and first-mth-visit
stopping-line identities for the killed upper-stopped spine.
from: U10_5_kernel, U10_5_volume. -/
def U10_6_manytoone : Prop := ∀ (p : ℕ), 0 < p → ∀ P ≥ (p : ℝ), ∀ k : ℕ,
  (∫⁻ t, weightedOccupation P k t / meanVolume p ∂ treeLaw p) =
    ∫⁻ x, spineVisits P k x ∂ spineLaw (upperTransition K P) p ∧
  ∀ m > 0,
    (∫⁻ t, weightedLine meanVolume t (FirstBandVisit P k m t) / meanVolume p ∂ treeLaw p) =
      spineLaw (upperTransition K P) p {x | (m : ℝ≥0∞) ≤ spineVisits P k x}

def CrossingTight : Prop := ∀ a b : ℝ, 0 < a → a ≤ b → ∀ η > 0,
  ∃ C₀ > b, ∀ C ≥ C₀, ∀ᶠ n in atTop, ∀ p,
    PerimeterWindow a b n p →
      treeLaw p {t | ∃ address, FirstCrossing (C * S03.B n) t address} ≤ ENNReal.ofReal η

def ExpectedBandCounts : Prop := ∀ a b C : ℝ, 0 < a → a ≤ b → b < C →
  ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ A > 0, ∀ᶠ n in atTop, ∀ p,
    PerimeterWindow a b n p → ∀ k,
      (∫⁻ t, bandCount (C * S03.B n) k t ∂ treeLaw p) ≤
        ENNReal.ofReal (A * Real.exp ((2 + δ) * k))

def SimultaneousAncestry : Prop := ∀ a b C : ℝ, 0 < a → a ≤ b → b < C →
  ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ η > 0, ∃ A > 0, ∀ᶠ n in atTop, ∀ p,
    PerimeterWindow a b n p →
      treeLaw p {t | ∃ (address : List ℕ) (k : ℕ), BeforeCrossing (C * S03.B n) t address ∧
        A * Real.exp (δ * k) < bandVisits (C * S03.B n) k t address} ≤ ENNReal.ofReal η

/-- P10.6, pp.175–176. Expected counts and EVERY ancestry line, with
all constants fixed before n, the disk and the line are inspected.
from: L10_5, U10_6_firsthit, U10_6_tilt, U10_6_visittail, U10_6_manytoone. -/
def P10_6 : Prop := CrossingTight ∧ ExpectedBandCounts ∧ SimultaneousAncestry

end CriticalFK.S19
