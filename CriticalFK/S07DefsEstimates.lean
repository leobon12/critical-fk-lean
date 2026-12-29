import CriticalFK.S07DefsConvergence

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Total continuous-map adapter. Correctness is an explicit estimate clause. -/
def closureMap (f : ℂ → ℂ) : ClosureMap :=
  if h : Continuous (fun z : ClosedDisk => f z.val) then ⟨_, h⟩ else 0

/-- Uniform estimates along a sequence `(γ n, starts n)` of subcritical cuts; every
event is an event of the sample. -/
def ClosureTightness (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) : Prop :=
  ∀ H : ℝ≥0, ∀ ε M δ η : ℝ, 0 < ε → ε < M → 0 < δ → 0 < η →
    ∃ C : Set ClosureMap, IsCompact C ∧ ∀ᶠ n in atTop,
      cutSampleLaw (γ n) (starts n) {p | let b := cutReadout (γ n) p
        compactWindow b H ε M ∧
        ((∃ j c, b.exploration.offspring j = some c ∧ c.time ≤ H ∧ δ < c.perimeter ∧
          (¬ Continuous (fun z : ClosedDisk => c.chart z.val) ∨ closureMap c.chart ∉ C)) ∨
        (∃ post, b.exploration.remaining H = some post ∧
          (¬ Continuous (fun z : ClosedDisk => post.chart z.val) ∨ closureMap post.chart ∉ C)) ∨
        (∃ j c post, b.exploration.offspring j = some c ∧ c.time ≤ H ∧ δ < c.perimeter ∧
          b.exploration.remaining c.time = some post ∧
          (¬ Continuous (fun z : ClosedDisk => post.chart z.val) ∨ closureMap post.chart ∉ C)))} <
        ENNReal.ofReal η

def SmallChildren (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) : Prop :=
  ∀ H : ℝ≥0, ∀ ε M a η : ℝ, 0 < ε → ε < M → 0 < a → 0 < η →
    ∃ δ > 0, ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ → ∀ᶠ n in atTop,
      cutSampleLaw (γ n) (starts n) {p | let b := cutReadout (γ n) p
        compactWindow b H ε M ∧ ∃ j c,
        b.exploration.offspring j = some c ∧ c.time ≤ H ∧ c.perimeter ≤ δ' ∧
        ENNReal.ofReal a < childDiameter c} < ENNReal.ofReal η

/-- The selected tiny-S test depends on the requested accuracy. This order
excludes a fictitious fixed compact set uniformly away from the corner. -/
def TerminalShrink (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ a η : ℝ, 0 < a → 0 < η → ∃ δ > 0, ∃ q : JumpTest,
    AdmissibleTest q ∧
    cornerLaw z {v | selectedStop q v < v.1 ∧
      perimeter v (selectedStop q v).toNNReal < δ} > 1 - ENNReal.ofReal η ∧
    ∀ᶠ n in atTop, cutSampleLaw (γ n) (starts n) {p | let b := cutReadout (γ n) p
      selectedStop q (branchPath b) < (branchPath b).1 ∧
      postDiameter b (selectedStop q (branchPath b)).toNNReal ≤ ENNReal.ofReal a ∧
      ∃ c, b.exploration.remaining (selectedStop q (branchPath b)).toNNReal = some c ∧
        b.parent.target ∈ closure (c.chart '' IGBlueprint.D)} > 1 - ENNReal.ofReal η

def TrunkOscillation (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) : Prop :=
  ∀ H : ℝ≥0, ∀ ε M a η : ℝ, 0 < ε → ε < M → 0 < a → 0 < η →
    ∃ δ > 0, ∀ᶠ n in atTop,
      cutSampleLaw (γ n) (starts n) {p | let b := cutReadout (γ n) p
        compactWindow b H ε M ∧ ∃ s t : ℝ≥0,
        s ≤ H ∧ t ≤ H ∧ |(s : ℝ) - t| < δ ∧
        a < dist (b.exploration.geometry.trunk s) (b.exploration.geometry.trunk t)} <
        ENNReal.ofReal η

def NoPlateau (b : CriticalBranch) : Prop :=
  ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < b.exploration.lifetime →
    ∃ u ∈ Icc s t, b.exploration.geometry.trunk u ≠ b.exploration.geometry.trunk s

/-- Full tour, including its limiting target, on a compact parameter interval. -/
def compactTour (b : CriticalBranch) (u : Icc (0 : ℝ) 1) : ℂ :=
  if u.val = 1 then b.parent.target else
    b.exploration.geometry.full (Real.toNNReal (u.val / (1 - u.val)))

def TourConverges (b : ℕ → CriticalBranch) (c : CriticalBranch) : Prop :=
  ∃ l : ℕ → (Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1),
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ u,
      dist (compactTour (b n) (l n u)) (compactTour c u) < ε

def NoncollapseLaw (Q : Measure LimitSample) : Prop :=
  ∀ᵐ w ∂Q, let b := limitBranch w
    (∀ j c, b.exploration.offspring j = some c → Noncollapsed c.chart) ∧
    (∀ t c, b.exploration.remaining t = some c → Noncollapsed c.chart)

example (f : ℂ → ℂ) (h : Continuous (fun z : ClosedDisk => f z.val)) (z : ClosedDisk) :
    closureMap f z = f z.val := by simp [closureMap, h]

end CriticalFK.S07
