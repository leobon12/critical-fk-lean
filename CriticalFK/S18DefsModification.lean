import CriticalFK.S17DefsCertificates
import CriticalFK.S15DefsShells
import Mathlib.Probability.Kernel.Composition.MeasureComp

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- A deterministic recipe is a smooth wall minus a lowering cutoff. The
data carry no claims about smoothness, support, or the resulting experiment. -/
structure Recipe where
  wall : ℂ → ℝ
  lowering : ℂ → ℝ
  height : ℝ

def Recipe.shift (r : Recipe) : ℂ → ℝ := fun z => r.wall z - r.height * r.lowering z

def Recipe.Supported (r : Recipe) (hole attachment : Set ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) r.wall ∧ ContDiff ℝ (⊤ : ℕ∞) r.lowering ∧
  HasCompactSupport r.wall ∧ HasCompactSupport r.lowering ∧
  Disjoint (tsupport r.shift) hole ∧ tsupport r.shift ⊆ attachment

def zeroRecipe : Recipe := ⟨0, 0, 0⟩

theorem zeroRecipe_shift : zeroRecipe.shift = 0 := by
  ext z
  simp [Recipe.shift, zeroRecipe]

/-- Physical placement in an outer shell. Labels change reference units, not
the value of the normalized function or the raw graph edge count. -/
def Recipe.placed (r : Recipe) (s : S15.Shell) (z : ℂ) : ℝ :=
  r.shift ((z - s.center) / (s.radius : ℂ))

theorem zeroRecipe_placed (s : S15.Shell) (z : ℂ) : zeroRecipe.placed s z = 0 := by
  simp [Recipe.placed, zeroRecipe_shift]

/-- A reference-arclength path, extended constantly outside [0,L]. This
predicate includes attainment; it is never assumed for arbitrary open patches. -/
def ArcGeodesic {O : Window} (d : P02.Distance O) (U : Set O)
    (p q : O) (L : ℝ) (γ : C(ℝ, O)) : Prop :=
  0 ≤ L ∧ γ 0 = p ∧ γ L = q ∧ range γ ⊆ U ∧
  (∀ t ≤ 0, γ t = p) ∧ (∀ t, L ≤ t → γ t = q) ∧
  (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
    P02.internalDistance d U (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
  P02.internalDistance d U p q = ENNReal.ofReal L

/-- Marked strict saving, with a separate in-disk occupation lower bound.
Closed time intervals allow shared endpoints; those have zero Lebesgue mass. -/
def GainInterval {Ω O W} (E : S17.PassageData Ω O W) (ω : Ω)
    (U disk : Set O) (γ : C(ℝ, O)) (L C δ u B₀ a' : ℝ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ t - s ≤ B₀ ∧
  ENNReal.ofReal (a' * u / 2) ≤ volume (Icc s t ∩ γ ⁻¹' disk) ∧
  S17.F_U E ω U (γ s) (γ t) + ENNReal.ofReal (δ * u) ≤
    ENNReal.ofReal (C * (t - s))

/-- Full-output transport, retaining a JOINT vector rather than its marginals.
The kernel may resample missing coordinates. No simultaneous transport of
different entries is asserted. This is a conclusion predicate. -/
def RetainedTransport {Ω Y R : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace R] (μ : Measure Ω) (ν : Measure Y) (hit : Set Ω)
    (old : Ω → R) (new : Y → R) (T : Kernel Ω Y) (Λ : ℝ≥0∞)
    (eligible : Set Y) : Prop :=
  IsMarkovKernel T ∧ (μ.restrict hit).bind T ≤ Λ • ν ∧
    (∀ᵐ ω ∂μ.restrict hit, ∀ᵐ y ∂T ω, new y = old ω ∧ y ∈ eligible)

theorem gainInterval_nonempty {Ω O W} (E : S17.PassageData Ω O W) (ω : Ω)
    (U disk : Set O) (γ : C(ℝ, O)) (L C δ u B₀ a' s t : ℝ)
    (h : GainInterval E ω U disk γ L C δ u B₀ a' s t) : s ≤ t := h.2.1

end CriticalFK.S18
