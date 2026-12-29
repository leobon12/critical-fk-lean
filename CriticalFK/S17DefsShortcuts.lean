import CriticalFK.S17DefsJoining

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

def squareAdvance (z w : ℂ) : ℝ := max |(w - z).re| |(w - z).im|

/-- Total first exit in the compact time interval; the no-exit fallback is 1. -/
def firstSquareExit (γ : C(unitInterval, ℂ)) (d : ℝ) : unitInterval :=
  sInf {t | d ≤ squareAdvance (γ 0) (γ t)}

/-- Ties use the fixed order right, left, top, bottom. -/
def exitDirection (z w : ℂ) (d : ℝ) : Fin 4 :=
  if d ≤ (w - z).re then 0 else if (w - z).re ≤ -d then 1 else
  if d ≤ (w - z).im then 2 else 3

def cutRectangle (γ : C(unitInterval, ℂ)) (d : ℝ) : HalfRectangle :=
  ⟨γ 0, d, exitDirection (γ 0) (γ (firstSquareExit γ d)) d⟩

/-- Total last parallel-midline visit before the selected first exit. -/
def lastMidline (γ : C(unitInterval, ℂ)) (d : ℝ) : unitInterval :=
  sSup {t | t ≤ firstSquareExit γ d ∧ (cutRectangle γ d).along (γ t) = 0}

def middle {O : Window} (g : S15.ShellGeometry) (s : S15.Shell) : Set O :=
  {z | ((2 * g.inner + g.outer) / 3) * s.radius ≤ dist z.1 s.center ∧
    dist z.1 s.center ≤ ((g.inner + 2 * g.outer) / 3) * s.radius}

def FaceCharge {O : Window} (D : P02.Distance O) (g : S15.ShellGeometry)
    (s : S15.Shell) (d δ a ξ : ℝ) : Prop :=
  ∀ R : HalfRectangle,
    PermittedRectangle (O := O) (middle g s) (buffer g s) (d * s.radius) (δ * s.radius) R →
    ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true →
      ENNReal.ofReal (a * S18.weight ξ s.label) ≤ D (x, y)

def AbsenceCover {Ω O W} (E : PassageData Ω O W) (ω : Ω) (D : P02.Distance O)
    (g : S15.ShellGeometry) (K : Set O) (S : Finset S15.Shell)
    (r d δ a b ξ : ℝ) (c₁ : ℝ≥0) : Prop :=
  Covers g K S r ∧ ∀ s ∈ S,
    ReferenceDiameter D g s b ξ ∧ FaceCharge D g s d δ a ξ ∧
    ¬ RectangleShortcut E ω D (middle g s) (buffer g s)
      (d * s.radius) (δ * s.radius) c₁

/-- P8.1 for the absence-of-shortcut test, with all reference cutoffs adjoined.
The positive face cutoff is chosen before N and all finite graph limits. -/
def ShortcutTransfer {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s₀ : S15.Shell) (ξ α : ℝ) : Prop :=
  ∀ d δ : ℝ, 0 < d → 0 < δ → d + δ < (g.outer - g.inner) / 100 →
    ∀ c₁ : ℝ≥0, ∃ a b q κ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < q ∧ q < 1 ∧ 0 < κ ∧
      ∀ (I : Set ℕ) (G : ℕ → Finset ℤ), (∀ J, ∃ N ∈ I, J ≤ N) →
      (∀ N ∈ I, S15.GoodLabels α N (G N) ∧ ∀ i ∈ G N,
        μ (ShortcutEvent (E i) D (middle g s₀) (buffer g s₀)
          (d * s₀.radius) (δ * s₀.radius) c₁) ≤ ENNReal.ofReal q) →
      ∀ K : Set O, IsCompact K →
        Tendsto (fun N => μ {ω | ¬ ∃ S : Finset S15.Shell,
          (∀ s ∈ S, s.label ∈ G N) ∧
          AbsenceCover (E 0) ω (D ω) g K S (Real.exp (-κ * N)) d δ a b ξ c₁})
          (atTop ⊓ Filter.principal I) (𝓝 0)

/-- Integer interval density includes both endpoints, so its cardinality is N+1. -/
def ShortcutDensity {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s : S15.Shell) (d δ : ℝ) (c₁ : ℝ≥0)
    (p α : ℝ) (m : ℤ) (N : ℕ) : Prop :=
  α * ((N : ℝ) + 1) ≤ ((Finset.Icc (N : ℤ) (2 * N)).filter (fun i =>
    ENNReal.ofReal p ≤ μ (ShortcutEvent (E (i + m)) D (middle g s) (buffer g s)
      (d * s.radius) (δ * s.radius) c₁))).card

theorem cutRectangle_width (γ : C(unitInterval, ℂ)) (d : ℝ) :
    (cutRectangle γ d).width = d := rfl

theorem firstSquareExit_constant (z : ℂ) :
    firstSquareExit (ContinuousMap.const _ z) 1 = 1 := by
  change sInf {t : unitInterval | (1 : ℝ) ≤ squareAdvance z z} = 1
  have h : {t : unitInterval | (1 : ℝ) ≤ squareAdvance z z} = ∅ := by
    ext t
    norm_num [squareAdvance]
  rw [h, sInf_empty]
  rfl

theorem exitDirection_right (z w : ℂ) (d : ℝ) (h : d ≤ (w - z).re) :
    exitDirection z w d = 0 := by simp only [exitDirection, if_pos h]

end CriticalFK.S17
