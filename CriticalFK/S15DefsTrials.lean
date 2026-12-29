import CriticalFK.S15DefsFields
import CriticalFK.S15DefsWalk
import CriticalFK.S14DefsKernels

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

abbrev ShellSample := GaugeSample × (GridCode → ℕ → ℝ)

def shellLaw (R : ℝ) : Measure ShellSample := (exteriorGauge R).prod shellSeedLaw

/-- Raw local sampler. There is one catalogue over the WHOLE countable label
vector. This data record assumes neither high success nor a product-law theorem. -/
structure ShellTests (U : Window) (V : Type*) where
  catalogue : S14.AtomCatalogue (LocalPair U) ℕ
  draw : ℤ → ℕ → LocalPair U → ℝ → V
  event : ℤ → Set V

def ShellTests.prototypeFailure {U : Window} {V : Type*}
    (t : ShellTests U V) (R : ℝ) (i : ℤ) : ℝ≥0∞ :=
  ∫⁻ f, ∑ j ∈ Finset.range (t.catalogue.count f),
    t.catalogue.weight f j * S10.phaseLaw {u | t.draw i j f u ∉ t.event i}
    ∂prototypePairLaw U R

def ShellTests.success {U : Window} {V : Type*} (t : ShellTests U V)
    (g : ShellGeometry) (ω : ShellSample) (c : GridCode) : Prop :=
  let s := gridShell g c
  let f := zoomPair U s.center s.radius (labelHeight g.displacement s.label)
    (gaugeField ω.1) ω.1.2
  ∀ j < t.catalogue.count f, t.draw s.label j f (ω.2 c j) ∈ t.event s.label

/-- Borel hypotheses on the sampler are definitional hypotheses of the general
kernel theorem, not assumed shell estimates. Standard-Borel output is imposed
in the theorem which uses this record. -/
def ShellTests.Borel {U : Window} {V : Type*} [MeasurableSpace V]
    (t : ShellTests U V) : Prop :=
  t.catalogue.IsMeasurable ∧ (∀ i j, Measurable (fun p : LocalPair U × ℝ =>
    t.draw i j p.1 p.2)) ∧ ∀ i, MeasurableSet (t.event i)

def successfulCover {U : Window} {V : Type*} (t : ShellTests U V)
    (g : ShellGeometry) (K : Set ℂ) (β a H : ℝ) (M N : ℕ) (G : Finset ℤ)
    (ω : ShellSample) (S : Finset GridCode) : Prop :=
  (∀ c ∈ S, (gridShell g c).label ∈ G ∧
    0 < (gridShell g c).radius ∧ (gridShell g c).radius ≤ Real.exp (-a * N) ∧
    Aligned g (fun z r => quantumCircle (gaugeField ω.1) z r) H (gridShell g c) ∧
    t.success g ω c) ∧
  (∀ x ∈ K, β * N ≤ ((S.filter (fun c =>
    inAncestry g x (gridShell g c) ∧ x ∈ shellHole g (gridShell g c))).card : ℝ)) ∧
  OverlapAtMost g M (S.image (gridShell g))

/-- No relation to the owner's profile cost is invented: this is the precise
all-point conclusion for arbitrary local samplers of the common finite vector.
Actual profile samplers specialize this using S13/S14's chosen kernel versions.
The cells of the grid are fine relative to the hole (p. 140), so that the holes
of the shells of one generation cover the plane. -/
def AlignedShellConclusion : Prop :=
  ∀ (U : Window) (R Rlocal : ℝ) (g : ShellGeometry) (K : Set ℂ) (α : ℝ),
    g.Valid → g.gridMesh ≤ g.inner - g.clearance → closure (points U) ⊆ Metric.ball 0 R →
    points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer} →
    K ⊆ Metric.ball 0 Rlocal →
    IsCompact (closure (points U)) → IsCompact K → 0 < α →
    ∀ (V : Type) [MeasurableSpace V] [StandardBorelSpace V]
      (c : S14.AtomCatalogue (LocalPair U) ℕ)
      (draw : ℤ → ℕ → LocalPair U → ℝ → V),
      c.IsMeasurable → (∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2)) →
      (∀ᵐ f ∂prototypePairLaw U R, c.ValidAt f) →
      ∃ q₀ a β H : ℝ, ∃ M : ℕ,
        0 < q₀ ∧ q₀ < 1 ∧ 0 < a ∧ 0 < β ∧ 0 < H ∧
        ∀ E : ℤ → Set V, (∀ i, MeasurableSet (E i)) →
        let t : ShellTests U V := ⟨c, draw, E⟩
        ∀ (I : Set ℕ) (G : ℕ → Finset ℤ), I.Infinite →
          (∀ N ∈ I, GoodLabels α N (G N)) →
          (∀ N ∈ I, ∀ i ∈ G N, t.prototypeFailure R i ≤ ENNReal.ofReal q₀) →
          ∃ S : ℕ → ShellSample → Finset GridCode,
            (∀ N, Measurable (S N)) ∧
            Tendsto (fun N => shellLaw Rlocal
              {ω | successfulCover t g K β a H M N (G N) ω (S N ω)})
              (atTop ⊓ Filter.principal I) (𝓝 1)

example {U : Window} {V : Type*} (c : S14.AtomCatalogue (LocalPair U) ℕ)
    (draw : ℤ → ℕ → LocalPair U → ℝ → V) (R : ℝ) (i : ℤ) :
    (ShellTests.mk c draw (fun _ => univ)).prototypeFailure R i = 0 := by
  simp [ShellTests.prototypeFailure]
end CriticalFK.S15
