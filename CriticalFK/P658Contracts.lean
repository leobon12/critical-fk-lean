import CriticalFK.P658Data

/-! Independent contracts for P658. Each is closed; none is asserted here.
The first five isolate stochastic sampling from deterministic frame gluing.
The last contract resolves a fine generation without changing its frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P658
open S48

/-- Uniform finite counterpart of the corner lifetime bound. SideLengths
has perimeter at least two, so the clock has no zero-perimeter junk here.
At a stopping prefix this applies to the remaining peeling word by its
conditional peelingSequenceLaw; no conditioning on a future event occurs. -/
def FiniteLifetime : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b : S08.SideLengths,
    (∫⁻ s, ((stopWord s).length : ℝ≥0∞) ∂S08.peelingSequenceLaw b) ≤
      ENNReal.ofReal (C * F05.peelingTime b.perimeter)

/-- The root contract includes lifetime convergence and small side sums
from the SAME time change's cutoff, through Numbers/PathNearLate.
Numbers also compares the eligible root entries and their rim positions. -/
def RootCoupling : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ →
    ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
      ∃ r : ℕ → ℕ, StrictMono r ∧
        ∃ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ (k ∘ r) Q ∧
          ∀ᵐ z ∂Q,
            (∃ A : NodeData z.1 (w ∘ r) [],
              Level T (Φ.node z.2 []) A.level ∧ LateSmall T (Φ.node z.2 []) A.level) ∧
            ∀ ε > 0, ∀ᶠ n in atTop,
              ∃ J, I01.joinedDisk (z.1 n).1.2 = some J ∧ ∃ c,
                fanFrom J (z.1 n).2 (w (r n)) [] = some c ∧
                Numbers Φ ε (z.1 n).1.1 (seeded J (z.1 n).2) c z.2 [] True

/-- The two kinds of start are kept separate, including the full inherited
window (0,1), which is not a fresh birth. -/
def StartClose (δ : ℝ) : Option (ℝ × ℝ) → Option (ℝ × ℝ) → Prop
  | none, none => True
  | some p, some q => |p.1 - q.1| < δ ∧ |p.2 - q.2| < δ
  | _, _ => False

/-- Finite-dimensional local stability in the start window, with the entire
number array shared. Equality of node samples retains all their readouts,
not just a path or a disk marginal. -/
def WindowStability : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ →
    ∀ (A : Finset (List ℕ)) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ (Z' : Type) [MeasurableSpace Z'] [StandardBorelSpace Z']
        (Ψ : FanSpace T Z'), IsFan Ψ → StartClose δ Φ.start Ψ.start →
        P191.CoupledUpTo ε Φ.law Ψ.law
          (fun z z' => Φ.marks z = Ψ.marks z' ∧ ∀ a ∈ A, Φ.node z a = Ψ.node z' a)

/-- Induction supplies leaf frames and leaf masses; the root kernel supplies
the new exploration. There are still no parent frames or consistency claims. -/
def RawCoupling : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : TreeSpace Ω) (d : ℕ), AllCoupled T d →
    ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
      (Φ : FanSpace T Z), IsFan Φ →
      ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
        ∃ r : ℕ → ℕ, StrictMono r ∧
          ∃ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ (k ∘ r) Q ∧
            ∀ᵐ z ∂Q, Raw Φ z.1 (w ∘ r) z.2 (d + 1)

/-- Refinement is uniform in the original joint law. It changes only its
subsequence, and adds consistency and internal masses on that same space. -/
def RefineCoupling : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ →
    ∀ (d : ℕ) (k : ℕ → ℕ) (w : ℕ → Window)
      (Q : Measure ((ℕ → FanInput) × Z)),
      Approaches Φ k w → SequenceLaw Φ k Q →
      (∀ᵐ z ∂Q, Raw Φ z.1 w z.2 (d + 1)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ z ∂Q, Refined Φ (z.1 ∘ s) (w ∘ s) z.2 (d + 1)

/-- Deterministic, and for the original chosen cap. The proof has to carry
the whole embedded cell, including edges with no interior triangles. -/
def GlueFrames : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) (d : ℕ),
    Refined Φ X w z (d + 1) →
      ∀ ε > 0, ∀ᶠ n in atTop, FanNear Φ (w n) (d + 1) ε (X n) z

/-- One fine frame resolves the prescribed shallow callers, all flags and
loops, and all closed area tests. A lower perimeter bound is allowed for
the half-ring area error. It is essential that F is not chosen again. -/
def ResolvesAt {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z) (z : Z) : Prop :=
  ∀ d (ε : ℝ), 0 < ε → ∃ D : ℕ, d ≤ D ∧ ∃ δ > 0, ∃ N : ℕ,
    ∀ (x : FanInput), N ≤ x.1.1 → ∀ F : Frame x.1,
      I01.joinedDisk x.1.2 = some F.cap →
      SpatialNear δ (Φ.cells D z) F (Φ.rooted z []) →
      CallersNear Φ none D δ x F z →
      SpatialNear ε ∅ F (Φ.rooted z []) ∧ AreaNear ε ∅ F (Φ.rooted z []) ∧
        CallersNear Φ none d ε x F z

def Resolution : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
      (∀ d, AllCoupled T d) → ∀ᵐ z ∂Φ.law, ResolvesAt Φ z

/-- Joint events under arbitrary couplings; sectionwise measurability is
not substituted for this property. -/
def NearEventProperty {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z) : Prop :=
  ∀ (W : Type) [MeasurableSpace W] (Q : Measure W)
    (f : W → FanInput) (g : W → Z), Measurable f → Measurable g →
    Q.map g = Φ.law → ∀ (w : Window) (d : ℕ) (ε : ℝ), 0 < ε →
      NullMeasurableSet {v | FanNear Φ w d ε (f v) (g v)} Q

def JointEvents : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → NearEventProperty Φ

/-- Fixed thresholds and a measurable good set for resolution, uniform in
the finite sample. This is the measurable-majorant part of T7. -/
def UniformResolution : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    (∀ d, AllCoupled T d) → ∀ (d : ℕ) (ε η : ℝ), 0 < ε → 0 < η →
      ∃ D : ℕ, d ≤ D ∧ ∃ δ > 0, δ ≤ ε / 2 ∧ ∃ N : ℕ, ∃ G : Set Z,
        MeasurableSet G ∧ Φ.law Gᶜ ≤ ENNReal.ofReal η ∧
        ∀ z ∈ G, ∀ x : FanInput, N ≤ x.1.1 →
          FanNear Φ none D δ x z → FanFull Φ d ε x z

end CriticalFK.P658
