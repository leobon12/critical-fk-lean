import CriticalFK.P658Contracts
import CriticalFK.P910Split

/-! P910: contracts between the pieces of `P658.Gap4` (refinement of an arbitrary raw coupling). All laws of bad events of
the finite fan are stated as OUTER measures: no measurability of a readout of a caller is claimed or needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

/-- What `SameRun` keeps of a caller: disk, source slot, split, word. -/
abbrev Look := S08.Filling × ℕ × S08.SideLengths × List F14.Step

def look {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) : Look :=
  (c.disk.filling, c.sourceIndex, callerSplit x c, callerSteps x c)

/-- Perimeter of the last survivor (0 if the word is not admissible). -/
def rest (b : S08.SideLengths) (w : List F14.Step) : ℕ := ((S08.runLengths b w).map (·.perimeter)).getD 0

/-- Every cell on the way to `a` is larger than the last survivor of its parent (so it is a detached piece), and `m` ranks behind it
there is still a sibling of positive perimeter. -/
def Robust {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (w : Window) (a : List ℕ) (m : ℕ) : Prop :=
  ∀ b i, b ++ [i] <+: a → ∃ p c c', fanFrom J u w b = some p ∧ fanFrom J u w (b ++ [i]) = some c ∧
    fanFrom J u w (b ++ [i + m]) = some c' ∧ 0 < c'.disk.filling.1 ∧
    rest (callerSplit (seeded J u) p) (callerSteps (seeded J u) p) < c.disk.filling.1

/-- The fan has a robust caller at `a` with readout in `S`. -/
def hit (w : Window) (a : List ℕ) (m : ℕ) (S : Set Look) : Set FanInput :=
  {x | ∃ J, I01.joinedDisk x.1.2 = some J ∧ ∃ c, fanFrom J x.2 w a = some c ∧ Robust J x.2 w a m ∧ look (seeded J x.2) c ∈ S}

/-- **Branch principle**, with constant 1: a readout which is unlikely at the root, for every perimeter and window, is as unlikely at
every robust address. -/
def Branching : Prop :=
  ∀ (S : Set Look) (η : ℝ≥0∞), (∀ k w, fanLaw k (hit w [] 0 S) ≤ η) → ∀ k w a, fanLaw k (hit w a a.length S) ≤ η

/-- A property of (disk, split, word), read at a caller through any tape and any rerooting. -/
def through (B : Set (S08.Filling × S08.SideLengths × List F14.Step)) : Set Look :=
  {l | ∃ (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart l.1.2) (τ : Tape) (ps : List (Piece E)),
    IsReroot E l.1 l.2.1 r ∧ Explores (E, τ) l.2.2.1 l.2.2.2 ps ∧ (E, l.2.2.1, l.2.2.2) ∈ B}

def badLook (κ : P487.Idx) : Set Look := {l | l ∈ through (core l.1.1 κ)}

/-- Both sides have at least the part `δ` of the perimeter. -/
def balanced (δ : ℝ) : Set Look :=
  {l | δ * l.1.1 ≤ l.2.2.1.left ∧ δ * l.1.1 ≤ l.2.2.1.right}

/-- **Root bound**, uniform in the window, because the split is fixed and only bounded away from the corners. -/
def RootBound : Prop :=
  ∀ (κ : P487.Idx) (δ : ℝ) (η : ℝ≥0∞), 0 < δ → 0 < η → ∀ᶠ k in atTop, ∀ w, fanLaw k (hit w [] 0 (badLook κ ∩ balanced δ)) ≤ η

/-- The disk at every node of the limit fan has EXACTLY the law of the critical disk. -/
def DiskLaw : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ a, Φ.law.map (fun z => T.disk (Φ.node z a)) = unitLaw

/-- A coupling on any probability space `W`: `X n` is a finite fan of perimeter `k n`, `g` the limit fan. (Subsequences stay on the same
space; a push forward to sequences would need measurability of `Raw`.) -/
def Joint {Ω Z W : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] {T : TreeSpace Ω} (Φ : FanSpace T Z)
    (k : ℕ → ℕ) (Q : Measure W) (X : ℕ → W → FanInput) (g : W → Z) : Prop :=
  IsProbabilityMeasure Q ∧ (∀ n, Measurable (X n)) ∧ (∀ n, Q.map (X n) = fanLaw (k n)) ∧ Measurable g ∧ Q.map g = Φ.law

/-- Consistency at all inner nodes along one subsequence. -/
def ConsistentRefine : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (W : Type) [MeasurableSpace W] (d : ℕ) (k : ℕ → ℕ) (w : ℕ → Window) (Q : Measure W)
      (X : ℕ → W → FanInput) (g : W → Z), Approaches Φ k w → Joint Φ k Q X g →
      (∀ᵐ v ∂Q, Raw Φ (fun n => X n v) w (g v) (d + 1)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length < d + 1 →
        ∃ A : NodeData (fun n => X (s n) v) (w ∘ s) a, Level T (Φ.node (g v) a) A.level ∧
          LateSmall T (Φ.node (g v) a) A.level ∧ Ranked Φ (g v) A ∧ Consistent T (Φ.node (g v) a) A.level

/-- Areas at all nodes along one subsequence. -/
def AreaRefine : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (W : Type) [MeasurableSpace W] (d : ℕ) (k : ℕ → ℕ) (w : ℕ → Window) (Q : Measure W)
      (X : ℕ → W → FanInput) (g : W → Z), Approaches Φ k w → Joint Φ k Q X g →
      (∀ᵐ v ∂Q, Raw Φ (fun n => X n v) w (g v) (d + 1)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length ≤ d + 1 →
        AreaConvergence Φ (fun n => X (s n) v) (w ∘ s) (g v) a

end CriticalFK.P910
