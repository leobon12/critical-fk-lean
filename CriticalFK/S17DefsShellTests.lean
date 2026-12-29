import CriticalFK.S17DefsGeometry

/-! Explicit upstream shell-cover contract, and the finite accounting data used
in §9.2. `ShellTransfer` is the P8.1 input for a supplied prototype; it is not an
assumed open-port comparison. S15 owns the shells, geometry and label density. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

def hole {O : Window} (g : S15.ShellGeometry) (s : S15.Shell) : Set O :=
  Subtype.val ⁻¹' S15.shellHole g s

def buffer {O : Window} (g : S15.ShellGeometry) (s : S15.Shell) : Set O :=
  Subtype.val ⁻¹' {z | (g.inner - g.clearance) * s.radius < dist z s.center ∧
    dist z s.center < g.enlargement * s.radius}

def attachment {O : Window} (g : S15.ShellGeometry) (s : S15.Shell) : Set O :=
  Subtype.val ⁻¹' Metric.sphere s.center ((g.outer + 2 * g.clearance) * s.radius)

def ReferenceCharge {O : Window} (D : P02.Distance O) (g : S15.ShellGeometry)
    (s : S15.Shell) (a ξ : ℝ) : Prop :=
  ∀ x ∈ hole g s, ∀ y : O, g.inner * s.radius ≤ dist y.1 s.center →
    ENNReal.ofReal (a * S18.weight ξ s.label) ≤ D (x, y)

def ReferenceDiameter {O : Window} (D : P02.Distance O) (g : S15.ShellGeometry)
    (s : S15.Shell) (b ξ : ℝ) : Prop :=
  ∀ x ∈ attachment g s, ∀ y ∈ attachment g s,
    P02.internalDistance D (buffer g s) x y ≤ ENNReal.ofReal (b * S18.weight ξ s.label)

def Covers {O : Window} (g : S15.ShellGeometry) (K : Set O)
    (S : Finset S15.Shell) (r : ℝ) : Prop :=
  (∀ x ∈ K, ∃ s ∈ S, x ∈ hole g s) ∧
    ∀ s ∈ S, 0 < s.radius ∧ s.radius ≤ r ∧
      Metric.closedBall s.center (g.enlargement * s.radius) ⊆ (O : Set ℂ)

def UpperCover {Ω O W} (E : PassageData Ω O W) (ω : Ω) (D : P02.Distance O)
    (g : S15.ShellGeometry) (K : Set O) (S : Finset S15.Shell)
    (r a K₀ ξ : ℝ) : Prop :=
  Covers g K S r ∧ ∀ s ∈ S, UpperShell E ω g s K₀ ξ ∧ ReferenceCharge D g s a ξ

def LowerCover {Ω O W} (E : PassageData Ω O W) (ω : Ω) (D : P02.Distance O)
    (g : S15.ShellGeometry) (K : Set O) (S : Finset S15.Shell)
    (r b k ξ : ℝ) : Prop :=
  Covers g K S r ∧ ∀ s ∈ S, LowerShell E ω g s k ξ ∧ ReferenceDiameter D g s b ξ

/-- Empty covers have terminal weight zero. Nonempty weights are finite. -/
def terminalWeight (ξ : ℝ) (S : Finset S15.Shell) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun s => S18.weight ξ s.label) else 0

/-- Prototype event probabilities, separately for upper and lower tests.
The input events are the owner's converted joint observation readouts. -/
def HighLabels {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (event : ℤ → Set Ω) (α q : ℝ) (N : ℕ) (G : Finset ℤ) : Prop :=
  S15.GoodLabels α N G ∧ ∀ i ∈ G, μ (event i)ᶜ ≤ ENNReal.ofReal q

/-- P8.1 specialized to the two basic passage tests and reference cutoffs.
The N limit is along an arbitrary unbounded set. The finite-map j limit lives
inside UpperShell/LowerShell, hence is taken BEFORE N tends to infinity. -/
def ShellTransfer {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (D : Ω → P02.Distance O) (g : S15.ShellGeometry)
    (upperTest lowerTest : ℝ → ℤ → Set Ω) (ξ α q a b : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (I : Set ℕ) (G : ℕ → Finset ℤ),
    (∀ J, ∃ N ∈ I, J ≤ N) → ∀ K : Set O, IsCompact K →
    (∀ K₀ : ℝ, 0 < K₀ →
      (∀ N ∈ I, HighLabels μ (upperTest K₀) α q N (G N)) →
      Tendsto (fun N => μ {ω | ¬ ∃ S : Finset S15.Shell,
        (∀ s ∈ S, s.label ∈ G N) ∧
        UpperCover E ω (D ω) g K S (Real.exp (-κ * N)) a K₀ ξ})
        (atTop ⊓ Filter.principal I) (𝓝 0)) ∧
    (∀ k : ℝ, 0 < k →
      (∀ N ∈ I, HighLabels μ (lowerTest k) α q N (G N)) →
      Tendsto (fun N => μ {ω | ¬ ∃ S : Finset S15.Shell,
        (∀ s ∈ S, s.label ∈ G N) ∧
        LowerCover E ω (D ω) g K S (Real.exp (-κ * N)) b k ξ})
        (atTop ⊓ Filter.principal I) (𝓝 0))

/-- A finite chronological list charges occurrences, not distinct disks.
All selected complete blocks have disjoint parameter intervals. -/
structure ChainLedger where
  count : ℕ
  shell : Fin count → S15.Shell
  startTime : Fin count → unitInterval
  endTime : Fin count → unitInterval
  charge : Fin count → ℝ≥0∞

def ChainLedger.Ordered (L : ChainLedger) : Prop :=
  (∀ i, L.startTime i ≤ L.endTime i) ∧
    ∀ i j, i < j → L.endTime i ≤ L.startTime j

def ChainLedger.weightSum (L : ChainLedger) (ξ : ℝ) : ℝ :=
  ∑ i, S18.weight ξ (L.shell i).label

/-- A proof of geometric surgery must produce this ledger; it is never assumed
in the hypotheses of the finite upper-chain statement. -/
def UpperLedger {O : Window} (D : P02.Distance O) (γ : C(unitInterval, O))
    (S : Finset S15.Shell) (L : ChainLedger) (a ξ : ℝ) : Prop :=
  L.Ordered ∧ (∀ i, L.shell i ∈ S) ∧
    (∀ i, ENNReal.ofReal (a * S18.weight ξ (L.shell i).label) ≤ L.charge i) ∧
    (∑ i, L.charge i) ≤ P02.curveLength D γ

theorem terminalWeight_empty (ξ : ℝ) : terminalWeight ξ ∅ = 0 := by
  simp [terminalWeight]

def emptyLedger : ChainLedger :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem emptyLedger_ordered : emptyLedger.Ordered := by
  simp [ChainLedger.Ordered, emptyLedger]

theorem emptyLedger_weight (ξ : ℝ) : emptyLedger.weightSum ξ = 0 := by
  exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)

end CriticalFK.S17
