import CriticalFK.P909Data

/-! P909: closed contracts between the pieces of `P658.Gap3`. Definitions only; nothing is asserted here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P909
open S48 P658

/-- Limit fans for all start windows on one noise space. -/
def MasterFan : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → TargetFree T → ∃ M : Master T, M.Good

/-- The samples (nodes and numbers) below the children of a root with record `p`, read from the noise `ν`. -/
def readKids {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} (M : Master T) (s : Option (ℝ × ℝ))
    (p : LimitRich × (ℕ → M.N)) : LimitRich × (ℕ → (List ℕ → Ω) × Marks) :=
  (p.1, fun i => (M.node (kidStart s p.1.1 i) (p.2 i), M.marks (p.2 i)))

/-- **Branching of the limit fan**: given the rich record of the root (path, source number, visible part of the list) the sub-fans of the children are
independent, each a fan with the window of the child. Only the PATH of the root is given, not its whole node (the node fixes the disks of the children). -/
def LimitBranch : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ M : Master T, M.Good →
    AEMeasurable (limitRich Φ) Φ.law ∧ (∀ᵐ z ∂Φ.law, ∀ i, Valid (kidStart Φ.start (Φ.path z []) i)) ∧
    ∃ Q : Measure (Z × (ℕ → (List ℕ → Ω) × Marks)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = Φ.law ∧
      Q.map (fun q => (limitRich Φ q.1, q.2)) =
        ((Φ.law.map (limitRich Φ)).prod (Measure.infinitePi fun _ : ℕ => M.law)).map (readKids M Φ.start) ∧
      ∀ᵐ q ∂Q, ∀ i, Sub Φ q.1 i (q.2 i)

/-- **Branching of the finite fan** with the rich record: also the numbers of all entries which no inherited child keeps are given. The children are the
explicit ones of `P842`. -/
def FiniteBranch : Prop :=
  ∀ (k : ℕ) (w : Window), Fit k w → Measurable (rich w) ∧ Measurable (P842.output w) ∧
    ((fanLaw k).prod P842.tapesLaw).map (fun v => (rich w v.1, (P842.output w v).2)) =
      ((fanLaw k).map (rich w)).bind fun q => (Measure.infinitePi fun i => fanLaw (sizeAt q.1 i)).map (Prod.mk q)

/-- One coupling for each pair (perimeter, window) with the fans of `M`; its error `δ` goes to 0 whenever perimeters go to infinity and windows converge,
and then nearness to the fan with the finite window gives nearness to the fan with the limit window. -/
def Kernels {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} (d : ℕ) (M : Master T) : Prop :=
  ∃ (H : ℕ × Window → M.N × I → FanInput) (B : ℕ × Window → Set (M.N × I)) (δ : ℕ × Window → ℝ),
    (∀ c, Measurable (H c) ∧ MeasurableSet (B c) ∧ (M.law.prod volume).map (H c) = fanLaw c.1 ∧
      (M.law.prod volume) (B c) ≤ ENNReal.ofReal (δ c) ∧
      (Fit c.1 c.2 → ∀ y ∉ B c, ChildNear (M.fan (ratio c)) c.2 d (δ c) (H c y) y.1)) ∧
    ∀ (c : ℕ → ℕ × Window) (s : Start), Valid s → (∀ n, Fit (c n).1 (c n).2) → Tendsto (fun n => (c n).1) atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, StartClose ε (toStart s) (toStart (ratio (c n)))) →
      Tendsto (fun n => δ (c n)) atTop (𝓝 0) ∧
      ∀ᵐ ν ∂M.law, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ChildNear (M.fan (ratio (c n))) (c n).2 d (δ (c n)) x ν →
        ChildNear (M.fan s) (c n).2 d ε x ν

def ChildKernel : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (d : ℕ), AllCoupled T d → ∀ M : Master T, M.Good → Kernels d M

/-- What `P658.RootCoupling` says about one sample. -/
def RootNear {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) : Prop :=
  (∃ A : NodeData X w [], Level T (Φ.node z []) A.level ∧ LateSmall T (Φ.node z []) A.level) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) [] = some c ∧
    Numbers Φ ε (X n).1.1 (seeded J (X n).2) c z [] True

/-- A coupled root has matched children: sizes in the right order, near windows, and each entry of the list goes to the same child. -/
def RootMatching : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → (∀ᵐ z ∂Q, RootNear Φ z.1 w z.2) → ∀ᵐ z ∂Q, RootMatch Φ z.1 w z.2

/-- Keep the records of the roots, and draw all sub-fans again from common noise. -/
def LinkedCoupling : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (d : ℕ) (M : Master T), M.Good → Kernels d M →
    ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → (∀ᵐ z ∂Q, RootMatch Φ z.1 w z.2) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ Q' : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ (k ∘ r) Q' ∧
        ∀ᵐ z ∂Q', Linked Φ M d z.1 (w ∘ r) z.2

/-- Numbers and areas one level deeper, read back from the children. -/
def LinkedNumbers : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (d : ℕ) (M : Master T), M.Good → ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → (∀ᵐ z ∂Q, Linked Φ M d z.1 w z.2) →
      ∀ᵐ z ∂Q, NumberConvergence Φ z.1 w z.2 (d + 1) ∧ ∀ a : List ℕ, a.length = d + 1 → AreaConvergence Φ z.1 w z.2 a

/-- Finally no macroscopic ring of the caller at `a` is unbalanced (macroscopic: outside or inside at least `δ` times the perimeter). -/
def Calm (X : ℕ → FanInput) (w : ℕ → Window) (a : List ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ J, I01.joinedDisk (X n).1.2 = some J → ∀ c, fanFrom J (X n).2 (w n) a = some c →
    ∀ (s : F14.Side) (runs : List ℕ), F14.Step.face s runs ∈ callerSteps (seeded J (X n).2) c →
      (δ * c.disk.filling.1 ≤ runs.length ∨ δ * c.disk.filling.1 ≤ runs.sum) → ¬ S08.RingDiscrepancy runs ε

/-- All data of the levels above the leaves, from numbers alone: one node at a time. -/
def LevelsFromNumbers : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (d : ℕ) (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → 
      (∀ᵐ z ∂Q, NumberConvergence Φ z.1 w z.2 (d + 1) ∧ ∀ a : List ℕ, a.length < d + 1 → Calm z.1 w a) →
      ∀ᵐ z ∂Q, ∀ a : List ℕ, a.length < d + 1 → ∃ A : NodeData z.1 w a,
        Level T (Φ.node z.2 a) A.level ∧ LateSmall T (Φ.node z.2 a) A.level ∧ Ranked Φ z.2 A

end CriticalFK.P909
