import CriticalFK.S48DefsLevel
import CriticalFK.S48StatementsFinite

/-! S48, the limit tree and the step of the induction over the depth. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- **L1, one step.** On a standard Borel space there is one step of the exploration of the critical disk of
length 1 towards a uniform target; given the length path all jump disks are independent critical disks with
nested loops. Every property of the critical exploration which the coupling needs is in `StepGeometry`.
from: S44.P5_3, S44.P5_3_mixed, S44.LabelInput_critical (continuous labels), S44.Q16_source (start of the trunk), S44.Q15_roots, S44.Q13_fresh,
S44.R_coupling, S44.R_nodes (LoopsSurvive), S43.NestedDisk; S07.L5_8d (area), S07.L5_8c for one step (finitely many large
pieces), S07.P5_7b (first clause BranchProxy; then the change of chart as in P157.move_ae), P189 (GoodReading). Used at a uniform split only. The JOINT law of disks and loops is a step of this proof: disk and
field are independent; given the exploration the fields in the pieces are fresh (Q13_fresh), so the nested loops are independent
of the jump disks and have the law of NestedDisk; the disks have the product law by P5_3. The name `ST3.nestedDiskLaw` has to be
switched to S43 first. The trunk begins at the root: S44.Q16_source. Last clause: the target is
independent of the disk (H09). -/
def StepExists : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω) (S : Ω → StepData),
    IsProbabilityMeasure μ ∧ Measurable (fun ω => (S ω).disk) ∧ Measurable (fun ω => (S ω).path) ∧
    (∀ n, Measurable fun ω => (S ω).kids n) ∧
    (∀ (n : ℕ) (z : S07.ClosedDisk), Measurable fun ω => (S ω).shut n z) ∧
    μ.map (fun ω => (S ω).disk) = unitLaw ∧
    μ.map (fun ω => ((S ω).path, (S ω).kids)) =
      (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw) ∧
    (∀ᵐ ω ∂μ, StepGeometry (S ω)) ∧
    μ.map (fun ω => ((S ω).disk, S07.sidePath (S ω).path .left 0)) = unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- **L2.** The tree: on `List ℕ → Ω₁`, the step at `a ++ [n]` is drawn given that its disk is the piece `n` at `a`,
independently for different addresses. Downwards only, so the law of the shifts is immediate. The target of the root is
independent of its disk (`TargetFree`, for the fan).
from: StepExists, conditional laws on standard Borel spaces. -/
def TreeExists : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (T : TreeSpace Ω), IsDiskTree T ∧ TargetFree T

/-- **L3, p. 66.** All cells of a late generation are small. Chains with infinitely many positive steps: local
finiteness of the loops (`LoopsSplit`, iterated). Chains with negative steps only: power sums of the lengths contract,
and a cell of small length is small.
from: S04.L4_4_joint, S04.L4_4_limit, S06.L4_9, S06.U4_7_whole; S07.L5_8a, S07.L5_8b, S07.NullTree_finite are proved (P156, P140). -/
def TreeMesh : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω), IsDiskTree T →
    ∀ᵐ ω ∂T.law, ∀ ε > 0, ∃ d, ∀ K ∈ cells T d ω, Metric.diam K < ε

/-- **C2, p. 73.** The coupling of the length paths with the RANDOM uniform split, at scale `k`. For a fixed split this is
`S08.LocalCoupling`; the localized laws are mixed over the split, then the extraction is done once.
from: S08.L5_10 (LocalizedLengthConvergence; proof of P163), S08.L5_10b, S07.L5_1. -/
def UniformStart : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ Q : Measure ((ℕ → S08.SideLengths × List F14.Step) × S07.CornerPath), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun z => z.1 n) = wordLaw (k (ι n))) ∧ Q.map Prod.snd = S07.uniformSplitLaw 1 ∧
      ∀ᵐ z ∂Q, S08.MarkedPreterminal (fun n => (k (ι n) : ℝ)) (fun n => (z.1 n).1)
        (fun n => asSequence (z.1 n).2) z.2

variable {Ω : Type} [MeasurableSpace Ω]

/-- A coupling of finite disks of perimeters `k n` with the tree. -/
def SequenceCoupling (T : TreeSpace Ω) (k : ℕ → ℕ) (Q : Measure ((ℕ → FDisk) × Ω)) : Prop :=
  IsProbabilityMeasure Q ∧ (∀ n, Q.map (fun z => z.1 n) = finiteLaw (k n)) ∧ Q.map Prod.snd = T.law

/-- The data of the outside of the hole, exact and not only in the limit: its volume does not depend on the filling, and
the limit path and the samples of the other jumps are functions of `Out`. -/
def OpenStep.Exterior (O : OpenStep Ω) (T : TreeSpace Ω)
    (pick : S07.CornerPath → Option ℕ) (k : ℕ → ℕ) : Prop :=
  (∃ N : ℕ → O.Out → ℕ, (∀ n, Measurable (N n)) ∧
    ∀ᵐ o ∂O.law, ∀ n,
      (N n o + O.per n o) % 2 = k n % 2 ∧
      ∀ C : FDisk, C.1.1 = O.per n o →
        (O.fill n o C).1.1 = k n ∧
        S03.diskVolume (O.fill n o C).1.2 = N n o + S03.diskVolume C.1.2) ∧
  ∃ (v : O.Out → S07.CornerPath) (ξ : O.Out → ℕ → Ω),
    Measurable v ∧ (∀ j, Measurable fun o => ξ o j) ∧
    ∀ᵐ z ∂O.law.prod T.law,
      T.path (O.tree z.1 z.2) = v z.1 ∧
      ∀ j, pick (v z.1) ≠ some j → T.shift j (O.tree z.1 z.2) = ξ z.1 j

/-- **C3, p. 73, one step of the coupling with at most one open piece.** Paths by `UniformStart`, then the matched pieces by
the kernels of the hypothesis, one kernel for each INTEGER perimeter; given the paths the pieces are fresh on both
sides. Failures are made summable by one more subsequence (measurable hulls of the bad sets). The sample is
rebuilt from path, shifts and noise (this uses that `Ω` is standard Borel). `pick = none` gives the coupling, a chosen
jump the reservoir.
from: UniformStart, FiniteFresh, ExplorationExists, TailSmall, S03.U3_ringConcentration (large child at a small increment),
P191.noise. -/
def StepOpen : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ d, Coupled T d →
    ∀ pick : S07.CornerPath → Option ℕ, Measurable pick →
      (∀ᵐ v ∂S07.uniformSplitLaw 1, ∀ j, pick v = some j → (S07.jumpEnumeration v j).isSome) →
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∃ ι : ℕ → ℕ, StrictMono ι ∧
        ∃ O : OpenStep Ω, O.Valid T d pick (k ∘ ι) ∧ O.Exterior T pick (k ∘ ι) ∧
          ((∀ ε > 0, ∀ᶠ p in atTop,
            P191.CoupledUpTo ε (finiteLaw p) T.law (FullNear T d ε)) →
            O.Resolved T d pick)

/-- **C3′**, the form for the induction (short). from: StepOpen with `pick = none`, independent fillings. -/
def StepCoupling : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ d, Coupled T d →
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ Q, SequenceCoupling T (k ∘ ι) Q ∧ ∀ᵐ z ∂Q, ∃ L : LevelData, L.x = z.1 ∧ Level T z.2 L ∧
        LateSmall T z.2 L ∧
        ∀ j, (T.piece z.2 j).isSome → ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (L.child j n) (T.shift j z.2)

/-- **C4, pp. 76–78, Lemma 5.14 for the vertices of the disks.** Along one more subsequence equal vertices have equal limit
labels, simultaneously for all sequences of occurrences.
from: ExplorationExists, FiniteFresh, S09.U5_14b, S03.E3_3; pointwise P187.Good, Good.consistent, Good.terminal, and
P187.exists_good once more with a RANDOM split (bounds in probability for a fixed split, then integrate). S09.L5_14 itself has one
deterministic split and does not apply. Offsets there are counted from the target through the left side: use mirror images. -/
def StepConsistency : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ (k : ℕ → ℕ) (Q),
    SequenceCoupling T k Q → (∀ᵐ z ∂Q, ∃ L : LevelData, L.x = z.1 ∧ Level T z.2 L) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂Q, ∀ L : LevelData, L.x = z.1 → Level T z.2 L →
      Consistent T z.2 (L.sub s)

/-- **C5, p. 82.** Near areas of the pieces imply near total areas: the total is at least the sum over finitely
many pieces, the sums tend to the area of the limit disk, and both have the same limit law.
from: S03.L3_5, S04.U4_3_intrinsic_version (area law), ExplorationExists (volumes add), `StepGeometry` (areas add);
method S09.U5_17a (P186). -/
def StepArea : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ (k : ℕ → ℕ) (Q),
    Tendsto k atTop atTop → SequenceCoupling T k Q →
    (∀ᵐ z ∂Q, ∃ L : LevelData, L.x = z.1 ∧ Level T z.2 L ∧ ∀ j, (T.piece z.2 j).isSome →
      Tendsto (fun n => finiteArea (L.child j n)) atTop (𝓝 (T.disk (T.shift j z.2)).totalArea)) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂Q,
      Tendsto (fun n => finiteArea (z.1 (s n))) atTop (𝓝 (T.disk z.2).totalArea)

/-- **C6, the step of the induction** (glue; no new mathematics).
from: CapSphere, StepCoupling, StepConsistency, StepArea, LevelMap, LevelLifts, NearHomeomorphism, LevelNear, LevelTree, NearMeasurable. -/
def InductionStep : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ d, Coupled T d → Coupled T (d + 1)

/-- **The coupling of one disk, everything resolved** (Propositions 5.16 and 5.17 for one disk, pp. 79–82).
from: coupled_all (Start, InductionStep), TreeMesh, S09.WeakAreaTransfer (P186), NearMeasurable. -/
def DiskTheorem : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → ∀ d, ∀ ε > 0,
    ∀ᶠ k in atTop, P191.CoupledUpTo ε (finiteLaw k) T.law (FullNear T d ε)

theorem coupled_all [StandardBorelSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T)
    (h0 : Start)
    (hs : InductionStep) (d : ℕ) : Coupled T d := by
  induction d with
  | zero => exact h0 Ω T hT
  | succ d ih => exact hs Ω T hT d ih

end CriticalFK.S48
