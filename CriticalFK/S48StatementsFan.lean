import CriticalFK.S48DefsFan
import CriticalFK.S48StatementsStep

/-! S48, the exploration trees on the glued sphere. The last
statement is what `I01.IsPrimaryExtraction` asks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- **T1, rerooting.** A critical disk does not see its root; finite (`I01.reroot`) and limit.
from: S03.L3_2, S03.E3_3 (counting); S04.U4_1_marking at γ = 2, S04.L4_4_labels, S05.RootInvariant. -/
def RootsFree : Prop :=
  (∀ k i : ℕ, ((S03.criticalDisk k).map fun D => (I01.reroot D i).getD D) = S03.criticalDisk k) ∧
  ∀ u : ℝ, AEMeasurable (turn u) unitLaw ∧ unitLaw.map (turn u) = unitLaw

/-- **T2.** The limit fan. At a child the disk is given, and the exploration is drawn again from its conditional law given the disk and
the event that the target is eligible; the target is read from the list of the birth.
from: RootsFree, conditional laws on standard Borel spaces, S08.P5_11a (eligible windows have positive length or are empty). -/
def FanExists : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), IsDiskTree T → TargetFree T →
    ∀ w : Option (ℝ × ℝ), (∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) →
      ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (Φ : FanSpace T Z), Φ.start = w ∧ IsFan Φ

/-- **T2′, jump ranks.** Almost surely the actual jumps have pairwise different absolute sizes and there are infinitely many.
This prevents `bySize` from repeatedly returning its fallback at missing ranks.
owner: needs an owner.
from: S07.L5_1, S07.D5_2 (enumeration), the diffuse Cauchy jump kernel and its infinite activity;
compensation/local absolute continuity for the corner transform (P156Jumps and the P156 jump-kernel route). -/
def FanJumpSizes : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ᵐ v ∂S07.cornerLaw z,
    Set.InjOn (S07.jumpSize v) {n | (S07.jumpEnumeration v n).isSome} ∧
    {n | (S07.jumpEnumeration v n).isSome}.Infinite

/-- All steps of `b`, seen from `a`, are negative. -/
def Negative {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (z : Z)
    (a b : List ℕ) : Prop := ∀ c, c ≠ [] → c <+: b → Φ.positive z (a ++ c) = false

/-- **T3a, power sums.** Negative descendants below every node have summable p-th powers, with any integrable disk weight.
owner: P653 (replaces FanLengths).
from: S07.L5_8a, S07.L5_8b (OffspringBounds, including every split; proved, P156), S07.L5_1,
the Cauchy jump rates and compensation (P156Jumps, P156Comp.comp_test), RootsFree (limit half), FanJumpSizes,
TargetFree, IsRedraw and the product clause of IsDiskTree (through IsFan).

Proof in words (of `FanPowers`; branch lengths follow with g = 1). Fix `p < 2` with `c := contractionDrift p > 0` (`S07.L5_8a`, proved, P156). For a split `θ` let `τ(θ) = E_{cornerLaw(θ,1-θ)} integratedPower p > 0`.
1. *One cell.* `S07.L5_8b` holds for EVERY split, not only for the uniform one (fourth clause of `OffspringBounds`): `E_θ Σ_{negative jumps} size^p ≤ 1 - c τ(θ)`. Hence no density of the target enters, however small the window is.
2. *Target.* Given the paths above a cell, its target is uniform on its window `W`: entries of the list before the target of the parent were not in the window of the parent, the child window does not contain the target of the parent, the later entries are fresh.
   Given the target the path has the law `cornerLaw(θ,1-θ)`, because the disk at each address has the law `unitLaw`, independent of the paths above and of all numbers (`TargetFree`, `IsRedraw`, product clause of `IsDiskTree`; at a fresh birth `RootsFree`, second half). Write `τ(W)` for the mean of `τ` over `W`.
3. *Sum.* Start at any node with any window. `m_d` = expected sum of `size^p` over the negative descendants after `d` steps. By 1 and 2 `m_{d+1} ≤ m_d - c E Σ size^p τ(W)`, so `Σ_d E Σ_{|a|=d} size^p τ(W_a) ≤ 1/c`.
4. *Windows away from 0 and 1.* For `z = (θ,1-θ)` and `t = t₀ min(θ,1-θ)` the raw pair stays within a factor 2 of `z` up to `t` with probability ≥ 1/2 (scaling); the density of `IsCornerTransform` is ≥ 1/4 there. So `τ(θ) ≥ c₁ min(θ,1-θ)`,
   and `τ(W) ≥ η(ε₀) > 0` unless `W ⊂ (0,ε₀]` or `W ⊂ [1-ε₀,1)`.
5. *Windows at the ends.* Let `W = (lo,hi) ⊂ (0,ε₀]`. With probability 1/2 the target `θ` is in the upper half of `W`, so `hi - θ ≤ θ`. Up to time `t₀θ` the right side `R` is near 1 and `L ≤ 2θ` with probability ≥ c₂. A jump of `R` down to `r' ∈ [θ,2θ]` has rate
   ≥ `∫_θ^{2θ} (r'+L)⁻² / 4 dr' ≥ c₃/θ`. So the EXPECTED number of these jumps is ≥ c₄, uniformly in `W`. Such a child has size ≥ 1/2 and the positions from `θ + r' ≥ hi` on: nothing of `W` is left, it is a fresh birth (`Rim.pass`: `lo < hi` fails).
   Hence `E Σ_{fresh negative children} size^p ≥ p₀ > 0`. Mirror image at 1.
6. *End.* A fresh child has the whole window, `τ(whole) = τ* > 0`. By 3 and 5: `p₀ Σ_d E Σ_{|a|=d, W_a at an end} size^p ≤ Σ_d E Σ_{fresh, |a|=d+1} size^p ≤ 1/(c τ*)`, and the other cells give `≤ 1/(c η)`. So `Σ_d m_d ≤ C`, the same `C` for all start windows.
   The disk at a cell is independent of sizes and signs above it, so the weight `g` only multiplies by `∫ g ∂unitLaw`. Countably many start nodes `a`.
-/
def FanPowers : Prop :=
  ∃ p : ℝ, 1 < p ∧ p < 2 ∧ ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ →
    ∀ g : LoopDisk → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂unitLaw ≠ ⊤ →
      ∀ᵐ z ∂Φ.law, ∀ a : List ℕ, ∑' b : List ℕ,
        (if Negative Φ z a b then ENNReal.ofReal (Φ.sizeFrom z a b ^ p) * g (T.disk (Φ.node z (a ++ b))) else 0) ≠ ⊤

/-- **T3, p. 110.** For each `ε` only finitely many cells of the fan have diameter at least `ε`. (Cells are nested, each node has finitely many
large children, and no branch keeps a large diameter.) This is Lemma 6.8 for the fan. TreeMesh does not give it: the
targets are conditioned, with densities which are not bounded along a branch.
from: FanPowers, the method of TreeMesh (P485), S06.L4_9, S07.NullTree_finite, S04.L4_4_joint, S04.L4_4_limit, S06.U4_7_whole. -/
def FanMesh : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ →
    ∀ᵐ z ∂Φ.law, ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view z a '' Metric.closedBall 0 1)}.Finite

/-- **T3′.** Nearness to the fan is an event up to null sets, for each finite input. from: the inputs and the method of NearMeasurable. -/
def FanMeasurable : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ →
    ∀ w d ε, 0 < ε → ∀ x : FanInput, NullMeasurableSet {z | FanNear Φ w d ε x z} Φ.law ∧ NullMeasurableSet {z | FanFull Φ d ε x z} Φ.law

/-- **T4, pp. 71, 72.** A caller of I01 runs the exploration of `S48DefsFinite` in its disk, rooted at the source: same split, same word, same
pieces and darts; for every start window `w`. The laws are in FanBranch. So `FiniteFresh`, `UniformStart`, `StepConsistency` and the statements about one level apply to the fan.
from: ExplorationExists, I01.FiniteFanRealization, S08.L5_10a. -/
def CallerExplores : Prop :=
  ∀ (D : S08.Filling) (J : I01.JoinedDisk D.1 D.2), J.Exact → ∀ᵐ u ∂I01.seedsLaw, ∀ w a c, fanFrom J u w a = some c →
    (c.target (seeded J u)).isSome → ∃ (τ : Tape) (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart c.disk.filling.2) (l : _),
      IsReroot E c.disk.filling c.sourceIndex r ∧
      Explores (E, τ) (callerSplit (seeded J u) c) (callerSteps (seeded J u) c) l ∧
      ∀ (i : ℕ) ev, (I01.callerTrace (seeded J u) c)[i]? = some ev → ∃ P, l[i]? = some P ∧ P.filling = ev.child.filling ∧
        ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2, ∀ b, ev.child.dart (σ b) = c.disk.dart (r (P.dart b))

/-- The `m`-th eligible entry of the list of a caller, as a slot of the old rim. -/
def entry {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) (m : ℕ) : Option ℕ :=
  c.targetAt x (Nat.nth (fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible) m)

/-- Two callers in two maps run in the same way. `φ` translates the slot numbers; the lists are compared through their eligible entries,
because a negative child reads a sublist of the list of its ancestor. -/
def SameRun {k k' : ℕ} (x : I01.FiniteSample k) (x' : I01.FiniteSample k') (c : I01.FanCaller (ST1.representative x.1.1))
    (c' : I01.FanCaller (ST1.representative x'.1.1)) (φ : ℕ → ℕ) : Prop :=
  (∃ h : c'.disk.filling = c.disk.filling, ∀ a, I01.sideNumber (c.disk.dart (h ▸ a)) = φ (I01.sideNumber (c'.disk.dart a))) ∧
  c.sourceIndex = c'.sourceIndex ∧ c.fresh = c'.fresh ∧ callerSplit x c = callerSplit x' c' ∧
  callerSteps x c = callerSteps x' c' ∧ c.eligible.Perm (c'.eligible.map φ) ∧
  (∀ m, entry x c m = (entry x' c' m).map φ) ∧
  (c.fresh = true → I01.sourceSeed x.2 c.disk.key = I01.sourceSeed x'.2 c'.disk.key)

/-- Split, word, source number, and for each entry of the list the number (+1) of the detached disk which swallows it (0: none). -/
def rootRecord (w : Option (ℕ × ℕ)) (x : FanInput) : S08.SideLengths × List F14.Step × ℝ × (ℕ → ℕ) :=
  match I01.joinedDisk x.1.2 with
  | none => (⟨0, 0⟩, [], 0, fun _ => 0)
  | some J =>
    let c := startCaller J x.2 w
    (callerSplit (seeded J x.2) c, callerSteps (seeded J x.2) c, I01.sourceSeed x.2 J.interior.key, fun j =>
      sInf {i | ∃ i' ev t, i = i' + 1 ∧ (I01.callerTrace (seeded J x.2) c)[i']? = some ev ∧
        c.targetAt (seeded J x.2) j = some t ∧ t ∈ ev.child.boundary})

/-- Source number and list of the root. -/
def rootNumbers (x : FanInput) : ℝ × (ℕ → ℝ) :=
  match I01.joinedDisk x.1.2 with
  | none => (0, fun _ => 0)
  | some J => (I01.sourceSeed x.2 J.interior.key, I01.targetSeed x.2 J.interior.key)

/-- New clause: given all numbers of the root, the word sees only the split. -/
def WordGivenNumbers (k : ℕ) (w : Option (ℕ × ℕ)) : Prop :=
  (fanLaw k).map rootNumbers = I01.seedLaw.prod (Measure.infinitePi fun _ : ℕ => I01.seedLaw) ∧
  ∀ (A : Set (ℝ × (ℕ → ℝ))) (b : S08.SideLengths) (l : List F14.Step), MeasurableSet A →
    fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} =
      fanLaw k {x | rootNumbers x ∈ A ∧ (rootRecord w x).1 = b} * S08.peelingSequenceLaw b {s | stopWord s = l}

/-- The slots which may be the first target: `i ≤ left + 1 < j` (slot 0 is the active one). -/
def targetIn (k : ℕ) (w : Option (ℕ × ℕ)) : Set (S08.SideLengths × List F14.Step) :=
  {q | (w.getD (0, k)).1 ≤ q.1.left + 1 ∧ q.1.left + 1 < (w.getD (0, k)).2}

/-- **T4′, the branching law of the finite fan.** Split and word have the law of the peeling conditioned on the target in the window; given
the record, the detached disks with their sub-fans are independent fresh inputs, with windows which are functions of split and word.
WordGivenNumbers also gives the joint law with the root source and target numbers; signs and directions agree below each child root.
from: CallerExplores, FiniteFresh, RootsFree, S03.L3_2 (uniqueness), CapSphere (joined disks of the
pieces); seeds carried over key by key. Siblings read disjoint sublists of ONE list, therefore the record tells which child swallows which entry. -/
def FanBranch : Prop :=
  ∃ win : Option (ℕ × ℕ) → S08.SideLengths × List F14.Step → ℕ → Option (ℕ × ℕ),
    ∀ k : ℕ, 2 ≤ k → ∀ w : Option (ℕ × ℕ), (∀ p, w = some p → p.1 < p.2 ∧ p.2 ≤ k ∧ 2 ≤ p.2) →
      WordGivenNumbers k w ∧
      ∃ Q : Measure (FanInput × (ℕ → FanInput)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = fanLaw k ∧
        (fanLaw k).map (fun x => ((rootRecord w x).1, (rootRecord w x).2.1)) = ProbabilityTheory.cond (wordLaw k) (targetIn k w) ∧
        Q.map (fun v => (rootRecord w v.1, v.2)) = (Q.map fun v => rootRecord w v.1).bind (fun q =>
          (Measure.infinitePi fun i => fanLaw (if i < q.2.1.length then ((S08.childPerimeters q.1 q.2.1)[i]?).getD 0 else 0)).map
            (Prod.mk q)) ∧
        ∀ᵐ v ∂Q, ∃ J, I01.joinedDisk v.1.1.2 = some J ∧
          ∀ i ev, (I01.callerTrace (seeded J v.1.2) (startCaller J v.1.2 w))[i]? = some ev → 0 < ev.child.filling.1 →
            ∃ J', I01.joinedDisk (v.2 i).1.2 = some J' ∧ ∃ φ : ℕ → ℕ, ∀ a c',
              fanFrom J' (v.2 i).2 (win w ((rootRecord w v.1).1, (rootRecord w v.1).2.1) i) a = some c' → 0 < c'.disk.filling.1 →
              ∃ c, I01.descendCaller (seeded J v.1.2) (I01.detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev) a = some c ∧
                SameRun (seeded J v.1.2) (seeded J' (v.2 i).2) c c' φ ∧
                (a ≠ [] → c.positive = c'.positive ∧
                  I01.callerDirection (seeded J v.1.2) c = I01.callerDirection (seeded J' (v.2 i).2) c')

/-- **T5**, depth 0: boundary and area, for every start window. from: Start (method), UnpinchedFrame, S09.L5_12_fresh, RootsFree. -/
def FanStart : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), AllCoupled T 0

/-- **T6, the induction for the fan, over all start windows at once.** A negative child with the window `W` is not a fresh fan conditioned on its
first target: its later targets lie in `W` too, and a grandchild without a part of `W` is a birth. It is a fan which STARTS with `W`.
One step for the root: StepCoupling, both sides conditioned on the target in the window (failure at most `(ε + o(1)) / |W|`). The windows
of the children are functions of the paths and converge; the claim at depth `d` is locally uniform in the window, so by compactness of
`|W| ≥ w₀` there is one kernel for each triple (perimeter, i, j). Fresh births: new source, RootsFree. Then one level of cells, with the same
deterministic statements; the order of the children passes to the limit because the jumps have a.s. different sizes (FanJumpSizes).
from: FanBranch, FanExists, FanJumpSizes, CallerExplores, RootsFree, UniformStart, FiniteFresh, TailSmall, S03.U3_ringConcentration, StepConsistency, StepArea,
LevelMap, LevelLifts, NearHomeomorphism, LevelNear, LevelTree (method), FanMeasurable. -/
def FanStep : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω), ∀ d, AllCoupled T d → AllCoupled T (d + 1)

/-- **T7.** One disk with its fan, in ONE frame with all loops, flags and areas. from: FanStart, FanStep, FanMesh, FanMeasurable, S09.WeakAreaTransfer. -/
def FanTheorem : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ d, ∀ ε > 0, ∀ᶠ k in atTop, P191.CoupledUpTo ε (fanLaw k) Φ.law (FanFull Φ d ε)

/-- Two callers in two maps are the same: `f` tells which darts correspond. Orders, sources and all numbers agree. -/
def SameCaller {k k' : ℕ} (x : I01.FiniteSample k) (x' : I01.FiniteSample k') (c : I01.FanCaller (ST1.representative x.1.1))
    (c' : I01.FanCaller (ST1.representative x'.1.1))
    (f : S03.TutteSide (ST1.representative x.1.1) → S03.TutteSide (ST1.representative x'.1.1) → Prop) : Prop :=
  (∃ h : c.disk.filling = c'.disk.filling, ∀ a, f (c.disk.dart a) (c'.disk.dart (h ▸ a))) ∧
  c.sourceIndex = c'.sourceIndex ∧ c.fresh = c'.fresh ∧ c.positive = c'.positive ∧
  callerSplit x c = callerSplit x' c' ∧ callerSteps x c = callerSteps x' c' ∧
  I01.sourceSeed x.2 c.disk.key = I01.sourceSeed x'.2 c'.disk.key ∧
  ∀ j, I01.targetSeed x.2 c.poolKey j = I01.targetSeed x'.2 c'.poolKey j

/-- **T8, the freely mixed pair is two free fans beside a ring.** Under `I01.pairLaw P` the code of the cut has the law `mixedCode P`; the fans of the
two sides are those of the capped disks with independent seeds (the seeds are carried over key by key), and the sign of the central loop is
one more independent fair bit. A side of perimeter 0 has no joined disk and is left out, as are point disks.
from: P191.cut_intensity (summed over the number of edges, `I01.palmWeight` cancels `S03.ringPrefactor`), S03.U3_ring, CapSphere, CallerExplores (the step of a peeling is unique). -/
def MixedCut : Prop :=
  ∀ P : ℝ, 0 < P → ∃ Q : Measure (I01.PalmSample × P191.CutCode × (Bool → I01.Seeds)), IsProbabilityMeasure Q ∧
    Q.map Prod.fst = I01.pairLaw P ∧
    Q.map (fun v => (I01.physicalDirection v.1.2.1 v.1.2.2, v.2)) =
      fairBit.prod ((mixedCode P).prod (Measure.pi fun _ : Bool => I01.seedsLaw)) ∧
    ∀ᵐ v ∂Q, ∃ (b : Bool) (m : S09.SourceLoop ⟨ST4.size v.1.1, v.1.2.1.1⟩)
      (e : S03.TutteSide (ST1.representative v.1.2.1.1.1) ≃ S03.RingDart v.2.1.2.2.1 v.2.1.2.2.2),
      CutDarts ⟨⟨ST4.size v.1.1, v.1.2.1.1⟩, m, b⟩ v.1.2.2 v.2.1 e ∧
      ∀ side : Bool, 0 < (codeDisk v.2.1 side).1 → ∃ J, I01.joinedDisk (codeDisk v.2.1 side).2 = some J ∧
        ∀ a c', capFan J (v.2.2 side) a = some c' → 0 < c'.disk.filling.1 →
          ∃ c, I01.finiteCaller v.1 (sideAddress side a) = some c ∧
            (a ≠ [] → I01.callerDirection v.1.2.1 c = I01.callerDirection (seeded J (v.2.2 side)) c') ∧
            SameCaller v.1.2.1 (seeded J (v.2.2 side)) c c' fun s s' => ∃ d, e s = sideDart v.2.1 side d ∧ J.darts s' = .inl (.inl d)

/-- Finite spatial estimates retained in the pair coupling. The auxiliary `L` only
names limits of the finite nodes and the prescribed closed fan cells; all its other
fields are ignored. Thus no extraction, mosaic limit, or retention conclusion is
assumed. **needs an owner**: the finite observation/mesh transfer is not a named
consequence of the present FanFull statement. Suggested owner P660, using
FanTheorem with FanFull, S09.P5_16 and S09.ObservationComparison (uniform
trunk/frontier/ring observations), S10.P6_7 and S10.L6_8 (finite capture and
cell mesh), and S03.U3_ringConcentration (uniform ring balance). Countable
localization and a further deterministic subsequence make the finite high-probability
estimates eventual almost surely. The Cauchy clause is needed for two-sided limits;
a modulus alone only gives subsequential compactness. The request clause also retains
a positive finite gap from a cutoff avoiding limit jumps, and a detachment time
strictly before the limiting lifetime; these use node-path convergence and the
corner-lifetime law, rather than a spatial modulus alone. -/
def PairSpatialEstimates {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace Y] {T : TreeSpace Ω} (Φ : FanSpace T Z) (law : Measure Y)
    (P : ℕ → ℝ) (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z))
    (e : Y → Bool → S08.SphereClosureMap)
    (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere) : Prop :=
  ∀ L : Y → I01.PrimaryLimit,
    (∀ᵐ y ∂law,
      (∀ a, Tendsto (fun j => I01.finitePrimary (x j y) (P j) (I01.pairAreaUnit (P j)) a)
        atTop (𝓝 ((L y).tree a))) ∧
      ∀ side a, (L y).cell (sideAddress side a) =
        S08.closureExtension (e y side) ''
          (Φ.view ((q y).2 side) a '' Metric.closedBall 0 1)) →
    let p : I01.PrimaryData Y := ⟨law, P, x, L, H⟩
    I01.ExplorationMesh p ∧ I01.PrimaryCellsFill p ∧
      I01.PrimaryRequests p ∧ I01.PrimaryObservationCauchy p

/-- **T9, one placement of the glued sphere** (the statement missing after H07, point 7). For scales `P j → ∞` along a subsequence there is
ONE space with the finite mixed pairs, the limit length with two independent fans, a sphere glued from their two disks, and for each `j`
ONE homeomorphism `H` of the finite sphere onto it with small flags, such that almost surely EVERY caller of both sides becomes near:
length, area, whole cell, birth, direction, source, target list, path. `β` is the sign of the central loop, the bit of both roots. The two frames are glued over the ring as in SidesAlong.
from: FanTheorem, MixedCut, CollarTransfer, BoundaryOrientation, S08.P5_9 (`ScaledCutIdentity`: the limit sphere for total area 1; two FREE disks by
absolute continuity, S04.U4_3_intrinsic_version, S08.U5_9_measurable), P191.exists_glue
(P191Glue), P191.exists_correction, S03.U3_ringConcentration, P191.couple_sequence, P192.ae_map_push. The same witnesses retain PairSpatialEstimates:
FanTheorem must be used with FanFull; P5.16/ObservationComparison, P6.7/L6.8,
ring concentration and the mesh of finite cells supply its four finite clauses. -/
def PairPlacement : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z)) (β : Y → Bool) (e : Y → Bool → S08.SphereClosureMap)
      (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere),
      IsProbabilityMeasure law ∧ (∀ j, Measurable (x j) ∧ law.map (x j) = I01.pairLaw (P (s j))) ∧
      Measurable q ∧ Measurable β ∧ law.map (fun y => (β y, q y)) = fairBit.prod (pairFanLaw Φ) ∧
      (∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (e y) ∧
        (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧ ∀ ε > 0,
        (∀ᶠ j in atTop, ∀ t p p', dist (H y j (ST1.flagInclusion _ t p)) (H y j (ST1.flagInclusion _ t p')) < ε) ∧
        ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, I01.finiteCaller (x j y) (sideAddress side a) = some c ∧
          CallerNear Φ ε (P (s j)) (I01.pairAreaUnit (P (s j))) (q y).1 (x j y).2.1 (H y j)
            (S08.closureExtension (e y side)) c ((q y).2 side) a True) ∧
      PairSpatialEstimates Φ law (P ∘ s) x q e H

/-- **T10, the early part of the extraction of I01**, for all scales. Limit coordinates: tree and labels are read from the two fans (address `[]` blue
root, `[0]` red root), cells are the images of the cells, sources and lists are the numbers of the fans. `route` may be constant: it is a free
field in I01. Law clauses of `S12.D7_1`: independence in IsFan. Joint cylinders: `CallerNear` with path, direction and order of labels.
from: PairPlacement, FanExists (`start = none`), TreeExists, FanMesh, I01.FiniteFanRealization (measurability, prefixes), S07.L5_1 (no jump at a fixed
time). -/
def PairExtraction : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop → ∃ s : ℕ → ℕ, StrictMono s ∧
    ∃ (Y : Type) (_ : MeasurableSpace Y) (x : I01.PrimaryData Y), x.scale = P ∘ s ∧ I01.IsPrimaryExtraction x

/-- Exactly the two clauses named by H07, from the extraction. -/
theorem cells_and_labels (h : PairExtraction) {P : ℕ → ℝ} (h0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (x : I01.PrimaryData Y),
      x.scale = P ∘ s ∧ (∀ j, x.law.map (x.finite j) = I01.pairLaw (x.scale j)) ∧ I01.PrimaryCellComparison x ∧ I01.PrimaryLabels x := by
  obtain ⟨s, hs, Y, m, x, hx, -, h1, -, -, -, -, h2, h3, -⟩ := h P h0 hP
  exact ⟨s, hs, Y, m, x, hx, fun j => (h1 j).2.2, h2, h3⟩

theorem fan_all {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} [StandardBorelSpace Ω] (h0 : FanStart) (hs : FanStep) (d : ℕ) : AllCoupled T d := by
  induction d with
  | zero => exact h0 Ω T
  | succ d ih => exact hs Ω T d ih

end CriticalFK.S48
