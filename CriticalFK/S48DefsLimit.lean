import CriticalFK.S07DefsEndpoints
import CriticalFK.S07DefsRecursion
import CriticalFK.S07DefsRecursiveLaws
import CriticalFK.S09DefsPlacements
import CriticalFK.S09StatementsLabels

/-! S48, continuum side: the critical disk of length 1 with its nested loops, one step of an exploration, and a
probability space with shifts which carries the whole tree. Only properties of the exploration are used, not
its construction: `S05.branchLaw` does not occur. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- A rooted critical disk with its nested loops, inside of the closed unit disc. -/
abbrev LoopDisk := S05.D × ST3.LoopCollection

/-- The critical disk of boundary length 1, root uniform by length, independent nested CLE4. -/
def unitLaw : Measure LoopDisk :=
  (S05.K 2 1).prod (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)

def LoopDisk.area (y : LoopDisk) : Measure ℂ := (y.1.1.2.1 : Measure ℂ)
def LoopDisk.length (y : LoopDisk) : Measure ℂ := (y.1.1.2.2 : Measure ℂ)
def LoopDisk.totalArea (y : LoopDisk) : ℝ := (y.area univ).toReal

/-- The boundary point at the fraction `t` of the length, counterclockwise from the root. -/
def LoopDisk.label (y : LoopDisk) (t : ℝ) : ℂ := S04.boundaryLabel y.length y.1.2 t

/-- A closure map, extended by 0. -/
def ext (φ : S07.ClosureMap) (z : ℂ) : ℂ :=
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then φ ⟨z, h⟩ else 0

/-- `d'` is the disk `d` read in the chart `φ` of a subdomain. -/
def CutDisk (d : S04.DiskState) (φ : ℂ → ℂ) (d' : S04.DiskState) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
  d'.1 = MoT.chg 2 IGBlueprint.quantumStrip
    (fun z => Complex.log (S04.uncayley (φ (S04.compactify z)))) d.1 ∧ d' = S04.diskState 2 d'.1

/-- Boundary length of the disk inside of a loop, read from the field in a chart where the chosen version of the
boundary measure is right (`S09.GoodReading`); 0 if there is none. The disk analogue of `S09.intrinsicLength`. -/
def cutLength (d : S04.DiskState) (η : ST3.Loop) : ℝ :=
  if h : ∃ (φ : ℂ → ℂ) (d' : S04.DiskState), CutDisk d φ d' ∧ S09.GoodReading d'.1 ∧
    (fun z => (OnePoint.some (φ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η
  then ((h.choose_spec.choose.2.2 : Measure ℂ) univ).toReal else 0

/-- One step of an exploration as data: the disk, its exploration, the closure maps of the jump disks (numbered as
in `S07.jumpEnumeration` of the length path) and these disks themselves, scaled to length 1. -/
structure StepData where
  disk : LoopDisk
  branch : S07.Branch S05.D
  shut : ℕ → S07.ClosureMap
  kids : ℕ → LoopDisk

def StepData.path (S : StepData) : S07.CornerPath := S07.branchPath S.branch

/-- The pinch disk which belongs to the jump number `n`. -/
def StepData.piece (S : StepData) (n : ℕ) : Option (S05.PinchDisk S05.D) :=
  match S07.jumpEnumeration S.path n with
  | none => none
  | some j => S07.jumpComponent S.branch j.1 j.2

abbrev StepData.map (S : StepData) (n : ℕ) : ℂ → ℂ := ext (S.shut n)

/-- The heights of an aperture grow counterclockwise around the jump disk for left positive and right negative
jumps, otherwise clockwise (the rule of `S05.pinchChild`; `side = false` is left). -/
def forward (c : S05.PinchDisk S05.D) : Bool := c.side != c.positive

/-- Everything about the piece `n` which the coupling uses (pages 65, 71 to 73, 75). The chart of the piece may be
chosen freely (its disk only has to have the right law), so `kids n` need not be `c.disk`. The last clause is the change
of the length proxy under the chart (`S07.P5_7b`); it does not follow from the agreement of the fields. -/
def PieceGeometry (S : StepData) (n : ℕ) (c : S05.PinchDisk S05.D) : Prop :=
  0 < c.perimeter ∧ MapsTo (S.map n) (Metric.ball 0 1) (Metric.ball 0 1) ∧
  CutDisk S.disk.1.1 (S.map n) (S08.scaleDisk (c.perimeter ^ 2) (S.kids n).1.1) ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    S.map n ((S.kids n).label (if forward c then t else -t)) = c.image (t * c.perimeter)) ∧
  S.disk.area.restrict (S.map n '' Metric.ball 0 1) =
    ENNReal.ofReal (c.perimeter ^ 2) • ((S.kids n).area.restrict (Metric.ball 0 1)).map (S.map n) ∧
  S07.ProxyChange S.disk.1.1 (S08.scaleDisk (c.perimeter ^ 2) (S.kids n).1.1) (S.map n)

/-- The loops of a disk are the boundaries of the positive pieces and the loops of all pieces, with their lengths. -/
def LoopsSplit (S : StepData) : Prop :=
  ∃ e : ({n : ℕ // ∃ c, S.piece n = some c ∧ c.positive = true} ⊕
      (Σ n : {n : ℕ // (S.piece n).isSome}, ST3.Occurrence (S.kids n.val).2)) ≃ ST3.Occurrence S.disk.2,
    (∀ n c, S.piece n.val = some c →
      (ST3.occurrenceLoop (e (.inl n))).trace = OnePoint.some '' (c.image '' Icc 0 c.perimeter) ∧
      cutLength S.disk.1.1 (ST3.occurrenceLoop (e (.inl n))) = c.perimeter) ∧
    ∀ n i c, S.piece n.val = some c →
      (ST3.occurrenceLoop (e (.inr ⟨n, i⟩))).trace = (fun z => OnePoint.some (S.map n.val z)) ''
        {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop i).trace} ∧
      cutLength S.disk.1.1 (ST3.occurrenceLoop (e (.inr ⟨n, i⟩))) =
        c.perimeter * cutLength (S.kids n.val).1.1 (ST3.occurrenceLoop i)

/-- A disk whose boundary labels, area and loops are regular. -/
def RegularDisk (y : LoopDisk) : Prop :=
  y.1.2 ∈ Metric.sphere (0 : ℂ) 1 ∧ S04.CircleLength y.length 1 ∧
  y.area (Metric.ball 0 1)ᶜ = 0 ∧ 0 < y.totalArea ∧ y.2.IsSimpleDisjoint ∧
  ∀ i : ST3.Occurrence y.2, (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1

/-- One step of the exploration, as geometry on one sample. It runs from the root of the disk to a target `x` (P489). -/
def StepGeometry (S : StepData) : Prop :=
  RegularDisk S.disk ∧
  (∃ x ∈ Metric.sphere (0 : ℂ) 1, S.branch.parent = S07.parentComponent (S.disk.1, x) ∧
    S.branch.exploration.geometry.trunk 0 = S.disk.1.2) ∧
  S09.LabelInput S.branch ∧ S07.Polarity S.path ∧ S07.CompletedSimpleTrunk S.branch ∧
  S07.JumpGeometry S.branch ∧ S07.MatchedJumps S.branch ∧ S07.perimeter S.path 0 = 1 ∧
  (∀ n, (S07.jumpEnumeration S.path n).isSome → (S.piece n).isSome) ∧
  (∀ n c, S.piece n = some c → PieceGeometry S n c) ∧
  (∀ n m, n ≠ m → (S.piece n).isSome → (S.piece m).isSome →
    Disjoint (S.map n '' Metric.ball 0 1) (S.map m '' Metric.ball 0 1)) ∧
  (∀ n, (S.piece n).isSome → ∀ u : S07.Occurrence S.path,
    S07.occurrenceImage S.branch u ∉ S.map n '' Metric.ball 0 1) ∧
  (∀ ε > 0, {n | (S.piece n).isSome ∧ ε ≤ Metric.diam (S.map n '' Metric.closedBall 0 1)}.Finite) ∧
  Metric.closedBall 0 1 ⊆ closure (⋃ n ∈ {n | (S.piece n).isSome}, S.map n '' Metric.ball 0 1) ∧
  S.disk.area (Metric.ball 0 1 \ ⋃ n ∈ {n | (S.piece n).isSome}, S.map n '' Metric.ball 0 1) = 0 ∧
  LoopsSplit S

/-- **A probability space with shifts.** At `ω` one sees one step of an exploration; `shift n ω` is the jump disk
number `n` with everything in it, scaled to length 1. Data only. -/
structure TreeSpace (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  disk : Ω → LoopDisk
  branch : Ω → S07.Branch S05.D
  shut : Ω → ℕ → S07.ClosureMap
  shift : ℕ → Ω → Ω

variable {Ω : Type} [MeasurableSpace Ω]

/-- The step seen at `ω`. -/
def TreeSpace.step (T : TreeSpace Ω) (ω : Ω) : StepData :=
  ⟨T.disk ω, T.branch ω, T.shut ω, fun n => T.disk (T.shift n ω)⟩

abbrev TreeSpace.path (T : TreeSpace Ω) (ω : Ω) : S07.CornerPath := (T.step ω).path
abbrev TreeSpace.piece (T : TreeSpace Ω) (ω : Ω) : ℕ → Option (S05.PinchDisk S05.D) := (T.step ω).piece
abbrev TreeSpace.map (T : TreeSpace Ω) (ω : Ω) (n : ℕ) : ℂ → ℂ := (T.step ω).map n

/-- **The tree of critical disks.** Given the length path the shifted samples are independent copies.
"Almost surely" is said on `Ω`. -/
def IsDiskTree (T : TreeSpace Ω) : Prop :=
  IsProbabilityMeasure T.law ∧ Measurable T.disk ∧ Measurable T.path ∧ (∀ n, Measurable (T.shift n)) ∧
  (∀ (n : ℕ) (z : S07.ClosedDisk), Measurable fun ω => T.shut ω n z) ∧
  T.law.map T.disk = unitLaw ∧
  T.law.map (fun ω => (T.path ω, fun n => T.shift n ω)) =
    (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law) ∧
  ∀ᵐ ω ∂T.law, StepGeometry (T.step ω)

/-- What the exploration does not choose: the disk and the place of the target. -/
def ask (T : TreeSpace Ω) (ω : Ω) : LoopDisk × ℝ := (T.disk ω, S07.sidePath (T.path ω) .left 0)

/-- The target is uniform and independent of the disk (H09; it is not a consequence of `IsDiskTree` as far as we know). -/
def TargetFree (T : TreeSpace Ω) : Prop :=
  T.law.map (ask T) = unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- The closed cells of generation `d`, in the closed unit disc of the root. -/
def cells (T : TreeSpace Ω) : ℕ → Ω → Set (Set ℂ)
  | 0, _ => {Metric.closedBall 0 1}
  | d + 1, ω => {K | ∃ n, (T.piece ω n).isSome ∧ ∃ K' ∈ cells T d (T.shift n ω), K = T.map ω n '' K'}

example (T : TreeSpace Ω) (ω : Ω) : cells T 0 ω = {Metric.closedBall 0 1} := rfl

theorem piece_perimeter_pos {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) : 0 < c.perimeter := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact (h n c hc).1

/-- The shifts preserve the law. -/
theorem shift_law {T : TreeSpace Ω} (h : IsDiskTree T) (n : ℕ) : T.law.map (T.shift n) = T.law := by
  obtain ⟨h1, -, h3, h4, -, -, h7, -⟩ := h
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) :=
    h3.prodMk (Measurable.of_eval h4)
  have hs : IsProbabilityMeasure ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := by
    rw [← h7]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h1
  have hu : S07.uniformSplitLaw 1 univ = 1 := by
    have h := hs.measure_univ
    have : (univ : Set (S07.CornerPath × (ℕ → Ω))) = univ ×ˢ univ := univ_prod_univ.symm
    rw [this, Measure.prod_prod] at h
    simpa using h
  have hp : IsProbabilityMeasure (S07.uniformSplitLaw 1) := ⟨hu⟩
  have e := congrArg (Measure.map fun z : S07.CornerPath × (ℕ → Ω) => z.2 n) h7
  rw [Measure.map_map (by fun_prop) hm] at e
  refine e.trans ?_
  have : (fun z : S07.CornerPath × (ℕ → Ω) => z.2 n) = (fun u => u n) ∘ Prod.snd := rfl
  rw [this, ← Measure.map_map (by fun_prop) measurable_snd]
  change (Measure.snd _).map _ = _
  rw [Measure.snd_prod, Measure.infinitePi_map_eval]

end CriticalFK.S48
