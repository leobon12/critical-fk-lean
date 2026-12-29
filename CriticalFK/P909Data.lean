import CriticalFK.P658Contracts
import CriticalFK.P842Assembly
import CriticalFK.P799Defs
import CriticalFK.P908Read

/-! P909: explicit data for the raw coupling of `P658.Gap3`. Finite side: the explicit children `P842.output` with the windows
`P799.windows`. Limit side: all start windows on ONE noise space (`Master`). What is matched at the root is the "rich" record: split, word, source
number, and for each entry of the root list either the detached INHERITED child which swallows it, or (all other entries) its number. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P909
open S48 P658

abbrev Marks := List ℕ → ℕ → ℝ
/-- A start window as a point of a standard Borel space; `false`: a birth. -/
abbrev Start := Bool × ℝ × ℝ

def toStart (s : Start) : Option (ℝ × ℝ) := if s.1 then some s.2 else none
def Valid (s : Start) : Prop := s.1 = true → 0 ≤ s.2.1 ∧ s.2.1 < s.2.2 ∧ s.2.2 ≤ 1

variable {Ω : Type} [MeasurableSpace Ω]

/-- Fans for all start windows on one probability space, with the same numbers. -/
structure Master (T : TreeSpace Ω) where
  N : Type
  space : MeasurableSpace N
  standard : StandardBorelSpace N
  law : Measure N
  node : Start → N → List ℕ → Ω
  marks : N → Marks
attribute [instance] Master.space Master.standard

variable {T : TreeSpace Ω}

def Master.fan (M : Master T) (s : Start) : FanSpace T M.N := ⟨M.law, M.node s, M.marks, toStart s⟩

/-- Each start gives a limit fan; a node is a jointly measurable function of start and noise, and almost surely it does not
change any more when the starts converge. -/
def Master.Good (M : Master T) : Prop :=
  IsProbabilityMeasure M.law ∧ (∀ a, Measurable fun p : Start × M.N => M.node p.1 p.2 a) ∧ Measurable M.marks ∧
  (∀ s, Valid s → IsFan (M.fan s)) ∧
  ∀ (s : Start) (t : ℕ → Start), Valid s → (∀ n, Valid (t n)) →
    (∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart s) (toStart (t n))) →
    ∀ᵐ ν ∂M.law, ∀ a, ∀ᶠ n in atTop, M.node (t n) ν a = M.node s ν a

/-! The limit root. -/

/-- The rim of the child `i` of the root, in coordinates (measurable version). -/
def kid (s : Option (ℝ × ℝ)) (v : S07.CornerPath) (i : ℕ) : P908.Coord :=
  P908.childM [i] (P908.rankM v i) (P908.toCoord (startRim s)) v

/-- The child `i` keeps a part of the root list. -/
def Inherits (s : Option (ℝ × ℝ)) (v : S07.CornerPath) (i : ℕ) : Prop := (kid s v i).1 = []

/-- The start window of the fan below the child `i`. -/
def kidStart (s : Option (ℝ × ℝ)) (v : S07.CornerPath) (i : ℕ) : Start :=
  (decide (Inherits s v i), (P908.ofCoord (kid s v i)).own (kid s v i).2.1, (P908.ofCoord (kid s v i)).own (kid s v i).2.2.1)

/-- One entry of the root list: number (+1) of the inherited child in whose window it lies, or its value. -/
def limitBoard (s : Option (ℝ × ℝ)) (v : S07.CornerPath) (m : ℕ → ℝ) (j : ℕ) : ℕ × ℝ :=
  let e := sInf {i | ∃ i', i = i' + 1 ∧ Inherits s v i' ∧ m j ∈ Ioo (kid s v i').2.1 (kid s v i').2.2.1}
  if e = 0 then (0, m j) else (e, 0)

abbrev LimitRich := S07.CornerPath × ℝ × (ℕ → ℕ × ℝ)

def limitRich {Z : Type} [MeasurableSpace Z] (Φ : FanSpace T Z) (z : Z) : LimitRich :=
  (Φ.path z [], Φ.marks z [] 0, limitBoard Φ.start (Φ.path z []) fun j => Φ.marks z [] (j + 1))

/-- The subtree below the child `i` is the sample `c` (nodes and numbers) of a fan. The numbers agree except for the list of an inherited child:
there only the entries inside of the window agree, in their order, after the change of position. -/
def Sub {Z : Type} [MeasurableSpace Z] (Φ : FanSpace T Z) (z : Z) (i : ℕ) (c : (List ℕ → Ω) × Marks) : Prop :=
  let v := Φ.path z []
  let R := P908.ofCoord (kid Φ.start v i)
  (∀ b, Φ.node z (i :: b) = c.1 b) ∧ (∀ b ≠ [], ∀ k, Φ.marks z (i :: b) k = c.2 b k) ∧ Φ.marks z [i] 0 = c.2 [] 0 ∧
  (¬ Inherits Φ.start v i → ∀ k, Φ.marks z [i] k = c.2 [] k) ∧
  (Inherits Φ.start v i →
    let p := fun j => Φ.marks z [] (j + 1) ∈ Ioo R.lo R.hi
    let q := fun j => c.2 [] (j + 1) ∈ Ioo (R.own R.lo) (R.own R.hi)
    {j | p j}.Infinite ∧ {j | q j}.Infinite ∧
      ∀ n, R.own (Φ.marks z [] (Nat.nth p n + 1)) = c.2 [] (Nat.nth q n + 1))

/-! The finite root. -/

/-- As `limitBoard`: a kept entry shows the detached disk (+1) which swallows it, every other entry its number. -/
def board (w : Window) (x : FanInput) (j : ℕ) : ℕ × ℝ :=
  match I01.joinedDisk x.1.2 with
  | none => (0, 0)
  | some J =>
    let c := startCaller J x.2 w
    let e := sInf {i | ∃ i' ev t, i = i' + 1 ∧ (I01.callerTrace (seeded J x.2) c)[i']? = some ev ∧
      c.targetAt (seeded J x.2) j = some t ∧ (I01.detachedCaller (seeded J x.2) c ev).fresh = false ∧
      t ∈ (I01.detachedCaller (seeded J x.2) c ev).eligible}
    if e = 0 then (0, I01.targetSeed x.2 J.interior.key j) else (e, 0)

abbrev Rich := (S08.SideLengths × List F14.Step) × ℝ × (ℕ → ℕ × ℝ)

def rich (w : Window) (x : FanInput) : Rich :=
  (((rootRecord w x).1, (rootRecord w x).2.1), (rootNumbers x).1, board w x)

/-- Perimeter of the detached disk `i`. -/
def sizeAt (q : S08.SideLengths × List F14.Step) (i : ℕ) : ℕ :=
  if i < q.2.length then ((S08.childPerimeters q.1 q.2)[i]?).getD 0 else 0

/-- Number of the detached disk of rank `i` by size. -/
def pick (q : S08.SideLengths × List F14.Step) (i : ℕ) : ℕ :=
  ((((List.range q.2.length).mergeSort fun a b => decide (sizeAt q a ≥ sizeAt q b)))[i]?).getD 0

/-- Windows for which `P842` is stated. -/
def Fit (k : ℕ) (w : Window) : Prop := 2 ≤ k ∧ P657.ValidWindow k w

/-- The finite window as a start of the limit. -/
def ratio (c : ℕ × Window) : Start :=
  match c.2 with
  | none => (false, 0, 0)
  | some w => (true, (w.1 : ℝ) / c.1, (w.2 : ℝ) / c.1)

variable {Z : Type} [MeasurableSpace Z]

/-- Numbers and areas of all callers to depth `d` with small labels; no frame. -/
def ChildNear (Φ : FanSpace T Z) (w : Window) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ J, I01.joinedDisk x.1.2 = some J ∧ ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, (i : ℝ) < 1 / ε) →
    ∃ c, fanFrom J x.2 w a = some c ∧ Numbers Φ ε x.1.1 (seeded J x.2) c z a (a.length < d) ∧
      |areaUnit x.1.1 * S03.diskVolume c.disk.filling.2 - Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε

theorem childNear_of_fanNear {Φ : FanSpace T Z} {w d ε x z} (h : FanNear Φ w d ε x z) : ChildNear Φ w d ε x z := by
  obtain ⟨F, hF, -, hc⟩ := h
  refine ⟨F.cap, hF, fun a ha hl => ?_⟩
  obtain ⟨c, h1, h2, h3, -, h4⟩ := hc a ha hl
  exact ⟨c, h1, ⟨by simpa only [one_mul] using h2, h4⟩, by simpa only [one_mul] using h3⟩

/-- What the root of a pair of samples has to satisfy for the rank `i`: `q` is split and word at perimeter `k`, `v` the limit path. The detached disk of
rank `i` exists, has nearly the size of the jump of rank `i` and nearly the same window, and its step is near the jump (side, sign, time, heights). -/
def StepNear (s : Option (ℝ × ℝ)) (δ : ℝ) (k : ℕ) (w : Window) (q : S08.SideLengths × List F14.Step) (v : S07.CornerPath) (i : ℕ) : Prop :=
  pick q i < q.2.length ∧ |(sizeAt q (pick q i) : ℝ) / k - S07.jumpSize v (bySize v i)| < δ ∧
  Fit (sizeAt q (pick q i)) (P799.windows w q (pick q i)) ∧
  StartClose δ (toStart (kidStart s v i)) (toStart (ratio (sizeAt q (pick q i), P799.windows w q (pick q i)))) ∧
  ∃ j, S07.jumpEnumeration v (bySize v i) = some j ∧ JumpNear δ k q.1 q.2 (pick q i) v j.1 j.2

/-- The entry `j` is kept by the same child, or it is free on both sides. -/
def BoardNear (q : S08.SideLengths × List F14.Step) (b b' : ℕ × ℝ) : Prop :=
  (b'.1 = 0 ∧ b.1 = 0) ∨ ∃ i, b'.1 = i + 1 ∧ b.1 = pick q i + 1

/-- The roots of a sequence of finite inputs and of a limit fan are matched. -/
structure RootMatch (Φ : FanSpace T Z) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) : Prop where
  size : Tendsto (fun n => (X n).1.1) atTop atTop
  fit : ∀ᶠ n in atTop, Fit (X n).1.1 (w n)
  path : ∀ ε > 0, ∀ᶠ n in atTop, PathNearLate ε (X n).1.1 (rich (w n) (X n)).1.1 (rich (w n) (X n)).1.2 (Φ.path z [])
  source : ∀ ε > 0, ∀ᶠ n in atTop, |(rich (w n) (X n)).2.1 - Φ.marks z [] 0| < ε
  step : ∀ i, ∀ δ > 0, ∀ᶠ n in atTop, StepNear Φ.start δ (X n).1.1 (w n) (rich (w n) (X n)).1 (Φ.path z []) i
  board : ∀ j, ∀ᶠ n in atTop, BoardNear (rich (w n) (X n)).1 ((rich (w n) (X n)).2.2 j) ((limitRich Φ z).2.2 j)
  free : ∀ j, ((limitRich Φ z).2.2 j).1 = 0 → ∀ ε > 0, ∀ᶠ n in atTop,
    |((rich (w n) (X n)).2.2 j).2 - ((limitRich Φ z).2.2 j).2| < ε

/-- Root and all children are matched: the children on the finite side are the explicit ones of `P842`, on the limit side fans of `M`. -/
def Linked (Φ : FanSpace T Z) (M : Master T) (d : ℕ) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) : Prop :=
  RootMatch Φ X w z ∧ ∃ (A : ℕ → P842.Tapes) (ν : ℕ → M.N),
    (∀ n, P842.GoodSeeds (X n).2 ∧ (∀ i, P842.GoodSeeds (P842.rawTapes (w n) (X n, A n) i)) ∧
      ∀ i, P657.DenseSeeds (P842.childTapes (w n) (X n) (P842.rawTapes (w n) (X n, A n)) i)) ∧
    (∀ i, Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) (ν i), M.marks (ν i))) ∧
    ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ChildNear (M.fan (kidStart Φ.start (Φ.path z []) i))
      (P799.windows (w n) (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)) d ε
      ((P842.output (w n) (X n, A n)).2 (pick (rich (w n) (X n)).1 i)) (ν i)

end CriticalFK.P909
