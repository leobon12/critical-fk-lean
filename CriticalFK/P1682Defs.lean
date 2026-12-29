import CriticalFK.P1630Defs
import CriticalFK.P881Defs
import CriticalFK.P1674
import CriticalFK.P1675
import CriticalFK.P1677
import CriticalFK.P1679
import CriticalFK.P1680
import CriticalFK.P1681

/-! P1682: vocabulary for `P1630.Gap1`. Every first coordinate of a chart is an ITEM of one caller. Apart from the cuts of rings by marks an item is an
integer combination of side lengths at cuts of its caller, of the source, and of things seen above the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1645 P1680 P1681

/-! ## Addresses -/

/-- `B` is `A` or lies below `A` in the tree of the two sides (the two roots are `[]` and `[0]`). -/
def Below (A B : S12.Address) : Prop := (P661.sideOf A).1 = (P661.sideOf B).1 ∧ (P661.sideOf A).2 <+: (P661.sideOf B).2

/-- Paths and sources at some addresses of BOTH sides. -/
def lims (L : PrimaryLimit) {N : ℕ} (as : Fin N → S12.Address) : P1679.Vals N :=
  fun i => (pathAt L (as i), L.sources (Encodable.encode (as i)))

/-- What is given for the address `A`: the values at `as`, the length of the central loop, the length at `A`. -/
abbrev Given (N : ℕ) := P1679.Vals N × ℝ × ℝ

def given (L : PrimaryLimit) (A : S12.Address) {N : ℕ} (as : Fin N → S12.Address) : Given N :=
  (lims L as, L.perimeter [], L.perimeter A)

/-- **Source and path at an address, given everything which is not below it, on both sides.** The same form as `P1645.ChainLaw`, where only the strict
ancestors are given. -/
def BranchLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p → ∀ (A : S12.Address) (N : ℕ) (as : Fin N → S12.Address),
    (∀ i, ¬ Below A (as i)) →
    let src := fun ω => (p.limit ω).sources (Encodable.encode A)
    let up := fun ω => given (p.limit ω) A as
    AEMeasurable up p.law ∧ AEMeasurable src p.law ∧ AEMeasurable (fun ω => pathAt (p.limit ω) A) p.law ∧
    p.law.map (fun ω => (up ω, src ω)) ≪ (p.law.map up).prod seedLaw ∧
    p.law.map (fun ω => ((up ω, src ω), pathAt (p.limit ω) A)) ≪
      ((p.law.map fun ω => (up ω, src ω)).prod (S07.uniformSplitLaw 1)).map fun q => (q.1, P661.limPath q.2 q.1.1.2.2)

/-! ## Items -/

/-- The first coordinates of a chart: side change of a sweep, bridge number, outer slice of a ring, source of a birth, target of a caller. The numbers
are numbers of requests. -/
inductive Item where
  | sweep (i : ℕ) (s : F14.Side)
  | bridge (i : ℕ)
  | ring (i : ℕ)
  | source (n : S12.Address)
  | target (n : S12.Address)

/-- The mark which the target of a caller reads. -/
def targetKey (x : PalmSample) (n : S12.Address) : BirthMark := (poolBirth x n, (targetPoolIndex x n).getD 0 + 1)

/-- Number of a cut of the ring of the request `i`. -/
def cutNum (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) (t : MosaicTime) : ℤ := (⌊(ringLen x P h m i : ℝ) * mosaicTime m t⌋₊ : ℕ)

/-- Both sides together at a time of a caller. -/
def both (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) : ℤ :=
  (sideLen x n (requestStep x P (mosaicRequests h) m n t) .left : ℤ) + sideLen x n (requestStep x P (mosaicRequests h) m n t) .right

def Item.num (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Item → ℤ
  | .sweep i s => match (mosaicRequests h)[i]? with
    | some (.sweep n t u) => (sideLen x n (requestStep x P (mosaicRequests h) m n u) s : ℤ) - sideLen x n (requestStep x P (mosaicRequests h) m n t) s
    | _ => 0
  | .bridge i => match (mosaicRequests h)[i]? with
    | some (.bridge n _) => both x P h m n (.beforeJump i) - both x P h m n (.afterJump i) - 2
    | _ => 0
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.face n _) => both x P h m n (.afterJump i) - both x P h m n (.beforeJump i) + 2
    | some (.chunk _ _ t u) | some (.central t u) => cutNum x P h m i u - cutNum x P h m i t
    | _ => 0
  | .source n => sourceAt x n
  | .target n => birthMarkValue x (targetKey x n)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The item belongs to the chart: its request is of the right kind; a source belongs to a birth which some request needs; a target to a caller of a request
whose pool has a target. -/
def Item.Ok (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) : Item → Prop
  | .sweep i _ => ∃ n t u, (mosaicRequests h)[i]? = some (.sweep n t u)
  | .bridge i => ∃ n ε, (mosaicRequests h)[i]? = some (.bridge n ε)
  | .ring i => ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true
  | .source n => (∃ r ∈ mosaicRequests h, n <+: r.address) ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j z.1) n = some c ∧ c.fresh = true
  | .target n => (∃ r ∈ mosaicRequests h, r.address = n) ∧ ∀ᶠ j in atTop, (mosaicCaller (p.finite j z.1) n).isSome ∧ (targetPoolIndex (p.finite j z.1) n).isSome

/-! ## What belongs to one caller -/

/-- One line of side readings: coefficient, side, cut. -/
abbrev Lows := List (ℤ × F14.Side × MosaicTime × MosaicTime)

def at1 (a : ℤ) (s : F14.Side) (t : MosaicTime) : ℤ × F14.Side × MosaicTime × MosaicTime := (a, s, t, t)
def atBoth (a : ℤ) (t : MosaicTime) : Lows := [at1 a .left t, at1 a .right t]

/-- `1` for a slice which ends at the end of the ring. -/
def stopCoeff (t u : MosaicTime) : ℤ := (if u = .stop then 1 else 0) - (if t = .stop then 1 else 0)

/-- The coefficient of the mark number `k` in a slice: `1` if it is the end, `-1` if it is the start. -/
def sliceCoeff (k : ℕ) (t u : MosaicTime) : ℤ := (if ∃ lo hi, u = .mark lo hi k then 1 else 0) - (if ∃ lo hi, t = .mark lo hi k then 1 else 0)

/-- `e` times what the item reads on the path of the caller `n`: side lengths at cuts. For a ring the marks are taken away: only a slice which ends at the
end of the ring counts, with the whole ring. -/
def ownOf (h : ℕ) (n : S12.Address) (e : ℤ) : Item → Lows
  | .sweep i s => match (mosaicRequests h)[i]? with
    | some (.sweep n' t u) => if n' = n then [at1 e s u, at1 (-e) s t] else []
    | _ => []
  | .bridge i => match (mosaicRequests h)[i]? with
    | some (.bridge n' _) => if n' = n then atBoth e (.beforeJump i) ++ atBoth (-e) (.afterJump i) else []
    | _ => []
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.face n' _) => if n' = n then atBoth e (.afterJump i) ++ atBoth (-e) (.beforeJump i) else []
    | some (.chunk n' _ t u) => if n' = n then atBoth (e * stopCoeff t u) (.afterJump i) ++ atBoth (-(e * stopCoeff t u)) (.beforeJump i) else []
    | _ => []
  | _ => []

/-- All side readings of the caller `n` in a combination of items; `c` are the coefficients of the two starting lengths (they come from the target). -/
def own (h : ℕ) (n : S12.Address) (c : F14.Side → ℤ) (l : List (ℤ × Item)) : Lows :=
  [at1 (c .left) .left .start, at1 (c .right) .right .start] ++ l.flatMap fun q => ownOf h n q.1 q.2

/-- Coefficient of the mark number `k` in a combination of items. -/
def markCoeff (h : ℕ) (l : List (ℤ × Item)) (k : ℕ) : ℤ :=
  (l.map fun q => match q.2 with
    | .ring i => match (mosaicRequests h)[i]? with
      | some (.chunk _ _ t u) | some (.central t u) => q.1 * sliceCoeff k t u
      | _ => 0
    | _ => 0).sum

/-- Coefficient of the central loop in a combination of items without marks. -/
def loopCoeff (h : ℕ) (l : List (ℤ × Item)) : ℤ :=
  (l.map fun q => match q.2 with
    | .ring i => match (mosaicRequests h)[i]? with
      | some (.central t u) => q.1 * stopCoeff t u
      | _ => 0
    | _ => 0).sum

/-- The caller whose path the item reads. The central ring has none, a source and a target do not count here. -/
def Item.On (h : ℕ) (n : S12.Address) : Item → Prop
  | .sweep i _ | .bridge i => ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n
  | .ring i => (∃ ε, (mosaicRequests h)[i]? = some (.face n ε)) ∨ ∃ ε t u, (mosaicRequests h)[i]? = some (.chunk n ε t u)
  | _ => False

def Item.Central (h : ℕ) : Item → Prop
  | .ring i => ∃ t u, (mosaicRequests h)[i]? = some (.central t u)
  | _ => False

/-- The value of a list of side readings on a path cancels except for the starting values. -/
def Gone (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (c : Lows) (d : ℤ) : Prop :=
  Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => limLow h m w (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2) (fun s => sideVal w s 0) d

/-! ## Values in the limit tree -/

/-- Parts at addresses, and a multiple of the length of the central loop. -/
abbrev Tree := ℤ × List (S12.Address × Lv)

def treeVal (h : ℕ) (m : MosaicMarks) (L : PrimaryLimit) (C : Tree) : ℝ :=
  C.1 * L.perimeter [] + (C.2.map fun q => lvVal h m (pathAt L q.1) (L.sources (Encodable.encode q.1)) q.2).sum

end CriticalFK.P1682
