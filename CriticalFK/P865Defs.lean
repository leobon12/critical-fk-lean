import CriticalFK.P550Support
import CriticalFK.P872Owner

/-! P865: the normal form of a schedule for which every terminal size is affine on EVERY
realization of the code. `Chained`: the requests of one caller follow each other by their very
syntax. `Named`: bridge children of one caller use one cutoff. `Linked`: the chart code itself
shows into which child a ring slice runs. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P865
open I01 P873

abbrev Expr (c : FiniteChartCode) :=
  S12.SlotExpression c.key.schema.first.length c.key.schema.chunks
abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- Ring slices of a caller (not of the central ring). -/
def isRing : MosaicRequest → Bool
  | .face _ _ | .chunk _ _ _ _ => true
  | _ => false
def isBridge : MosaicRequest → Bool
  | .bridge _ _ => true
  | _ => false

/-- The caller `a` is served without a gap from its start up to the time `t`: by the sweeps with
the numbers `S` and by jumps, one request `J` for each designated step. Every piece begins
literally where the one before it ends. -/
inductive Chained (q : MosaicRequests) (a : S12.Address) : MosaicTime → List ℕ → List ℕ → Prop
  | nil : Chained q a .start [] []
  | sweep {t u S J i} : Chained q a t S J → q[i]? = some (.sweep a t u) → Chained q a u (i :: S) J
  | jump {S J i r} : Chained q a (.beforeJump i) S J → q[i]? = some r → r.isJump = true →
      r.address = a → Chained q a (.afterJump i) S (i :: J)

/-- A chain which ends in a terminal. -/
def Served (q : MosaicRequests) (a : S12.Address) (S J : List ℕ) : Prop :=
  ∃ (i : ℕ) (t : MosaicTime), q[i]? = some (MosaicRequest.terminal a t) ∧ Chained q a t S J

/-- `a` is `n` or a descendant of `n` (names of `child`). -/
def Under (n a : S12.Address) : Prop := Relation.ReflTransGen (fun u v => ∃ s, v = child u s) n a

/-- Some request belongs to the disk `n` or to a descendant. -/
def Occurs (q : MosaicRequests) (n : S12.Address) : Prop :=
  ∃ r ∈ q, ¬ IsCentral r ∧ Under n r.address

def Chains (c : FiniteChartCode) : Prop :=
  ∀ n, Occurs (reqs c) n → ∃ S J, Served (reqs c) n S J

/-- The number of a child of the kind `face` above the cutoff `κ` of the rank `ρ`. -/
def kid (face : Bool) (κ : ℚ) (ρ : ℕ) : ℕ := Encodable.encode (face, κ, ρ)

/-- One cutoff for all bridge children of one caller, and as many of them as designated bridges. -/
def Names (c : FiniteChartCode) : Prop :=
  ∀ n S J, Served (reqs c) n S J → ∃ (κ : ℚ) (ranks : List ℕ), ranks.Nodup ∧
    ranks.length = (J.filter fun i => ((reqs c)[i]?.map isBridge).getD false).length ∧
    ∀ s, ((∃ κ' ρ, Encodable.decode (α := Bool × ℚ × ℕ) s = some (false, κ', ρ)) ∧ Occurs (reqs c) (child n s)) ↔
      ∃ ρ ∈ ranks, s = kid false κ ρ

/-- On every realization the inner side of the ring slice number `i` and a consumer below the
child `s` have a common occurrence. -/
def Touches (c : FiniteChartCode) (i : ℕ) (d : S12.Address) : Prop :=
  ∃ (i' : ℕ) (r : MosaicRequest) (y : ℕ), (reqs c)[i']? = some r ∧ ¬ IsCentral r ∧ Under d r.address ∧
    ∀ x P m, c.Realized x P m → ∃ a b l, (l,a) ∈ chartInterface x P c.key.requests m (i,true,1) ∧
      (l,b) ∈ chartInterface x P c.key.requests m (i',false,y)

/-- Numbers of all ring slices of the caller `n`. -/
def rings (q : MosaicRequests) (n : S12.Address) : Finset ℕ :=
  (Finset.range q.length).filter fun i => ∃ r, q[i]? = some r ∧ isRing r = true ∧ r.address = n

/-- Numbers of all slices of the central ring. -/
def centrals (q : MosaicRequests) : Finset ℕ :=
  (Finset.range q.length).filter fun i => ∃ r, q[i]? = some r ∧ IsCentral r

def pieceAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : Option (MosaicPiece x) :=
  q[i]?.map fun r => readMosaicPiece x P q m i r

def outerAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℤ :=
  ((pieceAt x P m q i).map fun p => (p.outerCount : ℤ)).getD 0
def innerAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℤ :=
  ((pieceAt x P m q i).map fun p => (p.innerCount : ℤ)).getD 0
def firstAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ :=
  ((pieceAt x P m q i).map (·.first)).getD 0

/-- Every ring slice is linked with a child, or its inner side is empty on all realizations. -/
def Links (c : FiniteChartCode) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r → isRing r = true →
    (∃ s, Touches c i (child r.address s)) ∨
      ∀ x P m, c.Realized x P m → innerAt x P m (reqs c) i = 0

theorem pieces_get (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) :
    (finiteMosaicPieces x P h m)[i]? = pieceAt x P m (mosaicRequests h) i := by
  simp [finiteMosaicPieces, pieceAt, List.getElem?_zipIdx, Function.comp_def]

/-- Where a disk comes from. -/
inductive Source where
  | blue
  | red
  | bridge (i : ℕ)
  | ring (C : Finset ℕ)

/-- The disk of the caller `a` is born from the source, on this realization. -/
def Source.At (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (a : S12.Address) : Source → Prop
  | .blue => a = []
  | .red => a = [0]
  | .bridge i => ∃ d n ε p e, mosaicCaller x a = some d ∧ q[i]? = some (.bridge n ε) ∧
      pieceAt x P m q i = some p ∧ p.events = [e] ∧ (mosaicTrace x n)[p.first]? = some e ∧ d.disk = e.child
  | .ring C => ∃ d n l e side runs, mosaicCaller x a = some d ∧ (mosaicTrace x n)[l]? = some e ∧
      e.step = .face side runs ∧ d.disk = e.child ∧ (∃ i ∈ rings q n, firstAt x P m q i = l) ∧
      C ⊆ (rings q n).filter (fun i => firstAt x P m q i = l) ∧
      ∀ i ∈ (rings q n).filter (fun i => firstAt x P m q i = l), i ∉ C → innerAt x P m q i = 0

/-- One source for all realizations. -/
def Births (c : FiniteChartCode) : Prop :=
  ∀ (i : ℕ) (a : S12.Address) (t : MosaicTime), (reqs c)[i]? = some (MosaicRequest.terminal a t) →
    ∃ s : Source, ∀ x P m, c.Realized x P m → s.At x P m (reqs c) a

end CriticalFK.P865
