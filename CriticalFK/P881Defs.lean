import CriticalFK.P553First
import CriticalFK.P532Coordinates

/-! P881: the length ledger of a chart. All quantities are read from the actual
finite pieces; `Walks` and `Births` say how they depend on the free integers.
A normal point is an integer vector (NOT a realization) at which every length
of the whole history is bounded by an absolute constant. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P881
open I01

abbrev Expr (c : FiniteChartCode) :=
  S12.SlotExpression c.key.schema.first.length c.key.schema.chunks
abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests
/-- An integer observed on one finite sample. -/
abbrev Obs := PalmSample → ℝ → MosaicMarks → ℤ

section sample
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
  (z : Ω × MosaicMarks)

def coordY (j : ℕ) : IntVec c.key.schema.first.length :=
  (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y
def coordE (j : ℕ) : IntVec c.key.schema.chunks :=
  (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e
def obsAt (f : Obs) (j : ℕ) : ℤ := f (p.finite j z.1) (p.scale j) z.2

/-- The expression e gives the observed integer from some size on. -/
def Reads (f : Obs) (e : Expr c) : Prop :=
  ∀ᶠ j in atTop, obsAt p z f j = e.eval (coordY p c z j) (coordE p c z j)

/-- The value of an observed integer at the formal point (y,0). -/
def ValueAt (f : Obs) (y : IntVec c.key.schema.first.length) (n : ℤ) : Prop :=
  ∃ e, Reads p c z f e ∧ e.eval y 0 = n
end sample

/-- Left and right length of a state; the missing state has lengths zero. -/
def lens {x : PalmSample} (s : Option (PeelState (ST1.representative x.2.1.1.1))) : ℤ × ℤ :=
  (s.map fun w => ((w.frame.left.length : ℤ), (w.frame.right.length : ℤ))).getD (0,0)

def before (c : FiniteChartCode) (i : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ × ℤ :=
  lens (((finiteMosaicPieces x P c.key.requests m)[i]?).bind (·.before))
def after (c : FiniteChartCode) (i : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ × ℤ :=
  lens (((finiteMosaicPieces x P c.key.requests m)[i]?).bind (·.after))
def birth (a : S12.Address) (x : PalmSample) (_ : ℝ) (_ : MosaicMarks) : ℤ × ℤ :=
  lens (mosaicState x a 0)
def stepNumber (c : FiniteChartCode) (i : ℕ) : Obs := fun x P m =>
  (((finiteMosaicPieces x P c.key.requests m)[i]?).map (fun q => (q.first : ℤ))).getD 0
def terminalSize (c : FiniteChartCode) (i : ℕ) : Obs := fun x P m =>
  (slotRowValue c.key x P m (.terminal i)).getD 0

/-- The coordinate with a given key; zero if the key does not occur. -/
def val (c : FiniteChartCode) (Y : IntVec c.key.schema.first.length)
    (k : S12.CoordinateKey) : ℤ :=
  if h : k ∈ c.key.schema.first then
    Y ⟨c.key.schema.first.idxOf k, List.idxOf_lt_length_iff.mpr h⟩ else 0
def disc (c : FiniteChartCode) (e : IntVec c.key.schema.chunks) (r : ℕ) : ℤ :=
  if h : r < c.key.schema.chunks then e ⟨r,h⟩ else 0

def isCentral : MosaicRequest → Bool
  | .central _ _ => true
  | _ => false

/-- Requests number i and i' are slices of the same ring: both of the central
one, or both of the ring opened by the same step of the same caller. -/
def SameRing {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) (i i' : ℕ) : Prop :=
  ∃ r r', (reqs c)[i]? = some r ∧ (reqs c)[i']? = some r' ∧
    r.isChunk = true ∧ r'.isChunk = true ∧ isCentral r = isCentral r' ∧
    (isCentral r = false → r.address = r'.address ∧
      ∀ᶠ j in atTop, obsAt p z (stepNumber c i) j = obsAt p z (stepNumber c i') j)

def ringOf {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) (i : ℕ) : Finset ℕ :=
  (Finset.range (reqs c).length).filter (SameRing p c z i)

/-- Number of outer bases of a ring, and of inner bases. -/
def outerTotal (c : FiniteChartCode) (R : ℕ → Finset ℕ)
    (Y : IntVec c.key.schema.first.length) (i : ℕ) : ℤ :=
  ∑ i' ∈ R i, val c Y (.outer (chunkRank (reqs c) i'))
def innerTotal (c : FiniteChartCode) (R : ℕ → Finset ℕ)
    (Y : IntVec c.key.schema.first.length) (e : IntVec c.key.schema.chunks) (i : ℕ) : ℤ :=
  ∑ i' ∈ R i, (val c Y (.outer (chunkRank (reqs c) i')) + disc c e (chunkRank (reqs c) i'))

/-- One operation in the history of one caller. -/
inductive Op where
  | sweep (i : ℕ)
  | bridge (i : ℕ) (s : F14.Side)
  | ring (i : ℕ) (s : F14.Side)

def Op.isJump : Op → Prop
  | .sweep _ => False
  | _ => True
def Op.index (R : ℕ → Finset ℕ) : Op → Finset ℕ
  | .sweep i | .bridge i _ => {i}
  | .ring i _ => R i

def shift (s : F14.Side) (n : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  match s with
  | .left => (v.1 + n, v.2)
  | .right => (v.1, v.2 + n)

/-- Exact length change (`S08.lengthStep`): a bridge with j slots takes j+2 slots
from its side, a ring with n outer bases adds n-2. -/
def Op.step (c : FiniteChartCode) (R : ℕ → Finset ℕ) (Y : IntVec c.key.schema.first.length)
    (v : ℤ × ℤ) : Op → ℤ × ℤ
  | .sweep i => (v.1 + val c Y (.sweepLeft (sweepRank (reqs c) i)),
      v.2 + val c Y (.sweepRight (sweepRank (reqs c) i)))
  | .bridge i s => shift s (-val c Y (.bridge i) - 2) v
  | .ring i s => shift s (outerTotal c R Y i - 2) v

/-- Lengths after the first n operations, from the lengths v at birth. -/
def run (c : FiniteChartCode) (R : ℕ → Finset ℕ) (Y : IntVec c.key.schema.first.length)
    (ops : List Op) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => v
  | n+1 => match ops[n]? with
    | some o => o.step c R Y (run c R Y ops v n)
    | none => run c R Y ops v n

def Op.Belongs (c : FiniteChartCode) (a : S12.Address) : Op → Prop
  | .sweep i => ∃ t u, (reqs c)[i]? = some (.sweep a t u)
  | .bridge i _ => ∃ ε, (reqs c)[i]? = some (.bridge a ε)
  | .ring i _ => ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true ∧ isCentral r = false ∧ r.address = a

/-- Requests which look at the route of their caller. -/
def explores : MosaicRequest → Bool
  | .terminal _ .start | .central _ _ | .fresh _ => false
  | _ => true
def Active (c : FiniteChartCode) (a : S12.Address) : Prop :=
  ∃ r ∈ reqs c, r.address = a ∧ explores r = true

/-- The history of one caller: its requests in the order of the steps. They leave
no step out, and there is a sweep directly before every designated jump. -/
structure Walk {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) (a : S12.Address) (ops : List Op) : Prop where
  belongs : ∀ o ∈ ops, o.Belongs c a
  once : ∀ (n n' : ℕ) (o o' : Op) (i : ℕ), ops[n]? = some o → ops[n']? = some o' →
    i ∈ o.index (ringOf p c z) → i ∈ o'.index (ringOf p c z) → n = n'
  all : ∀ (i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r → r.address = a → (r.isJump = true ∨ r.isSweep = true) →
    ∃ (n : ℕ) (o : Op), ops[n]? = some o ∧ i ∈ o.index (ringOf p c z)
  spaced : ∀ (n : ℕ) (o : Op), ops[n]? = some o → o.isJump → ∃ m i : ℕ, n = m+1 ∧ ops[m]? = some (.sweep i)
  lengths : ∀ (n : ℕ) (o : Op), ops[n]? = some o → ∀ i ∈ o.index (ringOf p c z), ∀ᶠ j in atTop,
    before c i (p.finite j z.1) (p.scale j) z.2 = run c (ringOf p c z) (coordY p c z j) ops
      (birth a (p.finite j z.1) (p.scale j) z.2) n ∧
    after c i (p.finite j z.1) (p.scale j) z.2 = run c (ringOf p c z) (coordY p c z j) ops
      (birth a (p.finite j z.1) (p.scale j) z.2) (n+1)
  terminal : ∀ i t, (reqs c)[i]? = some (.terminal a t) → t ≠ .start → ∀ᶠ j in atTop,
    let v := run c (ringOf p c z) (coordY p c z j) ops
      (birth a (p.finite j z.1) (p.scale j) z.2) ops.length
    before c i (p.finite j z.1) (p.scale j) z.2 = v ∧
    after c i (p.finite j z.1) (p.scale j) z.2 = v ∧
    obsAt p z (terminalSize c i) j = v.1 + v.2 + 2

def Walks {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) : Prop := ∀ a, Active c a → ∃ ops, Walk p c z a ops

/-- What a disk is born from: the slots cut off by a bridge, or one side of a ring. -/
inductive Source where
  | bridge (i : ℕ)
  | outer (i : ℕ)
  | inner (i : ℕ)

def Source.Valid (c : FiniteChartCode) : Source → Prop
  | .bridge i => ∃ a ε, (reqs c)[i]? = some (.bridge a ε)
  | .outer i | .inner i => ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true
def Source.size (c : FiniteChartCode) (R : ℕ → Finset ℕ)
    (Y : IntVec c.key.schema.first.length) (e : IntVec c.key.schema.chunks) : Source → ℤ
  | .bridge i => val c Y (.bridge i)
  | .outer i => outerTotal c R Y i
  | .inner i => innerTotal c R Y e i

/-- Birth of the callers. The target mark of a caller is a coordinate of its own;
the left length at birth is plus or minus this mark, up to an affine function g
which knows no target mark of an equally long or longer address. -/
def Births {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) : Prop :=
  ∃ t : S12.Address → Fin c.key.schema.first.length,
    (∀ a a', Active c a → Active c a' → t a = t a' → a = a') ∧
    (∀ a, Active c a → ∃ b n, c.key.schema.first[t a] = .freshMark b (n+1)) ∧
    (∀ a, Active c a → ∃ (s : ℤ) (g : Expr c) (k : Source), (s = 1 ∨ s = -1) ∧ k.Valid c ∧
      (∀ a', Active c a' → a.length ≤ a'.length →
        g.compile.first (Pi.single (t a') 1) = 0) ∧
      ∀ᶠ j in atTop,
        let v := birth a (p.finite j z.1) (p.scale j) z.2
        v.1 = s * coordY p c z j (t a) + g.eval (coordY p c z j) (coordE p c z j) ∧
        v.1 + v.2 + 2 = k.size c (ringOf p c z) (coordY p c z j) (coordE p c z j)) ∧
    ∀ i a, (reqs c)[i]? = some (.terminal a .start) → ∃ k : Source, k.Valid c ∧
      ∀ᶠ j in atTop, obsAt p z (terminalSize c i) j =
        k.size c (ringOf p c z) (coordY p c z j) (coordE p c z j)

/-- Every length of the history is bounded at (y,0). The exact values at births
and before jumps matter: with them a translation does not grow with the number
of callers through which a slot is handed on. -/
structure Normal {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) (y : IntVec c.key.schema.first.length) : Prop where
  outer : ∀ i r, c.key.schema.first[i] = .outer r → 0 ≤ y i ∧ y i ≤ 2
  sweep : ∀ i r, c.key.schema.first[i] = .sweepLeft r ∨ c.key.schema.first[i] = .sweepRight r →
    |y i| ≤ 10
  bridge : ∀ i r, c.key.schema.first[i] = .bridge r → y i = 2
  source : ∀ i b, c.key.schema.first[i] = .freshMark b 0 → y i = 0
  ring : ∀ i r, (reqs c)[i]? = some r → r.isChunk = true → outerTotal c (ringOf p c z) y i = 2
  birth : ∀ a, Active c a → ValueAt p c z (fun x P m => (birth a x P m).1) y 0 ∧
    ValueAt p c z (fun x P m => (birth a x P m).2) y 0
  jump : ∀ i r, (reqs c)[i]? = some r → r.isJump = true →
    ValueAt p c z (fun x P m => (before c i x P m).1) y 1 ∧
    ValueAt p c z (fun x P m => (before c i x P m).2) y 0
  state : ∀ i r, (reqs c)[i]? = some r → explores r = true → ∃ l l' u u' : ℤ,
    (|l| ≤ 10 ∧ |l'| ≤ 10 ∧ |u| ≤ 10 ∧ |u'| ≤ 10) ∧
    ValueAt p c z (fun x P m => (before c i x P m).1) y l ∧
    ValueAt p c z (fun x P m => (before c i x P m).2) y l' ∧
    ValueAt p c z (fun x P m => (after c i x P m).1) y u ∧
    ValueAt p c z (fun x P m => (after c i x P m).2) y u'
  terminal : ∀ i a t, (reqs c)[i]? = some (.terminal a t) →
    ∃ n : ℤ, |n| ≤ 10 ∧ ValueAt p c z (terminalSize c i) y n

end CriticalFK.P881
