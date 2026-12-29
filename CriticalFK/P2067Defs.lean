import CriticalFK.P2067Rel
import CriticalFK.P1996Defs
import CriticalFK.P1552Core
import CriticalFK.P1867Face

/-! P2067: a list of requests read in the tree of an input, without finite maps. `Shape`: the request number i, whose caller has the tree address b, cuts out the set S: children of b between two times, remaining
children, the point just before a birth, or an arc of a ring. The times and the places on rings are fixed by the marks (`CutAt`, `RingCut`); the rings run along `ringPath`, by the lengths of an exploration D with visits V. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-- The request i, at the mosaic address A, designates the child n of the caller b, born on the side k at the time τ. -/
def JumpIs (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (i : ℕ) (A b : S12.Address) (n : ℕ) (k : Fin 2) (τ : ℝ≥0) : Prop :=
  ∃ r face ε, q[i]? = some r ∧ r.address = A ∧ jumpOf r = some (face,ε) ∧ 0 < ε ∧ Picks v b face ε (u.2[i]?.getD 0) n ∧ BornAt v b n k τ

/-- The cut t of the caller b is at the time s. `late`: the beginning of a sweep or of a terminal (a birth at s is over); not `late`: the end of a sweep. -/
def CutAt (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (A b : S12.Address) (late : Bool) : MosaicTime → ℝ≥0 → Prop
  | .start, s => late = true ∧ s = 0
  | .stop, _ => False
  | .mark lo hi k, s => (s : ℝ) = mosaicTime u (.mark lo hi k) ∧ 0 < s ∧ ∀ n l, ¬BornAt v b n l s
  | .beforeJump i, s => late = false ∧ ∃ n k, JumpIs v q u i A b n k s
  | .afterJump i, s => late = true ∧ ∃ n k, JumpIs v q u i A b n k s

/-- The time s is before the end of b. -/
def Alive (v : SurfaceInput) (b : S12.Address) (s : ℝ≥0) : Prop := ∃ p, nodeAt v b = some p ∧ (s : ℝ≥0∞) < lifeOf p

/-- The cut t of a ring is at the fraction c. -/
def RingCut (u : MosaicMarks) : MosaicTime → ℝ → Prop
  | .start, c => c = 0
  | .stop, c => c = 1
  | .mark lo hi k, c => c = mosaicTime u (.mark lo hi k) ∧ 0 < c ∧ c < 1
  | _, _ => False

/-- What b cuts off just before the time τ. -/
def tip (v : SurfaceInput) (b : S12.Address) (τ : ℝ≥0) : Set ST1.Sphere := ⋂ s ∈ {s | s < τ}, span v b s τ

/-- The request i of the list q cuts out S at the tree address b. The ring around the child d runs along ρ d. -/
def Shape (v : SurfaceInput) (ρ : S12.Address → ℝ → ST1.Sphere) (q : MosaicRequests) (u : MosaicMarks) (i : ℕ) (b : S12.Address) (S : Set ST1.Sphere) : MosaicRequest → Prop
  | .fresh _ => S = ∅
  | .sweep A t t' => ∃ s s', CutAt v q u A b true t s ∧ CutAt v q u A b false t' s' ∧ s < s' ∧ Alive v b s' ∧ S = span v b s s'
  | .terminal A t => ∃ s, CutAt v q u A b true t s ∧ Alive v b s ∧ S = rest .marks v b s
  | .bridge A _ => ∃ n k τ, JumpIs v q u i A b n k τ ∧ S = tip v b τ
  | .face A _ => ∃ n k τ, JumpIs v q u i A b n k τ ∧ S = ρ (kid b n) '' Icc 0 1
  | .chunk A _ t t' => ∃ n k τ c c', JumpIs v q u i A b n k τ ∧ RingCut u t c ∧ RingCut u t' c' ∧ c < c' ∧ S = ρ (kid b n) '' Icc c c'
  | .central t t' => ∃ c c', RingCut u t c ∧ RingCut u t' c' ∧ c < c' ∧ S = ρ [] '' Icc c c'

/-- D is a nice exploration which v shows, and V are its visits (`K13.Realizes`, `P1860.NiceFan`). -/
structure Toured (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  shown : K13.Realizes v D
  nice : ∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n
  tour : K13.IsTour D V
  nodes : ∀ a, (∃ p, K13.nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
    K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) ∧
    K13.frame v.2.1.1.1 '' K13.placed v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part)

theorem toured {v : SurfaceInput} {D : K13.Data} (h : K13.Realizes v D) (hN : ∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n) : ∃ V, Toured v D V := by
  obtain ⟨V,h1,h2⟩ := h.tour
  exact ⟨V,h,hN,h1,h2⟩

/-- Do the slices of the ring at b run against the labels? (`P1867.leftBit`; the central ring runs with them.) -/
def turned (v : SurfaceInput) (b : S12.Address) : Bool := if b = [] then false else P1867.leftBit v.1 b

/-- The rim of the fresh caller b, from the point where it was touched, by its length, in the direction of the slices. -/
def ringPath (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) (b : S12.Address) (c : ℝ) : ST1.Sphere :=
  (K13.quantum D.1 (V b).caller).embed (S04.boundaryLabel (K13.rim D.1 (V b).caller) (V b).touch (P1480.turnTo (turned v b) c))

end CriticalFK.P2067
