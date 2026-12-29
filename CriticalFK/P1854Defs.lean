import CriticalFK.H18Joint
import CriticalFK.P650Split
import CriticalFK.P652Rim
import CriticalFK.P660Resample
import CriticalFK.P908Rim
import CriticalFK.P231Node
import CriticalFK.K13Sample

/-! P1854: definitions for the plan of `H18.RealizedExists`: ONE signed field on the sphere is read by the pair of fans.
* `gift`: the disk, its field and its place at every address, computed from one root disk with its field and from a tape (marks and spare
  variables). One step is the step `P650.step` of the tree space, so the field goes on from node to node.
* `Scene`: marked sphere with central loop and height (E.1), signed field J', number of the central wall, common length, the two root disks
  with their fields, and the maps of the two closed disks into the sphere (in the frame of the three marks).
* `Named`: a caller of S11 is the cell at an address. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open S44 (levelLaw)
open S48 (Rim)

/-! ### One disk with its field, along a tape -/

/-- A disk of length 1 with a boundary point, and a field in it with boundary value 0. -/
abbrev Germ := S05.D × Fld dWin
def germLaw : Measure Germ := (S05.K 2 1).prod (levelLaw 0)

/-- Spare variables of `P650`, one family for every address. -/
abbrev Spares := List ℕ → P650.Ext
def sparesLaw : Measure Spares := Measure.infinitePi fun _ => P650.extLaw
/-- Marks (number 0: source, number j+1: target j) and spare variables. -/
abbrev Tape := P660.Marks × Spares
def tapeLaw : Measure Tape := P660.marksLaw.prod sparesLaw
abbrev Seed := Germ × Tape
def seedLaw : Measure Seed := germLaw.prod tapeLaw
/-- Lebesgue measure on (0,1). -/
def unif : Measure ℝ := I01.seedLaw

instance ext_borel : StandardBorelSpace P650.Ext := inferInstance
instance spares_borel : StandardBorelSpace Spares := inferInstance
instance tape_borel : StandardBorelSpace Tape := inferInstance
instance seed_borel : StandardBorelSpace Seed := inferInstance
instance ext_prob : IsProbabilityMeasure P650.extLaw := by unfold P650.extLaw; infer_instance
instance spares_prob : IsProbabilityMeasure sparesLaw := by unfold sparesLaw; infer_instance
instance tape_prob : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
instance unif_prob : IsProbabilityMeasure unif := by unfold unif; infer_instance

/-- The same disk, rooted at the label u. -/
def birthDisk (d : S05.D) (u : ℝ) : S05.D := (d.1,S04.boundaryLabel d.1.2.2 d.2 u)

/-- What an address has got from its strict ancestors: what is left of the rim of its birth; its disk of length 1, rooted at the point where the
piece was closed; the field in it, without its constant; the map into the root disk; the length in units of the root; `plus`: inside of a loop. -/
structure Gift where
  rim : Rim
  disk : S05.D
  field : Fld dWin
  view : ℂ → ℂ
  size : ℝ
  plus : Bool

namespace Gift
/-- The first target of the list which is left on the rim. -/
def first (G : Gift) (m : P660.Marks) : ℕ := P652.firstIndex G.rim fun j => m G.rim.birth (j+1)
/-- The disk, rooted at the source: a birth has an own source, all others start at the closing point. -/
def start (G : Gift) (m : P660.Marks) (a : List ℕ) : S05.D := if G.rim.birth = a then birthDisk G.disk (m a 0) else G.disk
/-- Position of the target j of the list on the boundary of the disk, counted from its own source. -/
def place (G : Gift) (m : P660.Marks) (j : ℕ) : ℝ := G.rim.own (m G.rim.birth (j+1))
/-- The target j is still on the rim. -/
def Left (G : Gift) (m : P660.Marks) (j : ℕ) : Prop := m G.rim.birth (j+1) ∈ Ioo G.rim.lo G.rim.hi
/-- The sample of P650 at the address a. -/
def sample (G : Gift) (τ : Tape) (a : List ℕ) : P650.Smp := ((G.start τ.1 a,G.place τ.1 (G.first τ.1),G.field),τ.2 a)
/-- The child number i, with the address b. -/
def child (G : Gift) (w : P650.Smp) (i : ℕ) (b : List ℕ) : Gift :=
  let n := S48.bySize (P650.path w) i
  ⟨G.rim.child (P650.path w) i b,P650.dsk w n,P650.fld w n,G.view ∘ (P650.step w).map n,G.size * S07.jumpSize (P650.path w) n,
    decide (S07.positiveJump (P650.path w) n)⟩
end Gift

/-- The gift of the reversed address. -/
def giftRev (z : Germ) (τ : Tape) : List ℕ → Gift
  | [] => ⟨Rim.whole [],z.1,z.2,id,1,true⟩
  | i :: r => (giftRev z τ r).child ((giftRev z τ r).sample τ r.reverse) i (r.reverse ++ [i])
def gift (z : Germ) (τ : Tape) (a : List ℕ) : Gift := giftRev z τ a.reverse
def smp (z : Germ) (τ : Tape) (a : List ℕ) : P650.Smp := (gift z τ a).sample τ a
/-- A birth: own source and own list of targets. -/
def Born (z : Germ) (τ : Tape) (a : List ℕ) : Prop := (gift z τ a).rim.birth = a

theorem gift_nil (z : Germ) (τ : Tape) : gift z τ [] = ⟨Rim.whole [],z.1,z.2,id,1,true⟩ := rfl
theorem gift_snoc (z : Germ) (τ : Tape) (a : List ℕ) (i : ℕ) :
    gift z τ (a ++ [i]) = (gift z τ a).child (smp z τ a) i (a ++ [i]) := by
  unfold gift smp gift
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  show (giftRev z τ a.reverse).child ((giftRev z τ a.reverse).sample τ a.reverse.reverse) i (a.reverse.reverse ++ [i]) = _
  rw [List.reverse_reverse]
theorem born_nil (z : Germ) (τ : Tape) : Born z τ [] := rfl

/-- The branch of the disk d with the field h (boundary value 0) from the root to the point at the position u. -/
def ray (d : S05.D) (h : Fld dWin) (u : ℝ) : S07.CriticalBranch := S44.branchInField (S07.freshMarked d u) 0 h

theorem ray_smp (z : Germ) (τ : Tape) (a : List ℕ) :
    P650.br (smp z τ a) = ray ((gift z τ a).start τ.1 a) (gift z τ a).field ((gift z τ a).place τ.1 ((gift z τ a).first τ.1)) := rfl

/-- **Fans which read the germ and the tape ζ**: the node at a shows the step of the sample at a, the numbers are those of the tape. -/
structure IsWorld {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω} (Φ : S48.FanSpace T Z) (ζ : Z → Seed) : Prop where
  tree : S48.IsDiskTree T
  fan : S48.IsFan Φ
  start : Φ.start = none
  seed : Measurable ζ
  law : Φ.law.map ζ = seedLaw
  marks : ∀ᵐ z ∂Φ.law, Φ.marks z = (ζ z).2.1
  node : ∀ᵐ z ∂Φ.law, ∀ a, T.step (Φ.node z a) = P650.step (smp (ζ z).1 (ζ z).2 a)

/-! ### The two disks on the sphere -/

/-- Side and address in the disk of this side; `false` is blue. -/
abbrev Adr := Bool × List ℕ
abbrev Tapes := Bool → Tape
def tapesLaw : Measure Tapes := Measure.pi fun _ => tapeLaw
instance tapes_borel : StandardBorelSpace Tapes := inferInstance
instance tapes_prob : IsProbabilityMeasure tapesLaw := by unfold tapesLaw; infer_instance
abbrev SideMap := C(S07.ClosedDisk,Sph)

/-- (E.1, signed field J', number of the central wall), (common length, root disks with their fields, maps of the closed disks). -/
abbrev Scene := (K13.Sphered × S10.AuxiliaryField × ℕ) × (ℝ × (Bool → Germ) × (Bool → SideMap))

instance : MeasurableSpace (Scene × Tapes) := Prod.instMeasurableSpace

namespace Scene
abbrev face (S : Scene) : K13.Sphered := S.1.1
abbrev field (S : Scene) : S10.AuxiliaryField := S.1.2.1
abbrev wall (S : Scene) : ℕ := S.1.2.2
abbrev len (S : Scene) : ℝ := S.2.1
abbrev germ (S : Scene) : Bool → Germ := S.2.2.1
abbrev side (S : Scene) : Bool → SideMap := S.2.2.2
/-- The real field in the frame of the marks, with its height. -/
def real (S : Scene) : PlaneField := K13.realField (fun _ => .inl (),(S.face,fun _ _ => false))
/-- The frame turned by the length t along the central loop (blue side counterclockwise): only the roots of the two disks change. -/
def turn (S : Scene) (t : ℝ) : Scene :=
  (S.1,(S.len,(fun b => (birthDisk (S.germ b).1 (if b then -t else t),(S.germ b).2)),S.side))
/-- The callers of J' with their charts C; sources and targets are not used. -/
def slice (S : Scene) (C : ℕ → S11.QuantumChart) : K13.Slice := K13.withBase (S.field,S.real,S.wall,C)
end Scene

variable (S : Scene) (τ : Tapes)

def giftAt (A : Adr) : Gift := gift (S.germ A.1) (τ A.1) A.2
def smpAt (A : Adr) : P650.Smp := smp (S.germ A.1) (τ A.1) A.2
def BornAt (A : Adr) : Prop := Born (S.germ A.1) (τ A.1) A.2
/-- The place of the disk at A on the sphere. -/
def emb (A : Adr) (z : ℂ) : Sph := S.side A.1 (S11.closedRetraction ((giftAt S τ A).view z))
/-- Its length. -/
def lenAt (A : Adr) : ℝ := S.len * (giftAt S τ A).size
/-- The disk at A in the units of the sphere. -/
def diskAt (A : Adr) : S04.DiskState := S08.scaleDisk (lenAt S τ A ^ 2) (giftAt S τ A).disk.1
def toMap (f : S07.ClosedDisk → Sph) : SideMap := if h : Continuous f then ⟨f,h⟩ else ContinuousMap.const _ pole
/-- The disk at A with its place, as a chart of S11. -/
def chartAt (A : Adr) : S11.QuantumChart := ⟨diskAt S τ A,toMap fun z => emb S τ A z⟩

/-- **The caller n is the domain at A**, and `chartAt` is a chart of it: the scalar field in this chart is the field of the gift plus the mean of the caller. -/
structure Cell (A : Adr) (n : ℕ) : Prop where
  met : K13.Met (S.slice fun _ => chartAt S τ A) n
  valid : S11.ValidQuantumChart K13.depth (K13.alone (S.slice fun _ => chartAt S τ A)).1 0 n
  scalar : S11.unitScalar K13.depth (K13.alone (S.slice fun _ => chartAt S τ A)).1 0 n =
    shift (giftAt S τ A).field ((K13.caller (S.slice fun _ => chartAt S τ A) n).node.mean * S10.heightGap)

/-- The callers of J' without charts. -/
def Scene.bare : K13.Slice := S.slice fun _ => ⟨(0,0,0),ContinuousMap.const _ pole⟩
/-- Number of the caller at the root of the side b (`false`: blue). -/
def rootOf (b : Bool) : ℕ := K13.rootCaller S.bare (!b)
/-- The coin of the central loop. -/
def coin : Bool := (K13.caller S.bare (rootOf S false)).interiorSide

/-- n is the canonical number of the domain at A: the least one with this domain and this kind (compare `K13.Names`). -/
structure Named (A : Adr) (n : ℕ) : Prop extends Cell S τ A n where
  kind : (K13.caller S.bare n).kind = 0 ↔ (giftAt S τ A).plus = true
  least : ∀ m < n, K13.Met S.bare m → ((K13.caller S.bare m).kind = 0 ↔ (giftAt S τ A).plus = true) →
    points (K13.caller S.bare m).node.domain ≠ points (K13.caller S.bare n).node.domain

def number (A : Adr) : Option ℕ := if h : BornAt S τ A ∧ ∃ n, Named S τ A n then some h.2.choose else none

end CriticalFK.P1854
