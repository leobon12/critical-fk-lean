import CriticalFK.I01DefsActual10Helpers
import CriticalFK.S22DefsAddressFamily
import CriticalFK.S21DefsEnumeration
import CriticalFK.S21DefsCounting

/-! The actual address codes of Section 11.2 (pp.199--202): tags of the probes, the
layout which they fix, exact representatives, the selected tests, and the resulting
integration plans. Everything is a total function of finite data. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.I01

/-- One tag for every level and every base; levels which are no successful probes
carry the tag `failed`. -/
abbrev TagTable (d J : ℕ) := Fin (J+1) → Fin d → S21.WitnessTag d

namespace TagTable
variable {d J : ℕ} (w : TagTable d J)

def linkSet : Finset (Fin (J+1) × Fin d) :=
  Finset.univ.filter fun z => ∃ u v, w z.1 z.2 = .nearLink u v
def links : ℕ := w.linkSet.card
def link (e : Fin w.links) : Fin (J+1) × Fin d := (w.linkSet.equivFin.symm e).1
def ends (e : Fin w.links) : Fin 2 × Fin 2 :=
  match w (w.link e).1 (w.link e).2 with | .nearLink u v => (u,v) | _ => (0,0)

def layout (t : Fin d → ℤ) : S21.AddressLayout d w.links where
  baseTime := t
  linkDepth e := (w.link e).1
  source e := (w.link e).2
  sourceCoord e := (w.ends e).1
  targetCoord e := (w.ends e).2
/-- Encoding depths: a base down to the last level, a link down to its probe. -/
def depth : Fin (d + w.links) → ℕ := (w.layout fun _ => 0).depth J
def auxiliaries : ℕ :=
  (Finset.univ.filter fun z : Fin (J+1) × Fin d => ∃ b g, w z.1 z.2 = .auxiliary b g).card

end TagTable

/-- All deterministic parameters of the code family at one size. -/
structure AddressFrame (d : ℕ) where
  scales : S21.Scales
  perimeter : ℕ
  horizon : ℕ
  candidates : Finset ℤ
  spacing : ℕ
  aPlus : ℝ
  bMinus : ℝ
  stride : ℕ
  phase : ℕ
  omission : ℕ
  shift : ℝ
  tolerance : ℝ
  gridBase : ℝ
  gridSlope : ℝ
  failures : ℝ

namespace AddressFrame
variable {d : ℕ} (f : AddressFrame d) (w : TagTable d f.scales.J)

/-- The logarithmic distance of two probes, `L` in the text. -/
def L : ℝ := f.scales.g * f.stride
def probes : Finset ℕ := S21.probeSet f.scales f.aPlus f.bMinus f.stride f.phase
def failed : Finset ℕ := f.probes.filter fun i =>
  ∃ h : i < f.scales.J+1, ∃ a, w ⟨i,h⟩ a = .failed

/-- Tables which can come from a witness: tags at the probes only, a failed probe
fails for all bases, the two bits are distinct, few probes fail. -/
def Proper : Prop :=
  (∀ i a, i.val ∉ f.probes → w i a = .failed) ∧
  (∀ i a, w i a = .failed → ∀ a', w i a' = .failed) ∧
  (∀ i a b, w i a ≠ .twoBits b b) ∧ ((f.failed w).card : ℝ) ≤ f.failures

abbrev Code := S21.AddressCode f.scales.R f.scales.J (d + w.links) 1 (2*f.scales.R+2)

/-- A base is the multiple of the grid spacing with number `offset` in its last box. -/
def baseTime (c : f.Code w) (a : Fin d) : ℤ :=
  let e := Fin.castAdd w.links a
  let left := f.shift + (S21.gridBox f.scales.T f.shift 0 * (f.scales.R : ℤ)^f.scales.J +
    (c.terminal e).val : ℤ) * f.scales.r f.scales.J
  (⌈left / f.spacing⌉ + (c.offset e).val) * f.spacing

def codeLayout (c : f.Code w) : S21.AddressLayout d w.links := w.layout (f.baseTime w c)

/-- Bases are possible bad times, links have no free offset. -/
def Keep (c : f.Code w) : Prop := c.Valid w.depth ∧
  (∀ e, (c.offset (Fin.natAdd d e)).val = 0) ∧ ∀ a, f.baseTime w c a ∈ f.candidates

/-- (11.6): the bins of a retained code have total at most `ε(N+V)`. -/
def budget (c : f.Code w) : ℕ :=
  ⌊f.tolerance * (f.scales.N + f.scales.g * c.total w.depth)⌋₊

abbrev Assignment (c : f.Code w) := S21.ExactAssignment w.links f.horizon (f.budget w c)

variable {f w}

def leavesOf {c : f.Code w} (q : f.Assignment w c) : S21.Leaves (d + w.links) :=
  q.leaves c (f.codeLayout w c) f.scales f.shift
/-- (11.5): the row constant is 2, for the change of the end and the tolerance. -/
def graphOf {c : f.Code w} (q : f.Assignment w c) : S21.EqualityData (d + w.links) w.links :=
  q.graph c (f.codeLayout w c) f.scales f.shift 2 f.L

/-- Consecutive distinct leaf times at distance at least 32, by least labels. -/
def chunkSet {n : ℕ} (F : S21.Leaves n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => (∀ e, F.time e = F.time z.1 → z.1 ≤ e) ∧
    (∀ e, F.time e = F.time z.2 → z.2 ≤ e) ∧ F.time z.1 + 32 ≤ F.time z.2 ∧
    ∀ e, ¬ (F.time z.1 < F.time e ∧ F.time e < F.time z.2)

variable (f w)

/-- The successful probe whose assigned levels contain `j`. -/
def probeAt (j : ℕ) : Option (Fin (f.scales.J+1)) :=
  let S := Finset.univ.filter fun i : Fin (f.scales.J+1) => i.val ∈ f.probes ∧
    i.val ∉ f.failed w ∧ j ∈ S21.assignedNat f.stride f.omission i.val
  if h : S.Nonempty then some (S.min' h) else none

variable {f w}

/-- The probe and the base which are charged at a singleton. -/
def charged (D : S21.EqualityData (d + w.links) w.links) (j : ℕ) (v : Fin (d + w.links)) :
    Option (Fin (f.scales.J+1) × Fin d) := do
  let i ← f.probeAt w j
  let e ← S21.selectedBase D f.scales j v fun _ => true
  let a ← (Fin.addCases (fun a => some a) (fun _ => none) e : Option (Fin d))
  return (i,a)

end AddressFrame

def bitPair (b : S21.Bit) : Fin 2 × Fin 2 := (if b.forward then 0 else 1, b.coordinate)

/-- The main bits, or a singularity, which a tag gives at a singleton. -/
def tagTest {d : ℕ} : S21.WitnessTag d → Option (Finset (Fin 2 × Fin 2) × Bool)
  | .singular => some (∅,true)
  | .twoBits b b' => some ({bitPair b, bitPair b'},false)
  | .auxiliary b _ => some ({bitPair b},false)
  | .nearLink _ _ => none
  | .failed => none

/-- The wall of a precise row at the node `v`, directed to the other end. -/
def wallTest {n m : ℕ} (D : S21.EqualityData n m) (r : ℝ) (v : Fin n) (e : Fin m) :
    Finset (Fin 2 × Fin 2) :=
  let a := D.row e
  if D.leaves.node r a.source = v
  then {bitPair ⟨a.sourceCoord, decide (D.leaves.time a.source < D.leaves.time a.target)⟩}
  else {bitPair ⟨a.targetCoord, decide (D.leaves.time a.target < D.leaves.time a.source)⟩}

namespace AddressFrame
variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- L11.5: the test required at the node `v` of level `j`. Nodes whose window leaves
the timeline have no test. -/
def testOf (D : S21.EqualityData (d + w.links) w.links) (v : Fin (d + w.links)) (j : ℕ) :
    Option (S22.ShellTest (d + w.links)) := do
  let s := f.scales
  let e ← D.leaves.center (s.r j) s.R j v
  if ∀ q ∈ S22.testWindow (D.leaves.time e) (s.r j), 0 ≤ q ∧ q ≤ f.horizon then
    if v ∈ D.singletons (s.r j) j then do
      let z ← charged (f := f) D j v
      let t ← tagTest (w z.1 z.2)
      return ⟨e,j,false,t.1,t.2⟩
    else do
      let a ← D.selectedRow s j v
      return ⟨e,j,false,wallTest D (s.r j) v a,false⟩
  else none

def testSet (D : S21.EqualityData (d + w.links) w.links) :
    Finset (Fin (d + w.links) × Fin (f.scales.J+1)) :=
  Finset.univ.filter fun z => z.1 ∈ D.leaves.nodes (f.scales.r z.2) z.2 ∧
    (testOf (f := f) D z.1 z.2).isSome

/-- The auxiliary tests which are charged: one for each covered regular singleton
whose selected base has an auxiliary tag. -/
def chargesOf (D : S21.EqualityData (d + w.links) w.links) : List (S21.AuxiliaryCharge d) :=
  (testSet (f := f) D).toList.filterMap fun z =>
    if z.1 ∈ D.singletons (f.scales.r z.2) z.2 then
      (charged (f := f) D z.2 z.1).bind fun y => match w y.1 y.2 with
        | .auxiliary _ g => some ⟨y.2,y.1,z.2,g⟩
        | _ => none
    else none

/-- Numbers of chunks, of tests and of forced moves. -/
def dims {c : f.Code w} (q : f.Assignment w c) : ℕ × ℕ × ℕ :=
  ((chunkSet (leavesOf q)).card, (testSet (f := f) (graphOf q)).card, q.indices.card)

variable (f w)

/-- Retained exact choices with given numbers: the restriction (11.7), and a link
representative far from its base, as for every near-link witness. -/
def admissible (δ : ℕ × ℕ × ℕ) (c : f.Code w) : Finset (f.Assignment w c) :=
  (S21.exactAssignments c (f.codeLayout w c) f.scales f.shift f.horizon (f.budget w c)).filter
    fun q => dims q = δ ∧
      S21.gridExcess (leavesOf q) f.scales f.shift ≤ f.gridBase * ((d + w.links : ℕ) : ℝ) +
        f.gridSlope / f.scales.R * (leavesOf q).V f.scales f.shift ∧
      ∀ e, Real.exp (2*f.L) * f.scales.r (w.link e).1 ≤
        2 * |((leavesOf q).time (Fin.natAdd d e) : ℝ) -
          (leavesOf q).time (Fin.castAdd w.links (w.link e).2)|

/-- The plan of one exact choice. Forced moves are the distinct representative moves. -/
def planOf {δ : ℕ × ℕ × ℕ} {c : f.Code w} (q : f.Assignment w c) (h : dims q = δ) :
    S22.IntegrationPlan (d + w.links) w.links δ.1 δ.2.1 δ.2.2 f.horizon :=
  let chunk := fun i : Fin δ.1 => ((chunkSet (leavesOf q)).equivFin.symm
    (Fin.cast (congrArg Prod.fst h).symm i)).1
  let test := fun i : Fin δ.2.1 => ((testSet (f := f) (graphOf q)).equivFin.symm
    (Fin.cast (congrArg (fun x => x.2.1) h).symm i))
  let move := fun i : Fin δ.2.2 => (q.indices.equivFin.symm
    (Fin.cast (congrArg (fun x => x.2.2) h).symm i)).1
  { scales := f.scales
    equalities := graphOf q
    chunkLeft := fun i => (chunk i).1
    chunkRight := fun i => (chunk i).2
    tests := fun i => (testOf (f := f) (graphOf q) (test i).1.1 (test i).1.2).get
      (Finset.mem_filter.mp (test i).2).2.2
    forcedTime := move
    finest := fun i => (q.group (move i)).sup fun e => (w.link e).1.val
    coarsest := fun i => sInf {j | ∃ e ∈ q.group (move i), j = (w.link e).1.val} }

/-- The retained codes for given tags and given numbers, as an `AddressFamily`
(the same data at every index). -/
def family (δ : ℕ × ℕ × ℕ) : S22.AddressFamily where
  d := d
  R := f.scales.R
  scales _ := f.scales
  leaves _ := d + w.links
  tags _ := 1
  offsets _ := 2*f.scales.R+2
  depth _ := w.depth
  keep _ := Finset.univ.filter (f.Keep w)
  assignments _ c := (f.admissible w δ c).card
  rows _ := w.links
  chunks _ := δ.1
  windows _ := δ.2.1
  forced _ := δ.2.2
  horizon _ := f.horizon
  plan _ c i := f.planOf w ((f.admissible w δ c).equivFin.symm i).1
    (Finset.mem_filter.mp ((f.admissible w δ c).equivFin.symm i).2).2.1
  auxiliary _ c i := ⟨chargesOf (f := f) (graphOf ((f.admissible w δ c).equivFin.symm i).1),
    w.auxiliaries⟩
  covered _ _ _ j _ := S21.coveredAt f.scales f.aPlus f.bMinus f.stride f.omission f.phase
    (f.failed w) j

end AddressFrame
end CriticalFK.I01
