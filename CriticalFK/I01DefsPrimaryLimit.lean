import CriticalFK.I01DefsFan
import CriticalFK.S12DefsExperiment

/-! The primary coordinates in the common extraction. Limit paths and cells
are genuine extraction coordinates; finite paths, areas and incidences are
always read by the same finite fan interpreter. No property is a data field. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

/-- The freely mixed pair, before opposite-side area marks are imposed. -/
def pairLaw (P : ℝ) : Measure PalmSample :=
  S15.weightedPrototype palmSource (palmWeight P)

def pairAreaUnit (P : ℝ) : ℝ := (Real.pi ^ 2 / 8)⁻¹ * Real.log P ^ 2 / P ^ 2

/-- Remaining limit coordinates, jointly extracted with primary cylinders.
The birth sigma algebra is generated below, rather than supplied as a field. -/
structure PrimaryLimit where
  tree : S12.PrimaryInput
  route : S12.Address → ℝ → ℝ≥0 → S12.SidePath
  cell : S12.Address → Set ST1.Sphere
  inherited : S12.Address → Option (S11.TargetInterval ℝ)
  ordinary : S12.Address → Set ℝ
  targets : S12.Address → ℕ → ℝ
  sources : ℕ → ℝ
  read : ℕ → ℝ

def PrimaryLimit.node (z : PrimaryLimit) (a : S12.Address) : Option S12.PrimaryNode :=
  match z.tree a with | .inl _ => none | .inr v => some v

def PrimaryLimit.perimeter (z : PrimaryLimit) (a : S12.Address) : ℝ :=
  ((z.node a).map (fun v => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1)).getD 0

def PrimaryLimit.area (z : PrimaryLimit) (a : S12.Address) : ℝ≥0∞ :=
  ((z.node a).map (fun v => v.2.2.2.2.2.1)).getD 0

def PrimaryLimit.positive (z : PrimaryLimit) (a : S12.Address) : Bool :=
  ((z.node a).map (fun v => v.2.1)).getD false

def PrimaryLimit.fresh (z : PrimaryLimit) (a : S12.Address) : Prop :=
  a = [] ∨ z.positive a = true ∨ S11.inheritedTargets id (z.inherited a) = ∅

def PrimaryLimit.source (z : PrimaryLimit) (a : S12.Address) : Option ℝ :=
  if z.fresh a then S12.sourceFraction z.sources (Encodable.encode a) (z.perimeter a)
  else none

/-- One simultaneous pair realization. P need not be a dyadic sequence.
Flags are placed on the very sphere used to read the limit cells. -/
structure PrimaryData (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  scale : ℕ → ℝ
  finite : ℕ → Ω → PalmSample
  limit : Ω → PrimaryLimit
  placement : (ω : Ω) → (j : ℕ) →
    ST1.FlagSphere (ST1.representative (finite j ω).2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- Only strict ancestors and already assigned sources at other births are
read. This sigma algebra is not declared independent of the present source;
the stopped-source identity remains a D7.1 obligation. -/
def primaryPast {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω)
    (a : S12.Address) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω =>
    (fun j : ℕ => if j < a.length then (x.limit ω).tree (a.take j) else .inl (),
      (x.limit ω).perimeter a, (x.limit ω).positive a,
      (x.limit ω).inherited a |>.map (fun q => (q.left,q.right)))) inferInstance

/-- Fixed countable cylinder exhaustion. Every address and rational positive
horizon is tested repeatedly; absent finite slots remain explicit. -/
def cylinderAddress (k : ℕ) (i : Fin (k+1)) : S12.Address :=
  ((((Encodable.decode (α := List (S12.Address × ℚ)) k.unpair.1).getD [])[i.val]?).getD ([],0)).1

def cylinderHorizon (k : ℕ) (i : Fin (k+1)) : ℝ≥0 :=
  Real.toNNReal ((((((Encodable.decode (α := List (S12.Address × ℚ))
    k.unpair.1).getD [])[i.val]?).getD ([],0)).2 : ℚ) : ℝ)

def primarySurvival {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω)
    (k : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (k+1), ∀ v, (x.limit ω).tree (cylinderAddress k i) = .inr v →
      ENNReal.ofReal (cylinderHorizon k i) < v.2.2.2.2.1 ∧
      S08.CompactSurvival (cylinderHorizon k i) (1 / (k+1:ℝ)) (k+1)
        v.2.2.2.2.2.2.1}

/-- Real-valued countable prefix reads; all ENNReal area coordinates are kept
separately by the owner's joint cylinder construction. -/
def primaryFiniteRead {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (q : ℕ) : ℝ :=
  let a := (Encodable.decode (α := S12.Address) q.unpair.1).getD []
  match finiteCaller (x.finite j ω) a with
  | none => 0
  | some c => callerPath (x.finite j ω).2.1 c (x.scale j)
      (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0

def primaryExperiment {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) :
    S12.PrimaryExperiment Ω ST1.Sphere where
  law := x.law
  tree ω := (x.limit ω).tree
  scheduledTree _ ω := (x.limit ω).tree
  finiteTree j ω := finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j))
  perimeterScale := x.scale
  triangleUnit j := pairAreaUnit (x.scale j)
  target ω := (x.limit ω).targets
  ordinary ω := (x.limit ω).ordinary
  route ω := (x.limit ω).route
  birth _ a := Encodable.encode a
  perimeter ω := (x.limit ω).perimeter
  positive ω := (x.limit ω).positive
  inherited ω := (x.limit ω).inherited
  source ω := (x.limit ω).source
  pool ω := (x.limit ω).sources
  birthPast := primaryPast x
  area ω := (x.limit ω).area
  triangles j ω a := ((finiteCaller (x.finite j ω) a).map
    (fun c => S03.diskVolume c.disk.filling.2)).getD 0
  cell ω := (x.limit ω).cell
  remaining ω A := {a | a ∉ A ∧ ∃ v, (x.limit ω).tree a = .inr v}
  finiteRead := primaryFiniteRead x
  limitRead ω := (x.limit ω).read
  survival := primarySurvival x
  cylinderAddress := cylinderAddress
  cylinderHorizon := cylinderHorizon

theorem primaryExperiment_finite {Ω : Type} [MeasurableSpace Ω]
    (x : PrimaryData Ω) (j : ℕ) (ω : Ω) :
    (primaryExperiment x).finiteTree j ω =
      finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) := rfl

end CriticalFK.I01
