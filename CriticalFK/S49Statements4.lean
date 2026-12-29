import CriticalFK.S49Statements3
import CriticalFK.S08StatementsPalmLimit

/-! S49, statements E5: from the product formula of S49 to the records of S08. Two changes of language:
a side of the loop is a field on the punctured disk with an area mark at 0; in S08 it is a disk of S04 (strip chart, its area and length
measures) without mark. The sphere is a field on `ℂ \ {0}` with two area marks at 0, ∞; in S08 it is an `ST2.State` of area one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-! ## Disks -/

/-- **From the marked disk to S04**: the second end of the strip is one more point chosen by length, at the fraction `t` counterclockwise from the root. One Borel
map `T` for all perimeters.
from: E1_chart, `S04.L4_4_labels`, `S04.U4_1_marking`; the field is determined by its restriction off the mark (`MoT.S15O1.field_unique`), so
`d ↦ (discOf 2 d, position of the end)` is injective: Lusin-Souslin. -/
def E5_disk : Prop := ∃ T : ℝ × PField → S04.DiskState × ℂ, Measurable T ∧ ∀ l : ℝ, 0 < l →
  ((volume.restrict (Ico (0 : ℝ) 1)).prod (discLaw 2 l)).map T = markedDisk 2 l ∧
  ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)).prod (discLaw 2 l), discOf 2 (T x) = x.2 ∧ ‖(T x).2‖ < 1 ∧
    rootMap (T x).2 (label 2 x.2 x.1) = 1

/-- The side `I` of a cut, on a sphere of area `A`, is the disk `d` of S04 with the loops `Δ`, after normalising the area of the sphere: the mark is the
point `z` of the unit disk; the end `-∞` of the strip is the boundary point at the fraction `u` of the length. -/
structure SideOf (A : ℝ) (I : Core) (d : S04.DiskState) (Δ : LoopCollection) (z : ℂ) (u : ℝ) : Prop where
  mem : ‖z‖ < 1
  state : d = S04.diskState 2 d.1
  field : discOf 2 (d, z) = shift (moveRoot 2 u I.1) (-(Real.log A / 2))
  area : (d.2.1 : Measure ℂ) = ENNReal.ofReal A⁻¹ • (S41.area 2 I.1).map (fun v => rootMap z (v / label 2 I.1 u))
  len : (d.2.2 : Measure ℂ) = ENNReal.ofReal (Real.sqrt A)⁻¹ • (circleLen 2 I.1).map (fun v => rootMap z (v / label 2 I.1 u))
  loops : LoopsThrough (fun v => rootMap z (v / label 2 I.1 u)) IGBlueprint.D univ Δ I.2

/-- Total area of the sphere of a record. -/
def areaOf (r : Rec deletedPlane) : ℝ := (mass 2 r.1.1.1).toReal

/-- The pair `q` with the loops `Δ` consists of the two sides of the cut `r`, first the side of 0. If the ends of the strips are at the fractions `u₁`, `u₂` from the
common root, the point at the fraction `t` from the first end is the point at `-(u₁+u₂) - t` from the second end. -/
def PairOf (r : Rec deletedPlane) (q : S08.QuantumPair) (Δ : Bool → LoopCollection) : Prop := ∃ (z₁ z₂ : ℂ) (u₁ u₂ : ℝ),
  SideOf (areaOf r) r.core q.2.1.1 (Δ false) z₁ u₁ ∧ SideOf (areaOf r) r.rim.core q.2.1.2 (Δ true) z₂ u₂ ∧
  q.1 = ((perim 2 r.core.1).toReal / Real.sqrt (areaOf r), (mass 2 r.core.1).toReal / areaOf r) ∧ q.2.2 = Int.fract (-(u₁ + u₂))

/-- **The pair of S08**: on the area window `[1,e]` (mass 1 for `dv/v`) the two sides, normalised, have the law of S08, separated by two area marks, with the
constant `1/(2π²)`.
from: E5_disk, E3_area, E1_marks (moving the root: uniform phase), `S08.U5_9_measurable` (area kernels at 2), `S08.P5_9e` first clause (scaling);
`S43.NestedDisk` (Möbius maps of the disk). Arithmetic: `S49Checks`. -/
def E5_pair : Prop := ∀ J, SphereCut J → PairLaw (1 / Real.pi ^ 2) J →
  ∃ Q : Measure (Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection)),
    Q.map Prod.fst = J.restrict {r | areaOf r ∈ Icc 1 (Real.exp 1)} ∧
    Q.map Prod.snd = S08.decoratedPairLaw (S08.separatedQuantumPairLaw 2 S08.criticalPalmConstant) nest ∧
    ∀ᵐ x ∂Q, PairOf x.1 x.2.1 x.2.2

/-! ## The sphere -/

/-- `x` is the sphere `h`, normalised to area one, in the chart in which the point `a` is at 1 (marks 0, 1, ∞). -/
def StateOf (h : CField) (a : ℂ) (x : ST2.State) : Prop := a ≠ 0 ∧ 0 < mass 2 h ∧ mass 2 h < ⊤ ∧
  restrictField deletedPlane (ST2.localField 2 x.1) = shift (chg 2 deletedPlane (mulChart a) h) (-(Real.log (mass 2 h).toReal / 2)) ∧
  (x.2 : Measure Sph) = (mass 2 h)⁻¹ • (S41.area 2 h).map fun z => pt (z / a)

/-- **The two-ended sphere is `Pcrit`**, with the ends as two of its three marks.
from: `S01.P2_6_ends`, E1_twoEnded; `P54EndChart`, `P54EndArea` (field and area of `S01.criticalCylinderState`). -/
def E5_sphere : Prop := ∃ Q : Measure (CField × ℂ × ST2.State),
  Q.map Prod.fst = twoEnded.restrict {h | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)} ∧
  Q.map (fun x => x.2.2) = (ST2.Pcrit : Measure ST2.State) ∧ ∀ᵐ x ∂Q, StateOf x.1 x.2.1 x.2.2

/-! ## The record of S08 -/

/-- `(Γ', L')` is `(Γ, L)` after the map `M⁻¹` of the sphere. -/
def SeenThrough (M : ST3.Sphere ≃ₜ ST3.Sphere) (Γ Γ' : LoopCollection) (L L' : Loop) : Prop :=
  (∃ b : Occurrence Γ' ≃ Occurrence Γ, ∀ i, (occurrenceLoop (b i)).trace = M '' (occurrenceLoop i).trace) ∧ L.trace = M '' L'.trace

/-- **Validity of the record** (deterministic): the sides of a cut give two closed charts and a valid record of S08. The side of 0 is the bounded one here:
`side = false`.
from: `RingChart` (continuous up to the circle), definitions of `S08.InteriorCut`, `S08.ActualPair`, `S08.InteriorDecoration`; the field near the mark:
`MoT.S15O1.field_unique` (a point is thin, the fields are in `H^{-1/8}`); a chart in which ∞ is a finite point for the outer side. -/
def E5_valid : Prop := ∀ (r : Rec deletedPlane) (q : S08.QuantumPair) (Δ : Bool → LoopCollection) (a : ℂ) (x : ST2.State)
  (Γ : LoopCollection) (L : Loop) (M : ST3.Sphere ≃ₜ ST3.Sphere),
  LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core → r.1.1.2.IsSimpleDisjoint → Γ.IsSimpleDisjoint → L.IsSimple →
  PairOf r q Δ → StateOf r.1.1.1 a x → (∀ z : ℂ, M (pt z) = pt (a * z)) → SeenThrough M r.1.1.2 Γ r.1.2 L →
  mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1 → 0 < mass 2 r.rim.core.1 → 0 < mass 2 r.core.1 →
  S04.CircleLength q.2.1.1.2.2 q.1.1 → S04.CircleLength q.2.1.2.2.2 q.1.1 →
  (∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ pt '' {0}ᶜ) →
  (∀ M' : ST3.Sphere ≃ₜ ST3.Sphere, ST2.IsMobius M' → NegSobolev (1 / 8) (ST2.localField 2 (ST2.recoordinate 2 x.1 M'))) →
  NegSobolev (1 / 8) q.2.1.1.1 → NegSobolev (1 / 8) q.2.1.2.1 →
  ∃ e : Bool → S08.SphereClosureMap, S08.CutRecord.Valid 2 ((x, Γ, L, false), q, e, Δ)

/-- **Other marks** (deterministic): a valid record stays valid in another Möbius chart of the sphere, with the side of the first disk renamed if the map
moves ∞ to the other side.
from: definitions; `ST2.FieldTransform` is transitive. -/
def E5_move : Prop := ∀ (x : ST2.State) (Γ Γ' : LoopCollection) (L L' : Loop) (side : Bool) (q : S08.QuantumPair) (e : Bool → S08.SphereClosureMap)
  (Δ : Bool → LoopCollection) (p : Fin 3 → ST2.Sphere), S08.CutRecord.Valid 2 ((x, Γ, L, side), q, e, Δ) → ST2.DistinctMarks p →
  ST2.FieldTransform 2 (ST2.normalizingMap p) (ST2.localField 2 (ST2.resampledState x p).1) (ST2.localField 2 x.1) →
  ((ST2.resampledState x p).2 : Measure ST2.Sphere) = (x.2 : Measure ST2.Sphere).map (ST2.normalizingMap p).symm →
  L.IsSimple → L'.IsSimple → (OnePoint.infty : ST3.Sphere) ∉ L'.trace →
  SeenThrough (ST2.normalizingMap p) Γ Γ' L L' →
  ∃ (side' : Bool) (e' : Bool → S08.SphereClosureMap), S08.sideDomain L side = ST2.normalizingMap p '' S08.sideDomain L' side' ∧
    S08.CutRecord.Valid 2 ((ST2.resampledState x p, Γ', L', side'), q, e', Δ)

/-- **The separated cut measure.** Take a cut of the two-ended sphere with its state `x` and three fresh area marks: the new state has the law `Pcrit`, the old
ends are two independent area samples in it, and the counted loop separates them. This gives the weight `2 v (1-v)` and a fair side.
from: E3_transfer, E3_product, E4_constant (by `pair_of`), E5_pair, E5_sphere, E5_valid, E5_move, E3_area, `S01.U2_4_Resampling` (`ST2.ResamplingInvariant`), `P170Count`,
`P170Exchange` (method), `S43.WholePlaneMobius`, LoopNames; measurable choice of the charts `e` (they are functions of the rest of the record). -/
def E5_cut : Prop := (∃ J, SphereCut J ∧ PairLaw (1 / Real.pi ^ 2) J) →
  ∃ J₀, S08.SeparatedCutMeasure 2 S08.criticalPalmConstant (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure LoopCollection)
    (ST3.nestedDiskLaw 1 zero_lt_one : Measure LoopCollection) J₀

/-- **Without separation**: divide by `2 v (1-v)`, which is positive for every loop.
from: `S08.P5_9g` second clause (`P170Count`), `S04.CircleLength`, full support of the critical area (`S01.L2_5`), `S08.U5_9_measurable`. -/
def E5_identity : Prop := (∃ J₀, S08.SeparatedCutMeasure 2 S08.criticalPalmConstant (ST2.Pcrit : Measure ST2.State)
    (ST3.cle4Law : Measure LoopCollection) (ST3.nestedDiskLaw 1 zero_lt_one : Measure LoopCollection) J₀) → S08.CriticalCutIdentity

/-- **All areas**: the area is an independent coordinate. from: definitions, products of measures. -/
def E5_scaled : Prop := S08.CriticalCutIdentity → S08.ScaledCutIdentity

/-- **The class of the mixtures.** from: `S08.U5_9_scale_class` (measure theory), σ-finiteness of `quantumPairLaw 2 C`, measurability of `S08.scalePair`. -/
def E5_class : Prop := S08.AllAreaClass

end CriticalFK.S49
