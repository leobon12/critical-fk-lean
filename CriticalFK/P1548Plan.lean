import CriticalFK.P1548Null
import CriticalFK.P1548Transfer
import CriticalFK.P1472Close
import CriticalFK.P1641Final
import CriticalFK.P1473
import CriticalFK.P551Final
import CriticalFK.P1761Assemble
import CriticalFK.P192Push

/-! PLAN of P1548: the open pieces of the plan for `P1548.Gap3` (the repaired text of `P598.Gap3`). All speak of extractions of random size on STANDARD BOREL spaces; the assembly at the end goes to a standard copy.
`Pairs`: for an input v fixed, facts for almost all marks; the sample ω and the exploration r are tied only by the input. `Both`: the same for two alike inputs, with ONE null set of marks for each side
(the marks of the block of the second input are functions of those of the first, so the two null sets must not depend on each other's marks). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01
open K13 (Data IsExploration jointInput)
open P598 (Inside Marked BlockData Good)
open P1995 (mix)

section Quantifiers
variable {Ω : Type} [MeasurableSpace Ω]

/-- For ω and r with the same input, up to null sets of both. -/
def Pairs (y : RawSurfaceData Ω) (q : Kernel I01.SurfaceInput Data) (Φ : Ω → Full → Prop) : Prop :=
  ∃ (A : Set Ω) (B : Set Full), (∀ᵐ ω ∂y.primary.law, ω ∈ A) ∧ (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ ω ∈ A, ∀ r ∈ B, surfaceInput y ω = r.1.1 → Φ ω r

/-- For two alike inputs with samples; the marks avoid one null set on each side. -/
def Both (y : RawSurfaceData Ω) (q : Kernel I01.SurfaceInput Data) (U W : Window) (Φ : Ω → Full → MosaicMarks → Ω → Full → MosaicMarks → Prop) : Prop :=
  ∃ (A : Set Ω) (B : Set Full), (∀ᵐ ω ∂y.primary.law, ω ∈ A) ∧ (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ ω ∈ A, ∀ r ∈ B, ∀ ω' ∈ A, ∀ r' ∈ B, surfaceInput y ω = r.1.1 → surfaceInput y ω' = r'.1.1 →
    Twins U W r r' → ∃ N N' : Set MosaicMarks, mosaicMarkLaw N = 0 ∧ mosaicMarkLaw N' = 0 ∧ ∀ u ∉ N, ∀ u' ∉ N', Φ ω r u ω' r' u'

end Quantifiers

/-- The parts lie in W. -/
def Within (W : Window) (r : Full) (π : List Part) : Prop := ∀ P ∈ π, body r P ⊆ pt '' points W

/-- Reading. One Borel set of (input, chart, marks) is the set of the good AND nice charts, up to null sets.
Idea: `Good` is read by `P599` (`P1548.shared_reading`, `P1548Shared.lean`). `Nice` speaks of the code and of the closed sets `pieceAt`, `jumpAt`, `callerAt`. Their places (`P591.placesOf`) are Borel functions of input and marks: `pieceAt` is the
refined part from 0 to 1 (`P1994Cells.whole_region`, `P599.Gap4`, `P599.Gap8`), the disks behind jumps and the two roots as in `P1471.Gap4_of`, `P591`. A closed set A lies in B, or A lies in the union of finitely many closed sets, iff this can be read from
the rational unions of balls (`P591.gaugeRead`). Unlike `Good`, `Nice` needs no block limits. For codes without `Separable` or without stability the set is empty. -/
def Gap11 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
  ∃ H : Set Marked, MeasurableSet H ∧ ∀ e, ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ((surfaceInput y z.1,(e,z.2)) ∈ H ↔ Good .marks y K (points W) e z ∧ Nice y K e z)

/-- Supply. Almost every sample has a chart which is good and nice, with positive mass of marks.
Idea: `P1994.good_charts` with other choices. Take a finite union O of rational balls, pt K ⊆ O, closure in pt W, and take one group: the pieces which meet O (in increasing order). The schedules `P1629.Grown` give codes with `Normal`; fine cutoffs
(`P1994.supply`, exploration mesh) make the pieces which meet O small, so they stay in W and something is left (`HasReservoir`). `P1629.typical_ae` gives a stable code for EVERY group and `Separable` from `Normal` and `Free`. `Airy`: on every ring the
slices which are not in the group must have a point which the group leaves free from inside; choose the marks of the rings after the group is known, as in the proof of `P1629.Free` (`P1630.Gap3_of`, `P1629.free_of`). Finitely many limit sets which miss
the open set O stay away from it for almost every choice of the balls. -/
def Gap12 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
  ∀ᵐ ω ∂y.primary.law, ∃ e, mosaicMarkLaw {u | Good .marks y K (points W) e (ω,u) ∧ Nice y K e (ω,u)} ≠ 0

/-- Parts. The block of a good nice chart is a family of parts of the input which fits and lies in W.
Idea: all names of a stable chart have tree addresses (`P2066.Gap1_of: P1995.Gap1`, `P1995.TreeName`, `Picks`); this gives `Reads`. Times: jumps of the request are births (`BornAt`), a mark has a density and is no birth. Limits of pieces: `P1996` (`span`, `IsSpan`, `IsRest`)
and `P2068` (`RingOf`, `ringPath`, `lift`) say pieceAt = `span`, `P598.rest`, turning point, `arc`. `Apart` from `PiecesDisjoint`; `marks` from `MarksSeparate` and because different seeds are different; `room` from `HasReservoir`; `loose` from `Airy`, if the ring
is cut in the chart, and if not, no part of the block lies behind it. Inside W: `P2071.pieces_inside`. -/
def Gap13 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
  Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, ∀ e J, Good .marks y K (points W) e (ω,u) → Tidy e.1 J → (∀ i ∈ J, i < (mosaicRequests e.1.key.requests).length) → Airy y e.1.key.requests J (ω,u) →
    ∃ π, ReadsAll r.1.1 e.1.key.requests u J π ∧ Fits r π ∧ Within W r π

/-- Matching; it speaks of inputs only. If r and r' are alike, a fitting family of parts of r in W has a partner in r', part by part, and the places of the marks are related by affine maps from ONE countable set.
Idea: `Passages`, `Ends`, `Rings` of `P598.Alike` give the partner of each part; for a jump use a short passage around the birth, for an arc at a start the same (the ring was found in W), for the central ring `SameRoot`. Lengths of arcs in W are lengths of h on U,
which is the same. The partner of a passage is unique, because its children lie in W; so neighbours go to neighbours, and nothing is used twice. `loose`: a gap which leaves W is free outside of W, a gap in W is the gap of r. `room`: closure W is compact in ℂ. Shifts of clocks: births
are dense and countable and go to births (`P2068.shifts`, `shift_mem`); shifts of rings: a rational point of the ring is visited finitely often by the other ring. -/
def Gap14 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ U W : Window, Inside W U →
  ∃ B : Set Full, (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ r ∈ B, ∀ r' ∈ B, Twins U W r r' → ∃ C : Set (ℝ × ℝ), C.Countable ∧ (∀ c ∈ C, c.1 ≠ 0) ∧ ∀ π, Fits r π → Within W r π →
    ∃ π', Fits r' π' ∧ List.Forall₂ (SamePart (points W) r r') π π' ∧ ∀ P' ∈ π', ∀ k x' φ', P'.Uses k x' φ' → ∃ P ∈ π, ∃ x φ, P.Uses k x φ ∧ ∃ c ∈ C, φ' = c.1 * φ + c.2

/-- Completion, first half: parts only. A family which fits is part of a finite tiling of the whole surface.
Idea: finitely many callers are concerned: the homes of the parts and all their ancestors. On the clock of each of them cut at the births behind which parts lie, and at the stops of the parts; between two cuts put one sweep, after the last a `rest`; every negative child
which is cut off gets its own clock, or one `rest` from `start`; on every ring which is cut fill each gap between the arcs of π with ONE arc, so `Fits.loose` gives `Tiling.loose`. New cuts carry new mark numbers, at times which are no births. Births are dense
(`S14.PositiveJumpClock`), so `Apart` and the covering are statements about intervals. Induction on the finite set of addresses. No seeds, no lists of requests. -/
def Gap15 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) →
  ∃ B : Set Full, (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ r ∈ B, ∀ π, Fits r π → ∃ ρ, Tiling r π ρ

/-- Completion, second half: the list. A tiling is asked for by a list of requests in normal form, and stays one when the marks which do not belong to π move a little.
Idea: name every caller by one small cutoff per parent and by ranks (`TreeName`, `Picks`: finitely many children are larger; perimeters are never equal to a rational cutoff, nor to a rational multiple of the blue perimeter); bands: rational lo < position < hi, one band for
each mark number, w₀ = (position - lo)/(hi - lo). The order of the requests is free (`Mosaic.Ordered` holds for every list, because `piecePredecessor` looks below i only), so the parts of π can be asked for in their own order at increasing places J: put them first.
Every list of requests has a number h. Moving: the conditions of `Tiling` are open in the free marks, except that a mark is no birth, which holds for almost all seeds (births are countable); `loose`: choose y inside of the arc. `NormalQ`: `P1629Normal.lean`. -/
def Gap16 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) →
  ∃ B : Set Full, (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ r ∈ B, ∀ π ρ, Fits r π → Tiling r π ρ → ∃ (h : ℕ) (J l : List ℕ) (w₀ : Seeds) (V : Set Seeds), Line h J ∧ (∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) ∧
    V ∈ 𝓝 w₀ ∧ ∀ᵐ w ∂seedsLaw, mix (tags π) w₀ w ∈ V → Tiles r h (mix (tags π) w₀ w,l) J π

/-- Settling. For almost all marks: if a list cuts the input into a tiling, then the finite maps are cut by it too from some size on, and they settle on one code with the block J.
Idea: births, perimeters and ranks of the input are the limits of those of the finite maps (`S48.TreeExists`, `S48.FanTheorem`), so the names, times and jumps are found from some size on; `Tiling` gives every clause of `finiteMosaicAdmissible` (cover, `PiecesDisjoint`, one name
for each caller), so `eventuallyAdmissible`. `P1629.typical_ae` then gives the stable code for the group J, `Normal` from `Tiles.normal`, and `Separable` from `Normal` and `Free`; `Free` from `Tiling.loose` (`P1629.free_of`). `HasReservoir` from `Fits.room`.
`Airy` is `Tiling.loose`, because pieceAt = `arc` as in Gap13. -/
def Gap17 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) →
  Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, ∀ (h : ℕ) (J : List ℕ) (π : List Part), Line h J → Fits r π → Tiles r h u J π →
    ∃ e : LocalChartType, e.1.key.requests = h ∧ Tidy e.1 J ∧ Stands y e (ω,u) ∧ Airy y h J (ω,u)

/-- Protection. A chart which reads the partner family is good and nice too.
Idea: partners show the same closed sets in W (`SamePart`: `SamePassage` and `SameEnd` with `KidMatch`, `SameArc`; pieceAt as in Gap13), so the pieces of J' stay in W and cover the open set O = pt⁻¹ of the balls of `Round`. Another piece i of the second chart does not meet O: sweeps and
terminals have dense interior and `PiecesDisjoint`; an arc or a jump in O lies on a ring or at a birth which the first input shows there too, and there it belongs to J, so `Tiling.apart` excludes it. This gives `Round`; `BlockProtects` and `PiecesNear` from `P2071.protects_of_apart`,
`PlacesInside` from `P2071.inside_of_pieces`. -/
def Gap18 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (U W : Window), IsCompact K → K ⊆ points W → Inside W U →
  Both y q U W fun ω r u ω' r' u' => ∀ e e' J J' π π', Good .marks y K (points W) e (ω,u) → Nice y K e (ω,u) → Tidy e.1 J → ReadsAll r.1.1 e.1.key.requests u J π → Fits r π → Within W r π →
    Stands y e' (ω',u') → Tidy e'.1 J' → Airy y e'.1.key.requests J' (ω',u') → Fits r' π' → Tiles r' e'.1.key.requests u' J' π' → List.Forall₂ (SamePart (points W) r r') π π' →
      Good .marks y K (points W) e' (ω',u') ∧ Nice y K e' (ω',u')

/-- Equal data. Two good charts whose blocks ask for partner families have the same block data. This needs `min t 1` in `I01.refinedCell`: without it a part of a slice with a fraction t > 1 would run out of the block.
Idea: kinds of the requests and colours: `Reads` and equal signs. Rows (`P598.kindCode`): `pieceRows` and `transportRows` see only the pieces of the block, in their order; the interfaces of the block have the same occurrences, because the pieces are the same sets with the same
lengths; tools: `P2070Chain`, `P2070Ends`, `P2070Atoms`, `P1629.Normal`. Entry data: `scaleParameter` = lengths of arcs, durations and side increments of the passages (`SamePassage`), modes and trees of the terminals (`SameEnd`) and children (`SameChild`), signs from `cutSign`. Places:
refined parts at equal fractions (`P1996`: `cutTime`, `span`; for arcs `SameArc`). `Shows` fixes d and d' by limits. No new marks are needed: both sides are read for typical marks. -/
def Gap19 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (U W : Window), IsCompact K → K ⊆ points W → Inside W U →
  Both y q U W fun ω r u ω' r' u' => ∀ e e' J J' π π' d d', Good .marks y K (points W) e (ω,u) → Tidy e.1 J → ReadsAll r.1.1 e.1.key.requests u J π → Fits r π → Within W r π → Shows y e (ω,u) d →
    Good .marks y K (points W) e' (ω',u') → Tidy e'.1 J' → ReadsAll r'.1.1 e'.1.key.requests u' J' π' → Fits r' π' → Shows y e' (ω',u') d' → List.Forall₂ (SamePart (points W) r r') π π' → d = d'

/-! ### Assembly -/

section One
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Almost every r has a sample ω in A with its input. -/
theorem sample_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.U6_1b) {y : RawSurfaceData Ω} (hy : IsSurface .free y) {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y)) {A : Set Ω}
    (hA : ∀ᵐ ω ∂y.primary.law, ω ∈ A) : ∀ᵐ r ∂jointInput y q, ∃ ω ∈ A, surfaceInput y ω = r.1.1 := by
  obtain ⟨hp,hm⟩ := P589.SurfaceInputMeasurable_of .free Ω y hy
  have h3 : StandardBorelSpace I01.SurfaceInput := P599.surfaceInput_standard
  have : IsMarkovKernel q := hq.1
  have h1 : ∀ᵐ v ∂inputLaw y, ∃ ω ∈ A, surfaceInput y ω = v := by
    have e : inputLaw y = y.primary.law.map hm.mk := Measure.map_congr hm.ae_eq_mk
    rw [e]
    refine P192.ae_map_push hm.measurable_mk ?_
    filter_upwards [hA,hm.ae_eq_mk] with ω h1 h2 using ⟨ω,h1,h2⟩
  have hF : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have h4 : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  have : IsFiniteMeasure (inputLaw y) := by unfold inputLaw; infer_instance
  have h5 : SFinite (fieldInputLaw .marks y) := by rw [P1761.painted_eq hC h6 hy]; unfold P1761.painted; infer_instance
  have h2 : ∀ᵐ v ∂fieldInputLaw .marks y, ∃ ω ∈ A, surfaceInput y ω = v.1 := by
    rw [P1761.painted_eq hC h6 hy]
    exact P599.ae_fst_compProd _ _ h1
  exact P599.ae_fst_compProd _ _ h2

/-- **One null set of data goes from the second input to the first.** -/
theorem null_of_twins (g3 : Gap13) (g4 : Gap14) (g5 : Gap15) (g6 : Gap16) (g7 : Gap17) (g8 : Gap18) (g9 : Gap19)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.U6_1b) {y : RawSurfaceData Ω} (hy : IsSurface .free y) {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y))
    {K : Set ℂ} {U W : Window} (hK : IsCompact K) (hKW : K ⊆ points W) (hWU : Inside W U) {H : Set Marked} {f : Marked → BlockData}
    (hH : ∀ e, ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ((surfaceInput y z.1,(e,z.2)) ∈ H ↔ Good .marks y K (points W) e z ∧ Nice y K e z))
    (hf : ∀ e, ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, Good .marks y K (points W) e z → Shows y e z (f (surfaceInput y z.1,(e,z.2)))) :
    ∃ S : Set Full, (∀ᵐ r ∂jointInput y q, r ∈ S) ∧ ∀ r ∈ S, ∀ r' ∈ S, Twins U W r r' → ∀ M : Set BlockData,
      (∀ e, ∀ᵐ u ∂mosaicMarkLaw, (r'.1.1,(e,u)) ∈ H → f (r'.1.1,(e,u)) ∉ M) → ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,(e,u)) ∈ H → f (r.1.1,(e,u)) ∉ M := by
  have sf := P599.marks_sfinite
  obtain ⟨A3,B3,a3,b3,k3⟩ := g3 Ω y hy q hq K W hK hKW
  obtain ⟨B4,b4,k4⟩ := g4 Ω y hy q hq U W hWU
  obtain ⟨B5,b5,k5⟩ := g5 Ω y hy q hq
  obtain ⟨B6,b6,k6⟩ := g6 Ω y hy q hq
  obtain ⟨A7,B7,a7,b7,k7⟩ := g7 Ω y hy q hq
  obtain ⟨A8,B8,a8,b8,k8⟩ := g8 Ω y hy q hq K U W hK hKW hWU
  obtain ⟨A9,B9,a9,b9,k9⟩ := g9 Ω y hy q hq K U W hK hKW hWU
  have a1 := ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (hH e)
  have a2 := ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (hf e)
  let A : Set Ω := {ω | ω ∈ A3 ∧ ω ∈ A7 ∧ ω ∈ A8 ∧ ω ∈ A9 ∧ (∀ e, ∀ᵐ u ∂mosaicMarkLaw, ((surfaceInput y ω,(e,u)) ∈ H ↔ Good .marks y K (points W) e (ω,u) ∧ Nice y K e (ω,u))) ∧
      ∀ e, ∀ᵐ u ∂mosaicMarkLaw, Good .marks y K (points W) e (ω,u) → Shows y e (ω,u) (f (surfaceInput y ω,(e,u)))}
  have hA : ∀ᵐ ω ∂y.primary.law, ω ∈ A := by
    filter_upwards [a3,a7,a8,a9,a1,a2] with ω h1 h2 h3 h4 h5 h6 using ⟨h1,h2,h3,h4,h5,h6⟩
  refine ⟨{r | r ∈ B3 ∧ r ∈ B4 ∧ r ∈ B5 ∧ r ∈ B6 ∧ r ∈ B7 ∧ r ∈ B8 ∧ r ∈ B9 ∧ ∃ ω ∈ A, surfaceInput y ω = r.1.1},?_,?_⟩
  · filter_upwards [b3,b4,b5,b6,b7,b8,b9,sample_of hC h6 hy hq hA] with r h1 h2 h3 h4 h5 h6 h7 h8 using ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  rintro r ⟨r3,r4,r5,r6,r7,r8,r9,ω,⟨w3,w7,w8,w9,w1,w2⟩,hω⟩ r' ⟨r3',r4',r5',r6',r7',r8',r9',ω',⟨w3',w7',w8',w9',w1',w2'⟩,hω'⟩ tw M hM e
  obtain ⟨C,hCc,hC0,hC1⟩ := k4 r r4 r' r4' tw
  obtain ⟨N8,N8',n8,n8',k8⟩ := k8 ω w8 r r8 ω' w8' r' r8' hω hω' tw
  obtain ⟨N9,N9',n9,n9',k9⟩ := k9 ω w9 r r9 ω' w9' r' r9' hω hω' tw
  -- the exceptional marks of the second input
  let Q : MosaicMarks → Prop := fun u => u ∉ N8' ∧ u ∉ N9' ∧ (∀ e, (r'.1.1,(e,u)) ∈ H → f (r'.1.1,(e,u)) ∉ M) ∧ (∀ e, ((surfaceInput y ω',(e,u)) ∈ H ↔ Good .marks y K (points W) e (ω',u) ∧ Nice y K e (ω',u))) ∧
    (∀ e, Good .marks y K (points W) e (ω',u) → Shows y e (ω',u) (f (surfaceInput y ω',(e,u)))) ∧
    ∀ (h : ℕ) (J : List ℕ) (π : List Part), Line h J → Fits r' π → Tiles r' h u J π → ∃ e : LocalChartType, e.1.key.requests = h ∧ Tidy e.1 J ∧ Stands y e (ω',u) ∧ Airy y h J (ω',u)
  have hQ : ∀ᵐ u ∂mosaicMarkLaw, Q u := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 n8',measure_eq_zero_iff_ae_notMem.1 n9',ae_all_iff.2 hM,ae_all_iff.2 w1',ae_all_iff.2 w2',k7 ω' w7' r' r7' hω'] with u h1 h2 h3 h4 h5 h6
      using ⟨h1,h2,h3,h4,h5,h6⟩
  have hB : mosaicMarkLaw {u | ¬ Q u} = 0 := ae_iff.1 hQ
  have aff : ∀ᵐ u ∂mosaicMarkLaw, ∀ (T : Finset ℕ) (l : List ℕ) (w₀ : Seeds), (∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) → (∀ k ∈ T, ∃ c ∈ bandMaps C, w₀ (4,[],k) = c.1 * u.1 (4,[],k) + c.2) →
      ∀ᵐ w ∂seedsLaw, (mix (T : Set ℕ) w₀ w,l) ∉ {u | ¬ Q u} := P2068.marks_ae.2 fun _ => affine_marks hB (bandMaps_countable hCc) bandMaps_slope
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 n8,measure_eq_zero_iff_ae_notMem.1 n9,w1 e,w2 e,k3 ω w3 r r3 hω,aff] with u u8 u9 u1 u2 u3 u4 hu hM'
  obtain ⟨hg,hn⟩ := u1.1 (hω ▸ hu)
  obtain ⟨J,hJ,ha,_,-,hJn⟩ := id hn
  obtain ⟨π,p1,p2,p3⟩ := u3 e J hg hJ (fun i hi => ((hJn i).1 hi).1) ha
  obtain ⟨π',s1,s2,s3⟩ := hC1 π p2 p3
  obtain ⟨ρ,hρ⟩ := k5 r' r5' π' s1
  obtain ⟨h',J',l',w₀,V,j1,j2,j3,j4⟩ := k6 r' r6' π' ρ s1 hρ
  have hT := tags_finite π'
  have near := frequently_ae_iff.2 (P1995.near_pos j2 (mix_near (K := tags π') j3))
  have hm : ∀ k ∈ hT.toFinset, ∃ c ∈ bandMaps C, w₀ (4,[],k) = c.1 * u.1 (4,[],k) + c.2 := by
    intro k hk
    have hk' : k ∈ tags π' := hT.mem_toFinset.1 hk
    obtain ⟨P',hP',x',φ',hu'⟩ := id hk'
    obtain ⟨P,hP,x,φ,hu1,c,hc,hφ⟩ := s3 P' hP' k x' φ' hu'
    obtain ⟨w,z1,z2⟩ := (near.and_eventually j4).exists
    obtain ⟨lo,hi,l1,l2⟩ := reads_tag p1 hP hu1
    obtain ⟨lo',hi',l3,l4⟩ := reads_tag (z2 z1).block hP' hu'
    obtain ⟨d,hd,e1⟩ := time_affine hc (hC0 c hc) l1 l3 (by rw [l4, l2, hφ])
    refine ⟨d,hd,?_⟩
    rw [← e1]
    simp [mix, hk']
  have h8 := u4 hT.toFinset l' w₀ j2 hm
  rw [hT.coe_toFinset] at h8
  obtain ⟨w,z3,z1,z2⟩ := (near.and_eventually (h8.and j4)).exists
  have z4 := z2 z3
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := not_not.1 z1
  obtain ⟨e',rfl,t1,t2,t3⟩ := v6 h' J' π' j1 s1 z4
  obtain ⟨t4,t5⟩ := k8 u u8 _ v1 e e' J J' π π' hg hn hJ p1 p2 p3 t2 t1 t3 s1 z4 s2
  have t6 := k9 u u9 _ v2 e e' J J' π π' _ _ hg hJ p1 p2 p3 (u2 hg) t4 t1 z4.block s1 (v5 e' t4) s2
  have t7 := v3 e' (hω' ▸ (v4 e').2 ⟨t4,t5⟩)
  refine t7 ?_
  rw [← hω, t6, hω'] at hM'
  exact hM'

end One

/-- **`P1548.Gap3`, the repaired text of `P598.Gap3`, from the nine pieces.** -/
theorem Gap3_plan (hm : CriticalFK.I01.MosaicLimitsExist) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw)
    (h1 : CriticalFK.S02.T1_1) (h6 : CriticalFK.S10.U6_1b) (g1 : CriticalFK.P1548.Gap11) (g2 : CriticalFK.P1548.Gap12) (g3 : CriticalFK.P1548.Gap13) (g4 : CriticalFK.P1548.Gap14) (g5 : CriticalFK.P1548.Gap15)
    (g6 : CriticalFK.P1548.Gap16) (g7 : CriticalFK.P1548.Gap17) (g8 : CriticalFK.P1548.Gap18) (g9 : CriticalFK.P1548.Gap19) : CriticalFK.P1548.Gap3 := by
  intro Ω m x T F L hb q hq K U W hK hKW hWU
  have sf := P599.marks_sfinite
  have hx : IsSurface .free x := hb.1
  obtain ⟨Ω',_,_,y,-,-,-,hg,-,-⟩ := P1641.Gap5_of hm hT hF h9 hC Ω x hx id 0 strictMono_id
  have hy : IsSurface .free y := hg.raw
  have eL : inputLaw y = inputLaw x := hg.law
  have eF : fieldInputLaw .marks y = fieldInputLaw .marks x := by rw [P1761.painted_eq hC h6 hy, P1761.painted_eq hC h6 hx, eL]
  have eJ : jointInput y q = jointInput x q := by unfold jointInput; rw [eF]
  obtain ⟨px,mx⟩ := P589.SurfaceInputMeasurable_of .free Ω x hx
  obtain ⟨py,my⟩ := P589.SurfaceInputMeasurable_of .free Ω' y hy
  obtain ⟨G₀,f₀,mG,mf,hR⟩ := shared_reading (P1468.Gap1_of hT hF) (P1469.Gap2_of hT hF) (P1470.Gap3_of hT hF) (P1471.Gap4_of hT hF) (P1472.Gap5_of hT hF h1 hC h9) (P1473.Gap6_of hT hF h1 h9)
    (K14.P599Gap8 hT hF h1 hC h9) P551.ChartCutBorel_of P551.BlockReadoutBorel_of hK (points W)
  obtain ⟨H,mH,hH⟩ := g1 Ω' y hy K W hK hKW
  have slice (e : LocalChartType) : Measurable fun p : I01.SurfaceInput × MosaicMarks => ((p.1,(e,p.2)) : Marked) := by fun_prop
  -- good charts of the copy are good charts of x
  have sub : ∀ e, ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (surfaceInput x z.1,(e,z.2)) ∈ H → (surfaceInput x z.1,(e,z.2)) ∈ G₀ := fun e => by
    have mP : MeasurableSet {p : I01.SurfaceInput × MosaicMarks | (p.1,(e,p.2)) ∈ H → (p.1,(e,p.2)) ∈ G₀} := ((slice e) mH).imp ((slice e) mG)
    refine (slice_ae mx mP).2 ?_
    rw [← eL]
    refine (slice_ae my mP).1 ?_
    filter_upwards [hH e,(hR Ω' y hy e).1] with z z1 z2 z3 using z2.1.1 (z1.1 z3).1
  refine ⟨H,f₀,⟨mH,mf,fun e => ?_⟩,?_,?_⟩
  · filter_upwards [sub e,(hR Ω x hx e).1,(hR Ω x hx e).2 T F L hb] with z z1 z2 z3 z4
    have h := z2.1.2 (z1 z4)
    exact ⟨h,z3 h⟩
  · have mS : MeasurableSet {v : I01.SurfaceInput | ∃ e, mosaicMarkLaw {u | (v,(e,u)) ∈ H} ≠ 0} := by
      have e0 : {v : I01.SurfaceInput | ∃ e, mosaicMarkLaw {u | (v,(e,u)) ∈ H} ≠ 0} = ⋃ e : LocalChartType, {v | mosaicMarkLaw {u | (v,(e,u)) ∈ H} = 0}ᶜ := by ext v; simp
      rw [e0]
      exact .iUnion fun e => ((measurable_measure_prodMk_left ((slice e) mH)) (measurableSet_singleton 0)).compl
    have s1 : ∀ᵐ v ∂inputLaw x, ∃ e, mosaicMarkLaw {u | (v,(e,u)) ∈ H} ≠ 0 := by
      rw [← eL]
      refine (ae_map_iff my mS).2 ?_
      filter_upwards [g2 Ω' y hy K W hK hKW,ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (hH e)] with ω ⟨e,he⟩ h
      refine ⟨e,?_⟩
      refine fun h0 => he (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h e,measure_eq_zero_iff_ae_notMem.1 h0] with u k1 k2 k3 using k2 (k1.2 k3)
    have hF' : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
    have h4 : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
    have : IsFiniteMeasure (inputLaw x) := by unfold inputLaw; infer_instance
    have s2 : ∀ᵐ v ∂fieldInputLaw .marks x, ∃ e, mosaicMarkLaw {u | (v.1,(e,u)) ∈ H} ≠ 0 := by
      rw [P1761.painted_eq hC h6 hx]
      exact P599.ae_fst_compProd _ _ s1
    filter_upwards [s2] with v hv using kernel_ne_zero mH mf hv
  · obtain ⟨S,s1,s2⟩ := null_of_twins g3 g4 g5 g6 g7 g8 g9 hC h6 hy (q := q) (by rwa [eL]) hK hKW hWU (H := H) (f := f₀) hH fun e => (hR Ω' y hy e).1.mono fun z hz => hz.2
    rw [eJ] at s1
    exact ⟨S,s1,fun r hr r' hr' tw => below_iff mH mf (s2 r hr r' hr' tw)⟩

end CriticalFK.P1548
#print axioms CriticalFK.P1548.Gap3_plan
