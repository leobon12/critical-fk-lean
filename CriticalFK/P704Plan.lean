import CriticalFK.P704Main
import CriticalFK.S08StatementsRoutes
import CriticalFK.S16StatementsReconstruction

/-! PLAN for `I01.U8_7c_actual`, `I01.U8_7e_actual`, `I01.P8_7_actual`.

Route (pp.151--153). Take the surface with a FRESH triple of area marks (Gap8). At every size the embedded input is then drawn
from the tree without looking at the marked map, so given the tree and the `label` (state, loops, height, colours) it tells nothing
about the profiles, which the bare maps read (Gap3). The tree is settled by the `history` (sources, targets, signs, central loop:
Gap6, Gap7), and given the bare map the history has a law which is a function of the label (Gap4, Gap5). So the tree tells
nothing either. The old marks are recovered from the labels in the two charts (Gap1), and the two fields tell the label (Gap2). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- The labels in the charts `sphere` and `marks` tell the marks, and the marks are spread like area. Idea: if two triples give
one label in the chart `marks`, a Möbius map keeps area and loops. No two loops have the same two side areas (add t times a bump
inside of one loop to the field: one t at most gives equality; quasi-invariance of the field and Fubini), so the map keeps every
loop; loops of small diameter lie near every point, so it is the identity. Then (label, marks) ↦ (label, label) is injective on a
Borel set of full measure: Lusin--Souslin (`Measurable.measurableEmbedding`) gives ρ. Second half: law(state, loops, marks) has a density
by `IsSurface`; the colour number is one of two functions of the core, so on each of the two pieces nothing new happens. Use
`gaugeLabel`, P49ThreeMarks, `S09.sphereMarkedLaw`, `S01.criticalChaos`. -/
def Gap1 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksFromLabels x ∧ MarksSpread x

/-- The embedded input tells the colours, and the two coloured fields tell the label. Idea: `L8_6` reads area and state from the
real field (height = half of the logarithm of the total critical area) and all walls with their levels from J; the loops are the
walls. The root node of the tree knows the area of the blue side of the central loop (`rootArea`), sides alternate from loop to loop,
and the most even loop is unique; this is R. By the choice in `colouredSample` the blue sides have mean 0 mod 4 at the central loop,
hence at all loops: F reads the blue area of the most even loop. The shift by half a period keeps the law of (J, walls), so
P6.1 and `FieldInputMeasurable` hold after it. In the chart of the marks: conformal covariance of area and walls.
Use P704Colours (`wallBlue_measurable`, `fst_surfaceLaw'`), `kernel_markov`, P589, P203, P206. -/
def Gap2 : Prop :=
  FieldInputMeasurable → S16.L8_6 → S10.P6_1 →
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ColoursFromInput x ∧ LabelFromFields x

/-- The uniformized finite maps, moved to the chart of the marks, are near the identity in PROBABILITY, and the label in this chart
is readable by the bare maps. Idea: if the first fails along a subsequence, a further subsequence, coupled again, has all limits
with length unit one, and the second half of `P8_5_surface` gives a contradiction; or take the step "in probability" from the proof
of P8.5 (S16.U8_5a--e), where no unit is needed. Then `SpatialComparison` (area, loops, marks) moved by maps near the identity
gives the uniformized area and loops in probability; size gives the height; `mainBlue` converges, because the most even
loop is unique. Limits in probability are readable: `near_read` in P704Near (make it public). The profiles are already
done there (`profiles_read`). -/
def Gap3 : Prop :=
  P8_5_surface → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → κ.Shared x →
    MarksNear x ∧ ∀ C, MeasurableSet C → ReadSet x (label .marks x ⁻¹' C)

/-- Exact, at one size: given the bare map and the central flag, the signs of the loops are fair coins, and the sources and
target lists of the fresh callers, completed by extra seeds, are uniform and independent of all this. Idea: signs, sources and
targets are different coordinates of the tape. Induction on the length of the address: the caller at a is decided by the
signs and the seeds of its ancestors; its own key was not read before, because the key is the colour with the set of boundary
edges (`EmbeddedDisk.key`) and the peeled edge of an ancestor never returns; keys at two addresses are different for the
same reason, or because the disks are disjoint. A coordinate chosen by the past among those not yet read is uniform given the past.
All choices are Borel: finitely many thresholds for each target. Use P560Subtrees, P189, `finiteCaller`. -/
def Gap4 : Prop :=
  ∀ (k : ℕ) (t : ST1.Flag (ST4.size k)),
    ((finiteLaw k).prod poolLaw).map (fun p => ((p.1.1,fun i : ℕ => loopSign p.1.2 i),poolOf ⟨k,(p.1,t)⟩ p.2)) =
      ((ST1.sampleMeasure (ST4.size k)).prod (Measure.infinitePi fun _ : ℕ => S08.fairSide)).prod poolLaw

/-- The sampler: given the bare map, the law of the history is in the limit a function of the label. Idea: the density `palmWeight` reads
only the perimeters of the central loop, so given the bare map the central loop is drawn with the normalized weights of the loops, and by
Gap4 signs and pool are free. A bounded continuous G integrated over this is a function of the uniformized area, loops, blue
sides, weights and total mass. In the limit: replace the few large loops by those of the label (blue side by the colour number); the small ones
have little weight, uniformly, by E3.1 and P5.17. The convergence is in L¹ because G is bounded and `MarksNear` moves everything
to the chart of the marks; so the bound holds for all events of the bare map at once. For exact sizes the same with constant mass.
Use P589, `S09.FullLoopComparison`, `S08.criticalLoopPalm`. -/
def Gap5 : Prop :=
  Gap4 → S03.E3_1a → S03.E3_1b → S09.P5_16 → S09.P5_17 →
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    SamplerAt x (label .marks x)

/-- The two root cells, and one step of the tree at an address where a new source is read, are settled by the histories. Idea: the root
cells are the two sides of the central loop. If the cell at a is known and a is fresh, the pool gives source and targets of a, the
signed loops in the cell give the route (page 63: the trunk is measurable from the signed loops, `S44.Q13_layer`), and route with targets give
node and children. A function of the limit data which is Borel is settled, since tests of the history are dense in L¹
(Lusin) and the finite data converge (`PrimaryLabels`, `PrimaryCellComparison`, `MarksNear`). The tools `Settled.comp`,
`Settled.prod`, `settled_pi`, `settled_approx` are in P704Settled. The limit law of a node given its disk is that
of P5.11, D7.1. -/
def Gap6 : Prop :=
  S08.P5_11 → S09.P5_16 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    Settled x (cellRead x []) ∧ Settled x (cellRead x [0]) ∧ ∀ a, Settled x (past x a) → Settled x (step x a true)

/-- The same at an address which goes on with the target list of an ancestor (or has no caller). Idea: the last fresh address b before a is
known from the nodes in the past, its target list from the pool, its rim from its cell and its source; the targets which are still on the
boundary of the cell at a are known, so the next target is the first one in the list (`FanCaller.target`). The active point is where
the last piece was cut off: it is the common point of the boundaries of the cell at a and its parent's rest, read from the past.
Then the route is again a function of the signed loops in the cell. Points on the boundary are met in the limit without ties, because the
targets are uniform on the rim. Use `S44.Q13_layer`, `S44.Q13_transport`, S48DefsFan (`IsFan`, `FanSpace.given`), S08.P5_11
(countable target coupling), P704Settled. -/
def Gap7 : Prop :=
  S08.P5_11 → S09.P5_16 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    ∀ a, Settled x (past x a) → Settled x (step x a false)

/-- The surface with fresh marks. Idea: on Ω × [0,1]³ keep sizes, maps without marks, tape, central loop, tree, placements and X. Skorokhod
map Φ (Blackwell--Dubins; for measures on the sphere: a Borel coding and quantiles): Φ(μ,u) has law μ and is continuous in μ at almost
every u. New limit marks Φ(area of the limit,u_i); new finite marks: Φ(placed area of map j,u_i) moved back by the placement. They have
the right laws (finite marks are uniform given the map), and they converge, so `IsSurface` stays true with the same kind and the
same sequence. No new subsequence and no convergence of the values in the new chart is needed; only their measurability: for a fixed
homeomorphism the values are countable infima (P502), and the chart is Borel in the sample. `neutral`: X without the new marks is
neutral for ALL unmarked maps together, and u is independent of everything. The marks of the limit of x are area marks given all the
rest of the input, so the input law stays the same (`SurfaceKind.Shared.congr`). Use P101 (`P101J1*`), P589Surface, P542Restrict. -/
def Gap8 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (X : Ω' → SurfaceInput), IsFresh x T y X

section Assembly
variable (hf : FieldInputMeasurable) (hP : P8_5_surface) (hL : S16.L8_6) (hW : S10.P6_1) (hE : S03.E3_1a) (hE' : S03.E3_1b)
  (hR : S08.P5_11) (hC : S09.P5_16) (hA : S09.P5_17)
  (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
include hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8

theorem fieldsDecide_plan : FieldsDecide' := by
  intro κ Ω _ x T hx hsh hT hl g hg _ K _
  obtain ⟨Ω', _, y, X, f⟩ := h8 κ Ω x T hx hsh hT hl
  obtain ⟨κ', hy, hys⟩ := f.surface
  obtain ⟨hn, hr⟩ := h3 hP κ' Ω' y hy hys
  obtain ⟨b, r, hs⟩ := h6 hR hC κ' Ω' y hy hn
  obtain ⟨hc, hF⟩ := h2 hf hL hW κ Ω x hx
  exact decide_of_fresh hf hx hl f hn hr (h5 h4 hE hE' hC hA κ' Ω' y hy hn)
    (tree_settled b r fun a s => s.rec (h7 hR hC κ' Ω' y hy hn a) (hs a)) (h1 κ' Ω' y hy).1 (h1 κ Ω x hx).2 hc hF g hg K

theorem U8_7c_plan' : U8_7c_actual' :=
  U8_7c_from' hf (fieldsDecide_plan hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8)

theorem U8_7e_plan' : U8_7e_actual' :=
  U8_7e_from' hf (fieldsDecide_plan hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8)

theorem U8_7c_plan : I01.U8_7c_actual := U8_7c_plan' hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8

theorem U8_7e_plan : I01.U8_7e_actual := U8_7e_plan' hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8

end Assembly

end CriticalFK.P704
