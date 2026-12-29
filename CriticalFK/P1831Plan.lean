import CriticalFK.P1831Limit
import CriticalFK.P1832Tour

/-! PLAN for the repaired `P704.Gap6`: the whole tree of a surface is settled (`treeSettled_plan`). This is all
which the plan of P704 uses of its Gap6 and Gap7 (`U8_7c_plan`, `U8_7e_plan`). The clause of K13 is a hypothesis: `Explored` for one surface,
`Installed` for all. Route: the finite histories have a limit (Gap1 to Gap4); two explorations with the same limit history have the same view,
sizes and branches (Gap5 to Gap7), so by `P1832.tour_same` the same tree; by Lusin separation (`K13.borel_reading`) the tree is a Borel
function of the limit history; such a function is settled (`P1832.settled_of_read`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704 K13
open P1832 (SameView SameRoots SameSides SameCaller SameEnds SameSize SameBranch SameStart Off)

/-- The copies agree with the definitions of P1832. -/
theorem limitHistory_eq (v : Input) (e : Pool) (ρ : Sph) : limitHistory v e ρ = P1832.limitHistory v e ρ := rfl

/-- There is a set S which is full for the exploration, such that R holds for any two elements of S. -/
def Generic (R : Input × Data → Input × Data → Prop) : Prop := ForExplored fun _ _ x q =>
  ∃ S : Set (Input × Data), (∀ᵐ r ∂(inputLaw x ⊗ₘ q), r ∈ S) ∧ ∀ r ∈ S, ∀ r' ∈ S, R r r'

/-- The finite histories are measurable in map, tape, marks and extra seeds. Idea: a `PalmSample` is a countable sum over sizes, maps and flags of
(marks × tape), so fix these (`P191.measurable_sigma_out`). The uniformization depends measurably on the marks (`P266.uniformizationMeasurable`,
`P266.uniformization_jointly_continuous`): this gives area, restricted area, start point; for the central loop and the loops use the proofs of
`areaRead_measurable`, `loopsRead_measurable` (P539Read). The signs are finitely many bits (`P1829.signs_measurable`, `P659.loopSign_measurable`). `poolOf`:
the caller at an address takes countably many values, each on a measurable set (`P1829Tree`, `firstKey_measurable`; `P1829.pool_measurable`). -/
def Gap1 : Prop := FiniteMeasurable

/-- The limit scene is a random variable, up to null sets. Idea: `P589.gaugeTarget_measurable` for area and loops; restricted area by its integrals
(`P589.Colours.component_measurable`, `P192.isOpen_jordan_side`; `FiniteMeasure` of the sphere: `P1832.finite_borel`); `limitPool` coordinate by
coordinate. Signed loops: `placed v a` is closed, so "a small ball meets the frontier" is "it meets the set and its complement", which the
bits of the input show; hence `HasSign` with the trace of the loop number n (`P493.enumLoop`, `P493.measurable_enumLoop`) is Borel, and `signed` is the
limit of finite collections of these loops (see also `P1830.Gap8`, same method). -/
def Gap2 : Prop := SceneMeasurable

/-- The scenes converge in probability (said with subsequences). Idea: `MarksNear` gives a subsequence along which the uniformized maps are
normalized like the limit (`P1828.normalizes`, `P1828.stray_tendsto`); then `P539.area_limit`, `P539.loops_limit`, `P539Volume` (`central_limit`, mass). Blue
side: `P705.blue_bit`, `P191.side_areas`; the central loop has no area. Signs: every loop of the limit is the frontier of the cell of a positive node (the
exploration `Realizes` the tree, cells fill the sphere); the finite caller there converges (`PrimaryCellComparison`), so its loop is the partner of the
limit loop in `loops_limit`, and its bit is that of the node, because nodes converge (`PrimaryLabels`). Pools: where the limit source is not 0
the finite caller is fresh from some size on, its source and labels converge, and label = fract(source + entry); where it is 0 the finite
caller is not fresh and `poolOf` shows e. A.e. facts for both kinds of surfaces: P1830Near, `P1828.surface_ae`. -/
def Gap3 : Prop := ScenesConverge

/-- The place of the marked link converges in probability, and the limit is the root point ρ of the exploration (jointly with the input). Idea:
slot 0 of the finite blue root disk is the marked link, and the finite source is the slot (source seed) × perimeter. So the part of the rim from slot 0
to the source is, up to small arcs, filled by the rims of the closed negative children of [] which the finite path shows (heights below the
running minimum), and these converge as cells and as intervals of labels. In the limit the same description gives ρ from the
source and its number (`K13.Visit.Enters.touch`, `sourceNumber`), so both are ONE function of the input: this is the joint law. Then `MarksNear`
moves the placed point to the uniformized one. Tools: `P1828.normalizes`, `PrimaryCellComparison`, `PrimaryLabels`, `S07.L5_1` (jumps dense at time 0),
`S09.P5_16`. The most doubtful piece about finite maps: start here. -/
def Gap4 : Prop := StartConverges

/-- The limit history tells real field, loops, the two roots and all signs. Idea: the area gives the state
(`P705.StateFromArea_of P1437.sphere_area_input`), the mass gives the height, so `realField`. The two signed collections together are all loops: every
loop has exactly one sign, since every loop is the wall of a caller which the tour enters (cells of late addresses are small) and
`Child` gives the node the bit `interiorSide`. The central loop with the restricted area tells the blue side, so the regions of both roots.
A caller of kind 0 is a side of a loop, its region tells loop and side, the bit follows from the sign of the loop. -/
def Gap5 : Prop := Generic fun r r' => ∀ e e', limitHistory r.1 e r.2.2 = limitHistory r'.1 e' r'.2.2 →
  SameView r r' ∧ SameRoots r r' ∧ SameSides r r'

/-- The same caller in the same real field has the same lengths and areas, whatever its chart; fresh visits with the same touching point
and the same numbers have the same ends; no source is the touching point. Idea: the two charts of one region differ by a Möbius map of the disk;
the disk of a chart is that of the real field pulled back (`S11.ValidQuantumChart`), its law has the class of the critical disk
(`K13.BirthMarginal`), and there area and length follow the chart (`S04.U4_3_intrinsic_version`, `S09.GoodReading`, `P157.mv`). Ends: the
fraction of the length from the touching point is injective, since the length has no atoms and full support (`S04.CircleLength`). `Off`:
the sources are fresh and uniform (`IsExploration.fresh`), countably many visits. -/
def Gap6 : Prop := Generic fun r r' => Off r ∧ (SameView r r' → (∀ n n', SameCaller r r' n n' → SameSize r r' n n') ∧ SameStart r r')

/-- The same caller with the same loops, signs and ends has the same branches on the sphere: length path, trunk at the jumps, disks cut off.
Idea: in the chart of a caller the signed field is a free field with constant value (`K13.BirthMarginal`), and the branch is the
exploration of Section 5 of this field. `S44.Q13_layer` (proved: `P465.Q13_layer_of`): it is a Borel function of the layer, that is, of the
outermost loops in the disk with their signs; these are the same on the sphere. `S44.Q13_transport` (`P463`), first and second part: the function
follows a Möbius change of the disk, for almost all pairs (chart, field); countably many callers and targets. The two signed fields may differ:
only their loops and signs agree. The length path follows from trunk, disks cut off and lengths (`SameSize`, `S07.branchPath`). The most doubtful piece about the limit. -/
def Gap7 : Prop := Generic fun r r' => SameView r r' → SameSides r r' →
  ∀ n n', SameCaller r r' n n' → SameEnds r r' n n' → ∀ k, SameBranch r r' n n' k

/-- The same limit history, the same tree. -/
theorem sameTree_plan (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : SameTree := by
  intro κ Ω _ x q h
  obtain ⟨A, a1, a2⟩ := h5 κ Ω x q h
  obtain ⟨B, b1, b2⟩ := h6 κ Ω x q h
  obtain ⟨C, c1, c2⟩ := h7 κ Ω x q h
  refine ⟨{r | r ∈ A ∧ r ∈ B ∧ r ∈ C ∧ Realizes r.1 r.2}, ?_, ?_⟩
  · filter_upwards [a1, b1, c1, h.tour.shown] with r r1 r2 r3 r4 using ⟨r1, r2, r3, r4⟩
  · rintro r ⟨r1, r2, r3, r4⟩ r' ⟨s1, s2, s3, s4⟩ e e' he
    obtain ⟨v1, v2, v3⟩ := a2 r r1 r' s1 e e' he
    obtain ⟨w1, w2⟩ := b2 r r2 r' s2
    obtain ⟨w3, w4⟩ := w2 v1
    have hp : P1832.limitPool r.1.1 e = P1832.limitPool r'.1.1 e' := congrArg (fun h : History => h.1.2.2) he
    have hr : r.2.2 = r'.2.2 := congrArg (fun h : History => h.2) he
    have t := (P1832.tour_same (e := e) (e' := e')
      ⟨r4, s4, v2, v3, w3, w4, w1, (b2 r' s2 r r2).1, fun n n' => c2 r r3 r' s3 v1 v3 n n', hp, hr⟩)
    exact congrArg (fun w => w.1) t

/-- **The repaired statement**: the tree of a surface with an exploration is settled. -/
def TreeSettled : Prop := ForExplored fun _ _ x _ => Settled x fun ω => (x.primary.limit ω).tree

theorem treeSettled_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : TreeSettled :=
  fun _ _ _ _ _ h => tree_settled_of h1 h2 h3 h4 (sameTree_plan h5 h6 h7) h

/-- The clause of K13 stands in `IsSurface`. After the exchange this is a projection. -/
def Installed : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → HasExploration (inputLaw x)

section Targets
variable (hf : FieldInputMeasurable) (hP : P8_5_surface) (hL : S16.L8_6) (hW : S10.P6_1) (hE : S03.E3_1a) (hE' : S03.E3_1b)
  (hC : S09.P5_16) (hA : S09.P5_17) (g1 : P704.Gap1) (g2 : P704.Gap2) (g3 : P704.Gap3) (g4 : P704.Gap4) (g5 : Gap5') (g8 : P704.Gap8)
  (hX : Installed) (hT : TreeSettled)
include hf hP hL hW hE hE' hC hA g1 g2 g3 g4 g5 g8 hX hT

theorem fieldsDecide_tree : FieldsDecide' := by
  intro κ Ω _ x T hx hsh hT' hl g hg _ K _
  obtain ⟨Ω', _, y, X, f⟩ := g8 κ Ω x T hx hsh hT' hl
  obtain ⟨κ', hy, hys⟩ := f.surface
  obtain ⟨hn, hr⟩ := g3 hP κ' Ω' y hy hys
  obtain ⟨hc, hD⟩ := g2 hf hL hW κ Ω x hx
  obtain ⟨q, hq⟩ := hX κ' Ω' y hy
  exact decide_of_fresh hf hx hl f hn hr (g5 g4 hE hE' hC hA κ' Ω' y hy hn) (hT κ' Ω' y q ⟨hy, hn, hq⟩)
    (g1 κ' Ω' y hy).1 (g1 κ Ω x hx).2 hc hD g hg K

theorem U8_7c_plan : I01.U8_7c_actual :=
  U8_7c_from' hf (fieldsDecide_tree hf hP hL hW hE hE' hC hA g1 g2 g3 g4 g5 g8 hX hT)

theorem U8_7e_plan : I01.U8_7e_actual :=
  U8_7e_from' hf (fieldsDecide_tree hf hP hL hW hE hE' hC hA g1 g2 g3 g4 g5 g8 hX hT)

end Targets

end CriticalFK.P1831
#print axioms CriticalFK.P1831.treeSettled_plan
#print axioms CriticalFK.P1831.U8_7c_plan
#print axioms CriticalFK.P1831.U8_7e_plan
