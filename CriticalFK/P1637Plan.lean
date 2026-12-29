import CriticalFK.P1637Bare
import CriticalFK.P1637Tree
import CriticalFK.P1637Restrict
import CriticalFK.P1599Plan
import CriticalFK.P1833Producer
import CriticalFK.P1854Tree

/-! P1637, plan for `P1599.Gap1` (`P1599.WholeSupply`). ONE extraction along ALL sizes 1, 2, 3, ... is built, with almost sure
convergence along the whole sequence. Proved: it then serves every sequence of whole sizes, with no subsequence
(`P1637Restrict`); the assembly before the marks (`P1637Bare`); moving an extraction by a random homeomorphism (`P1637Carry`);
two welds of one pair differ by a homeomorphism (`P1637Weld`); E drawn again from the tree alone is neutral (`P1637Kernel`,
`P1637Marks`); the frame is even on the event "third mark red" (`P1637Frame`). Definitions of the pieces: `P1637Defs`, `P1637Tree`. -/
noncomputable section
open MeasureTheory Filter
namespace CriticalFK.P1637

/-- `S48.PairPlacement` along the WHOLE sequence of scales: finite pairs of all sizes placed on one glued sphere, almost surely
convergent, with the blue disk embedded in the orientation of the sphere (`Upright`). Idea: `S48.FanTheorem` gives for each precision
(1/m, depth m) couplings of the finite fan of size k with the limit fan for all large k. Let m(j) grow slowly with j and let the bad
events at j have probability p(j) tending to 0, not summable. To get almost sure convergence without a subsequence use one
uniform variable per side for all j (the argument of Dudley and Skorokhod): cut the space of fans into finitely many cells of small
diameter; for each j the mass of a cell is almost the same for the finite law, and the finite sample is chosen in the same cell
except when the common uniform variable is below p(j); as p(j) tends to 0, every positive value of it is bad finitely often only.
The rest is the proof of `P660.PairPlacement_of` with the identity as subsequence. `Upright`: `e false` may be the restriction of the identity. -/
def Gap1 : Prop := PlacedAll

/-- The conformal embedding of the glued pair, as a kernel from the pair of fans to the marked sphere with places of the cells. Idea:
`S08.P5_9` (scaled cut identity) gives the law of the marked sphere with total area cut along the central loop: two unit
disks with common length, uniform relative root. Disintegrate over the pair of disks with roots, then draw the inner fans
(they are conditionally independent of the sphere given the disks). `Fits` says what is read off: total area exp(2h), area measure, central
loop with blue side inside, lengths, loops, places. Chart of the sphere: three fresh independent area points at 0, 1, infinity, the third
CONDITIONED to lie on the red side; the marks are three more independent area points: this gives `FreeMarks` and `EvenFace` (with the colour of
the point 0 and the places of the cells in the chart; all are one function H of the surface and its frame: `evenFace_of_frames` in P1637Frames). The two
absolute continuities: law of the height against the Gaussian law, `mixedLength` has a positive density. Files: P599Kernel
(`map_compProd_pull`), P495, P589Surface, P538. -/
def Gap2 : Prop := EmbeddingExists

/-- Two pairs of fans with the same tree (paths of both sides, sizes, areas, sources, targets; no maps) have cells which correspond under a
homeomorphism of the sphere which keeps the orientation. The first doubt (an arc which meets no cell could be collapsed to a point) is answered by
P1700: `S07.ExactContacts` reads all contacts from the path, so both skeletons are quotients of one compact set by one relation. The plan of
P1700 (`P1700.Gap3_plan`, from `S48.FanMesh`) has three pieces; the two welds are joined by `homeo_of_fibres` of P1637Weld. -/
def Gap3 : Prop := CellsAgree

/-- Same tree and same cells on the sphere: then area, loops and lengths agree, so a marked sphere which fits to one pair fits to the other.
Idea: total length and total area are read at the addresses of the two roots; the areas of all cells are in the tree, late cells are small and
their boundaries have no area, so the two pushed forward measures agree (sum over the cells of one generation plus the null trace). A loop of
the disk is found by the fan: its trace is the closure of the union of the boundaries of the cells cut off on the same side
along a chain of addresses, its length is a jump in the path. `central` and `sides`: the cells of the two roots. `flag`, `simple`, `cells`:
the same words. The bijection of the loops: composition of the given one with the correspondence by addresses. Files: P661Node (what
the tree contains), P661Marks (`side_good`), P660Fill, P156, P495. -/
def Gap4 : Prop := CellsFit

/-- From placed fans to the comparison of the whole marked spheres, without marks: mesh, areas, loops with lengths, central loop with the
areas of its sides, area and degree of the filling, unit, and positive orientation from some size on. Idea: the tree of the
extraction is the tree of q almost surely (limits are unique, `PrimaryLabels`). Cells of a late generation are small and their finite areas converge,
so the placed areas converge; every macroscopic loop is found by the fan at a finite address, its trace is squeezed between small cells,
the rest is small. This is `S09.P5_16` and `S09.P5_17` for this placement: use them and their proofs. `positive`: a placement near `Upright`
welds on the blue disk cannot be the mirror image, by the order of three boundary labels. Files: P661 (`Placed`), P551, P538, P1513. -/
def Gap5 : Prop := SpatialFromPlaced

/-- Placements which are random variables and all positive, given that some exist. Idea: for almost every sample the sequence of placements
satisfies countably many conditions with quantifiers over rational numbers, sizes and codes; they read only the tree, the finite maps and E
without its marks. So the set of (reading, sequence of charts with inverses) is Borel, or analytic, and a universally measurable
section exists (Jankov, von Neumann); change it on a null set. The limit cell enters through its closure, which is read from the places
(`ballUnion`). A placement which is not positive (finitely many) is replaced by the uniformization. New sample space: the readings.
The marks stay free given the new charts, because these are functions of the reading and of `erase E`. Test: chart and finite map give the
placement back. Files: P1599Defs (`MapPair`), P192Standard, P599Pull, P539, P1639 files (countable tests), `freeMarks_congr`. -/
def Gap6 : Prop := ChartsChosen

/-- The three finite marks, last. Idea: given maps, charts and E without marks, the marks of E are three independent area points; the placed
finite areas converge weakly to the area of the sphere. Parametrize all these measures by one uniform variable per mark (Skorokhod on the sphere,
Borel in the measure), so that finite uniform flags f(j) converge to the mark almost surely along the whole sequence. Replace the
finite marks by these; the law of the finite map stays `pairLaw`, since its marks are uniform given the rest. The new marks
change the uniformization, so the charts: continuity of the normalization in the three marks (`P1382Place`). Neutrality does not see
the finite marks. The comparison of the marked maps follows from `BareSpatial` with the placement as witness; mosaics from
`I01.MosaicLimitsExist`. Files: P1382Place, P599Kernel, P589Surface, P599Pull. -/
def Gap7 : Prop := MarksPlaced

/-- **One input law for all whole sizes (with the exploration, from `hR`; the embedding is that of `hR`, `Gap2` serves `treeDetermines_of` only), with the frame even on the event "third mark red"** (the repaired `wholeSupply_even`), with free
marks (`P1833.free_of_bare`) and the exact law of sphere and central loop (from `Gap2`). -/
theorem wholeSupply_red_plan (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a4 : S48.FanExists)
    (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (hR : H18.RealizedExists) : ∃ (Λ : Measure I01.SurfaceInput) (J : ℝ → Measure P1599.FullStage), P1599.Supply Λ J P1599.wholeSizes ∧ I01.EvenRed Λ ∧
      I01.FreeMarks Λ ∧ P1816.MixedPair Λ := by
  obtain ⟨Ω, _, _, x, hx, hsc, he, hm⟩ := bare_of hR (fun _ _ _ _ _ _ _ _ h => P1854.tree_meas h) a1 a2 a6 h1 (treeDetermines_of h2 h3 h4) h5
    (P := fun j : ℕ => (j : ℝ) + 1) (fun j => by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨Ω', _, _, y, ⟨b1, b2⟩, hy⟩ := h6 Ω x hx
  obtain ⟨Ω'', _, _, z, ⟨c1, c2⟩, d1, d2, d3⟩ := h7 Ω' y hy
  refine ⟨_, _, supply_of_all a3 a5 a6 d1 (c1.trans (b1.trans hsc)) d2 d3, ?_⟩
  change I01.EvenRed (z.primary.law.map (I01.surfaceInput z)) ∧ I01.FreeMarks (z.primary.law.map (I01.surfaceInput z)) ∧
    P1816.MixedPair (z.primary.law.map (I01.surfaceInput z))
  rw [c2, b2]; exact ⟨he, P1833.free_of_bare hx, hm⟩

/-- **The goal.** -/
theorem Gap1_plan (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a4 : S48.FanExists)
    (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (hR : H18.RealizedExists) : CriticalFK.P1599.Gap1 := by
  exact wholeSupply_red_plan a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h7 hR

/-- The hypothesis `I01.IsSharedInput` can be satisfied. -/
theorem sharedInput_plan (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a4 : S48.FanExists)
    (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (hR : H18.RealizedExists) : ∃ Λ, I01.IsSharedInput Λ := by
  obtain ⟨Λ, J, h, h'⟩ := wholeSupply_red_plan a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h7 hR
  exact ⟨Λ, ⟨J, h⟩, h'⟩

end CriticalFK.P1637
#print axioms CriticalFK.P1637.wholeSupply_red_plan
#print axioms CriticalFK.P1637.Gap1_plan
