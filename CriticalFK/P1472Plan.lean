import CriticalFK.P1472Places
import CriticalFK.P1472Reader
import CriticalFK.P1472Cuts

/-! P1472: PLAN for `P599.Gap5`: places of the parts of the pieces between two rational fractions, one Borel function for all surfaces of one kind.

The limit of a part is the set of a `P1823.Shape` (empty, window, germ, arc), made of the loops of the marked sphere (`P1823.limits_ae`, from the
pieces Gap1, Gap2, Gap6, Gap7 of the plan P1823, which speak about any one surface). `P1472Places.places_of_shape`: so it is enough to read the
SHAPE of the part from tree and marks. Two pieces are left: the shape of a part which is no ring, and the shape of a part of a ring. They are
`P1823.Gap4` and `P1823.Gap5` with the function chosen before the surface; the choice is `P1472Reader.shared_limit` (proved). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1472
open I01 P1823

/-- The shape of a part of a sweep, a terminal or a bridge is ONE Borel function of tree and marks, for all surfaces of one kind (`P1823.Gap4`
with the function before the surface). Function: take a finite reading `F: ℝ → PalmSample × MosaicMarks → ℝ × ℝ × ℝ` (code of the least address a with
`finiteCaller x a = mosaicCaller x n`, n the caller of the request; first and last step of the part over `F05.peelingTime P`), Borel by `P963Scales`,
`P1115`; it converges along every `P1819.Track` with (tree, marks) in `P1472.Generic`, so `P1472.shared_limit` (G := `Generic`, `generic_ae`) gives one
Borel limit; decode it to a `Shape` (kind 0 if the two times are equal). Convergence: `Track.fit`, `P1374.follow` (the address; different
addresses have different callers from some size on, `P1483.names_ev`), `P1160.end_of`, `P1374.at_tendsto`. `Follows` at the sample: `P1692.base_ae`,
`P1160.quiet_ae`, `generic_free` (a fraction strictly between two cuts is no jump), `P1692.sweep_long` (the ends differ), `P1692.jump_end`;
`Separate` forbids `.beforeJump` at the start and `.afterJump` at the end of a sweep (as in `P1692.sweep_not_jump`) and `.beforeJump` for a terminal. Part of a sweep
= `exploredCell`: `P1374.sweep_eq`; fractions outside [0,1] are cut off by `drop`, `take`. Terminal: kind 2, `P1160.end_life`; bridge: kind 3,
`P1374.jump_selected`; fresh or absent: kind 0, `P1823.no_piece`. If P1845 (`P1823.Gap4`) is finished, take its lemmas about one
sample. -/
def Gap1 : Prop :=
  CriticalFK.P1823.Gap3 → ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
    (∀ r, pieceRequest c b k = some r → isRing r = false) → SharedShape κ c b k s t

/-- The shape of a part of a ring (face, chunk, central ring) is ONE Borel function of tree and marks, for all surfaces of one kind (`P1823.Gap5`
with the function before the surface). Kind 4, or 0 if the interval is empty. Finite reading, to be put into `P1472.shared_limit`: code of the address of
the fresh child in the ring (`[]` for the central ring) and the two ends of the slice as fractions of its rim; for a face step the inner slot r
is the boundary slot (sum - r) mod sum of the child (`P1646.face_ring`), so on one side of the caller the interval is mirrored (the side is the coordinate of
the path which jumps up, it settles along a `Track`); central ring: slot r itself (`P1646.central_ring`). The ends converge: outer counts by the marks
(`P1819.ring_limit`, `chunk_limit`), inner counts by `SliceBalance` at every good sample, so `HasMosaicLimits` is not needed. `FollowsArc`: the
child is positive (`SignAt`); a label strictly inside the interval has its edge in the slice (`P1343Ring.label_sits`, `P1646.Ring`, `P1681Count`,
`P1312.panel_label`, `central_label`); finitely many such edges come near to every point of the slice: `RingMesh` (short slices are small) and labels are dense
in the rim (`P661.marks_dense`, moved with `P1159.raw_has`, `P1159.exact_has`; positions converge by `PrimaryLabels`; `P1480` has the argument for fan
samples). `P1806.FineTrees'_of` gives fine trees. If P1846 (`P1823.Gap5`) is finished, take its lemmas about one sample. -/
def Gap2 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
    (∃ r, pieceRequest c b k = some r ∧ isRing r = true) → SharedShape κ c b k s t

/-- **`P599.Gap5` from the two pieces and five pieces of the plan P1823.** -/
theorem Gap5_plan (hC : CriticalFK.S02.CLE4SphereLaw) (g1 : CriticalFK.P1823.Gap1) (g2 : CriticalFK.P1823.Gap2) (g3 : CriticalFK.P1823.Gap3)
    (g6 : CriticalFK.P1823.Gap6) (g7 : CriticalFK.P1823.Gap7) (h1 : CriticalFK.P1472.Gap1) (h2 : CriticalFK.P1472.Gap2) :
    CriticalFK.P599.Gap5 := by
  intro κ c hc b k s t
  refine places_of_shape hC g1 g2 g6 g7 ?_
  by_cases h : ∃ r, pieceRequest c b k = some r ∧ isRing r = true
  · exact h2 κ c hc b k s t h
  · exact h1 g3 κ c hc b k s t fun r hr => by
      by_contra hn
      exact h ⟨r, hr, by simpa using hn⟩

end CriticalFK.P1472
#print axioms CriticalFK.P1472.Gap5_plan
