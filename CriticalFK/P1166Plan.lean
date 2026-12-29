import CriticalFK.P1166Final
import CriticalFK.P203Plan

/-! Plan for `P1084.Gap2` by unsigned rerooting. Given the unsigned loops the signs
are fair and the level is uniform, so the field on either side of a counted loop has
the character `loopChar`, a function of the unsigned loops. The identity on bounded
sides (proved here from P1165) passes to the sphere, is moved by `z ↦ 1/(z-q)` to
the side of the pole, and gives the limit of the replaced disk identity. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- Fair signs of the nested disk loops, from the fair labels of one layer.
Condition on the generations below the depth of a node; the next labels are fair given
the next closed set (`S43.U6_1a_signs`, `S43.FairLabels`), also jointly in all cells, by
`P203.root_sign_resampling_joint` and the files P203FairHierarchy; the unsigned tree of the
later generations is unchanged by these signs. Induct on the largest depth of the chosen slots,
translate slots to addresses with `P203.signedDiskSystem`. The statement is the same as
`P203.Gap1`: a proof of either one closes both. -/
def Gap1 : Prop := S43.U6_1a → S43.U6_1a_signs → DiskSignFactorization

/-- Character of the field at a counted disk loop given the unsigned loops.
At an address condition on the generation layers up to depth `n` (`P1165.weighted_fresh`,
`P1165.node_read`): the character is `P1165.layerChar`, the mean is the sum of ±2λ over the
loops of depth `≤ n` around a point. On one side of the wall only loops separating a point from
the wall count, in the regions `awayRegion`; average their signs with `DiskSignFactorization`,
giving the product of `loopCos`. The two phases of `diskPalm` make the level independent of
the other signs. Let `n → ∞`: the remaining Green variance tends to zero (P203GenerationRecovery),
the product converges by `multipliable_loopCos`. -/
def Gap2 : Prop := S43.U6_1a → DiskSignFactorization → ∀ p : Bool, DiskCharacter p

/-- Every compact plane set is surrounded by a loop of the limit system. By
`SphereGeometry.cle` the unmarked law is a whole-plane nested CLE4. That arbitrarily
small loops surround 0 is a local event which has probability tending to one in the disks
(`LocalDiskLimit`, nested generations around 0 shrink: `P38` stopped inradius files). The inversion
(`unmarked_toPole` with `q = 0`) turns small loops around 0 into loops around large disks;
`P203.valid_enumerates_unmarked` returns from the unmarked collection to the walls. -/
def Gap3 : Prop := S43.U6_1a → S43.WholePlaneMobius → ∀ (p : Bool) (Q : Measure WallSample),
  SphereGeometry p Q → LocalDiskLimit p Q → Enclosed Q

/-- Limits of counted local observables. For fixed `m ≥ n` keep only the loops in the disk of
index `m`. This truncated collection is a measurable function of the local wall counting, and by
`LocalObservable` it gives the same value of `D` whenever a loop of that disk surrounds the disk
of index `n`. The sum of `D` over the walls of `B`, cut at a level `K`, is then a bounded function
of the local readout: `LocalDiskLimit` gives its limit. The error is at most the mass on the
absence of a surrounding loop, small by `Enclosed` for `m` large (also in the disks, the event being
local), plus the tail `count > K`, small by the second moment of `DiskWindow`
(`P1024.second_moment_limit`, `P1084.sphereWindow_finite`). -/
def Gap4 : Prop := S43.U6_1a → ∀ (p : Bool) (Q : Measure WallSample),
  SphereGeometry p Q → LocalDiskLimit p Q → Enclosed Q → DiskPassage p Q

/-- Uniform sign and level given the unsigned loops. In a finite disk the stored left point is
`pole` or the first rational point inside the loop (`P203.nodeWall`, `rationalPoint_mem_cell`), the
sign is fair by `DiskSignFactorization`, and the two phases `diskBoundary p e` shift the level by two;
so the four walls `labelled p e k L` have equal weight against every bounded function of the unsigned
loops. For functions which are `LocalObservable` pass to `Q` with `DiskPassage`, on the windows of
`CountingControl`. Such functions of the loops in larger and larger disks determine the measure by
`Enclosed` (functions of the loops in disk `m`, on the event that a loop in disk `m` surrounds
disk `n`, are local). -/
def Gap5 : Prop := S43.U6_1a → DiskSignFactorization → ∀ (p : Bool) (Q : Measure WallSample),
  SphereGeometry p Q → LocalDiskLimit p Q → CountingControl p Q → DiskPassage p Q →
  Enclosed Q → UniformLabels p Q

/-- **Assembly.** Of the premises `Sources` only `family` and `mobius` are used. -/
theorem Gap2_plan (hs : S43.U6_1a_signs) (h1 : CriticalFK.P1166.Gap1)
    (h2 : CriticalFK.P1166.Gap2) (h3 : CriticalFK.P1166.Gap3) (h4 : CriticalFK.P1166.Gap4)
    (h5 : CriticalFK.P1166.Gap5) : CriticalFK.P1084.Gap2 := by
  intro h p Q hg hl hc _ B hB φ ψ hsup
  have hF := h.family
  have hd := h1 hF hs
  have he := h3 hF h.mobius p Q hg hl
  have hp := h4 hF p Q hg hl he
  exact innerDefect_tendsto hF h.mobius hg hl hc (h2 hF hd p) hp (h5 hF hd p Q hg hl hc hp he)
    hB hsup

#print axioms Gap2_plan

end CriticalFK.P1166
