import CriticalFK.P1012Outline
import CriticalFK.P1012Kernels

/-! Refinement of P801.Gap1. The kernel multiplication and the union law
with the added germ are proved in P1012Kernels. The remaining interfaces
separate exact-record descent, full characters, harmonicity, and heights. -/
noncomputable section
set_option autoImplicit false
namespace CriticalFK.P1012

/-- Descend the proved `union_germ_record` (P1012Kernels) to the exact
joined record. Approximate the union projection by alternating the two
individual conditional projections; their full means are already recorded.
Use P25.LSet.toGerm and P25.germ_eq (P25Union/P25Germ), retaining all tests.
The union complement's simple connectivity is already an explicit premise. -/
def Gap1 : Prop := P801.FullRecordUnion

/-- Construct the full distributional character law in the random
intersection, taking the full-record union theorem as an interface input.
Use P201.fill/ fill_fin (P201FillMain/P201Core), P38.ae_cell_property
(P38CellTransfer), and P201.exists_fu (P201Window) for exhaustion.
Retain flags via AdmissiblePair.markov on deterministic interior disks;
reveal the field on failure. Never assert independent realized records. -/
def Gap2 : Prop := S43.U6_1a → P801.FullRecordUnion → IntersectionCharacters

/-- Recover a harmonic representative from the full intersection kernel.
On each contained rational disk test the normalized Laplacians; their
equal residual and ambient variances, with Gaussian domination on the
retained event, force zero mean. Use countable Laplacians and Weyl regularity:
InteractingSLE/GFF/LocalSets/GermVersion.lean and
IGBlueprint/Lib/N42_1HarmonicLimit.lean. Keep the success event throughout. -/
def Gap3 : Prop := S43.U6_1a → IntersectionHarmonic

/-- Identify any harmonic intersection mean on a contained right cell.
Transfer the full single-cell kernel using P38CellTransfer and
P203Generations; compare conditional means at equal residual covariance
(P25.sq_eq_of_char in P25Germ and P25.germ_eq), after the aligned real shift.
Countable bump tests and harmonic continuity give every point on one
almost-sure event. No assertion is made off cellEvent. -/
def Gap4 : Prop := S43.U6_1a → ContainedMean

/-- Exact original target, with no alteration of its records or tests. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    P801.Gap1 := by
  intro hF
  exact jointLocality_of h1 (intersectionExistence_of (h2 hF h1) (h3 hF)) (h4 hF)

end CriticalFK.P1012
