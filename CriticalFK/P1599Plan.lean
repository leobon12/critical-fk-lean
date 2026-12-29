import CriticalFK.P1599Exists
import CriticalFK.P557Plan
import CriticalFK.P538Plan
import CriticalFK.P599Plan

/-! P1599, plan for `P557.Gap1` (`P557.CouplingFamily`), p. 145, with ONE law of the embedded input (K33): the extraction x
of `P557.Gap1` has the hypothesis `IsSharedInput (inputLaw x)`. Proved in `P1599Glue`: single stages, reduction to one type of
stages after the first N, one diagonal for countably many sequences, gluing over one input. Proved in `P1599Exists`: the
existence statements of the raw extraction and of the family from Gap1, Gap4 and a recoupling. Open: Gap1, Gap4, Gap5;
Gap6 is proved in `P1642.lean`. The numbers 2, 3, 7 to 10 belonged to the random homeomorphism between two input laws;
they are dropped.
In all of them a FULL stage is (finite map, chart, inverse chart, sphere, height) with the embedded input. -/
noncomputable section
namespace CriticalFK.P1599

/-- One law of the full stage for every size n = 1, 2, ..., over one law Λ of the embedded input. It is NOT used for
`P557.Gap1` any more; it is the source of the existence statements (`rawSurfaceExtractionExists_of`,
`surfaceFamilyExists_of`). Idea: draw X = (T,E) with
law Λ; for each n couple the unmarked map of size n to T (S48.PairExtraction, S09.P5_16, S09.P5_18, S12.D7_1), so that a
countable list of discrepancies (labels, cells, meshes, areas, loops) tends to 0 in probability; choose for each n a
coupling which is optimal up to 1/n. Then E from q(T), last the three finite marks near the marks of E. Along a
sequence draw the stages independently given X and take errors with finite sum (Borel-Cantelli). Stages before N need
no convergence. -/
def Gap1 : Prop := WholeSupply

/-- From sizes n = 1, 2, .. to all sizes P > 0, with lengths bounded below. For P ≥ 1 take n = ⌊P⌋ and the density d of
pairLaw P against pairLaw n (`P539.palmWeight_quot`, `P659.pairLaw_probability`); d reads the unmarked map only. Keep the
stage of size n with probability min(1,d), else draw a fresh map from the remaining mass, independent of the input,
with a chart of fixed length (identity chart: placement = uniformization). Refusals have probability tending to 0, so
along a subsequence almost surely finitely many; the tree keeps its law, neutrality stays. For P < 1 always fresh. The
bound: the kept part is at most the law of size n, and each of the finitely many n ≤ M has positive length almost surely
(P515, P345Quantile, `P557.quantile_pos`). Test first that d tends to 1 in mean when P/n tends to 1. -/
def Gap4 : Prop := AllSizes

/-- The stages of an arbitrary extraction x on a standard Borel space, along a subsequence with the first N kept, with the
input law of x, such that every further subsequence is an extraction. Record finite maps, both charts, tree, sphere, height
and places; draw them on the product of these Polish spaces; rebuild the placement from chart and uniformization. Birth
past, routes, sources and targets must be random variables; x does not say that they are: read them from the tree, or from
limits of finite labels. Closure under subsequences: validity of requests settles almost surely (`P542.Settled`,
`P542.surface_restrict`, P551Stability; `I01.MosaicLimitsExist` gives the mosaics). Clauses "there is a set or a path" need
a Borel form or universally measurable sets. Files P599Pull, P539, P192Standard. Cut into seven pieces in `P1641Plan`. -/
def Gap5 : Prop := StandardCopy

/-- PROVED in `P1642.lean` (`P1642.Gap6_of`). Finitely many stages may be replaced. Sample space: product of the space of y
and of the spaces of w 0, ..., w (N-1); it is standard Borel. Stage j < N is stage k j of w j, all else is y. -/
def Gap6 : Prop := PrefixChange

theorem Gap1_plan (h4 : CriticalFK.P1599.Gap4) (h5 : CriticalFK.P1599.Gap5) (h6 : CriticalFK.P1599.Gap6) :
    CriticalFK.P557.Gap1 := P557.Gap1_of_sizes h4 h5 h6

/-- The raw extraction, pp. 124--128. -/
theorem RawSurfaceExtractionExists_plan (h1 : CriticalFK.P1599.Gap1) (h4 : CriticalFK.P1599.Gap4)
    (hR : CriticalFK.I01.RawDecoratedRecoupling) : CriticalFK.I01.RawSurfaceExtractionExists :=
  P538.RawSurfaceExtractionExists_plan h1 h4 hR

/-- Countably many extractions over one input, pp. 134, 159. -/
theorem SurfaceFamilyExists_plan (h1 : CriticalFK.P1599.Gap1) (h4 : CriticalFK.P1599.Gap4)
    (hR : CriticalFK.P557.Gap2) : CriticalFK.I01.SurfaceFamilyExists := P599.SurfaceFamilyExists_plan h1 h4 hR

end CriticalFK.P1599

#print axioms CriticalFK.P1599.Gap1_plan
#print axioms CriticalFK.P1599.RawSurfaceExtractionExists_plan
#print axioms CriticalFK.P1599.SurfaceFamilyExists_plan
