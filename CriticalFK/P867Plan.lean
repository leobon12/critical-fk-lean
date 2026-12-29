import CriticalFK.P867Outline

/-! P867: `P550.Gap4` from four facts. The measure theory (a dependent code is removed together with a
null set of marks, `independent_support`) and the algebra (`exists_relation`, `null_of`) are proved in
`P867Outline.lean`; why the schedule has to be changed at all is proved in `P867Twins.lean`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P867
open I01

/-- Remove double bridge requests from a stable support. Two requests `.bridge a ε`, `.bridge a δ` may
name the same jump (`TwinAt`, `P867Twins.lean`); such a code is never independent
(`not_independent_of_twins`). Idea: E is a countable union over the rank list l and the
eventual code c; fix one pair of positive mass. Whether i, j are twins can be read from the port signature
(the active slot in front of the jump), so it is the same on all realizations of c. Keep of each class of
twins the request with the LARGEST cutoff: a jump above it has a rank for every smaller cutoff, so each
realization of the new code gives one of the old code, and the old rows can be translated. Delete the
other requests and their ranks, renumber `.beforeJump i`, `.afterJump i`. The set of cells is the same,
so completeness and coverage stay. New set of marks: seeds of the fixed part times one list
(measurable by `P532Measurability`, `P551Marks`). Files: I01DefsMosaicRequests,
I01DefsMosaics, I01DefsChartCompiler, I01DefsSlotChart, P550Support. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ B (b : S12.PrivateBuffers B ST1.Sphere), b.Separated → ∀ᵐ ω ∂p.law,
      P550.SupportedCharts p b ω Rows → P550.SupportedCharts p b ω fun c => Rows c ∧ NoTwins c

/-- No integer relation with a macroscopic part, for charts with separate marks. This is the mathematics
of `P881.Gap1` and `P878.Gap2` (P1354), but independence is not assumed (here it is the aim):
the hypothesis is `NoTwins`; and no neutral mark is used at two places (`Separate`). Idea: divide by
`p.scale j`: Y/P tends to the limit sizes, side changes and marks, e/P tends to 0, so the limits satisfy a
homogeneous linear relation. Expose them in the order of the schedule: each has a density given
the earlier ones (jump sizes: Levy counting; side changes: stable law at a positive time;
sources and cuts: uniform and independent, because marks are separate), and the arcs of the central ring add
up to 1. So the relation has probability zero. Use `HasMosaicLimits`, `PrimaryLabels`, S07.P5_3, S08.L5_10,
`P881Defs`, `P551Marks`. Do it once for this statement and for `P881.Gap1`. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ c, Rows c ∧ NoTwins c → ∀ bound, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      z ∈ stableChartEvent p c bound → Separate c z.2 → ∀ α γ κ, α ≠ 0 → ¬ Holds p c z α γ κ

/-- No integer relation between the ring discrepancies alone. This is `P881.Gap2` for all codes
with rows, not only the independent ones; it implies `P881.Gap2` (`discrepancy_link` below), so ONE proof
serves both. Idea: take the last ring, in the order of exploration, of which a slice has a nonzero coefficient.
Given the past and the numbers of outer bases, the inner runs of its slices are independent geometric
variables under a weight which depends on their total only; hence a nontrivial integer combination has a fixed
value with probability at most C over the square root of the ring length, which tends to zero. If all
slices of the ring have the same coefficient use the law of the total. An event which holds from
some size on has at most the liminf of the probabilities (Fatou). Tied marks do no harm, they are part of the
conditioning. Use the exact ring kernels of S03/S08, F06, P163. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ c, Rows c → ∀ bound, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      z ∈ stableChartEvent p c bound → ∀ γ κ, γ ≠ 0 → ¬ Holds p c z 0 γ κ

/-- Charts in which one neutral mark is used at two places (other band, or other axis). Without the clause: if the mark u cuts one ring at u/2 and
1/2+u/2, an integer relation holds with asymptotic probability 1/2, so "from some size on" does not help;
independence speaks of ALL realizations and stays true. Idea: near a density point of the
stable event the conditional probability of `Realized` in a small macroscopic box tends to 1, but
the probability of a given nontrivial relation in this box has a limsup below 1, because ring lengths N
run through all residues and the floors of N(a_i+b_i u) with different (a_i,b_i), N and 1 are
linearly independent. So some realization violates the relation. The other integers as in Gap2 and
Gap3. Files: P1302Repair, I01DefsMosaics, P881Defs. -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ c, Rows c ∧ NoTwins c → ∀ bound, (p.law.prod mosaicMarkLaw)
      {z | z ∈ stableChartEvent p c bound ∧ ¬ Separate c z.2} ≠ 0 → c.Independent

theorem Gap4_plan (h1 : CriticalFK.P867.Gap1) (h2 : CriticalFK.P867.Gap2)
    (h3 : CriticalFK.P867.Gap3) (h4 : CriticalFK.P867.Gap4) : CriticalFK.P550.Gap4 := by
  intro _ _ Ω _ p hp hm B b hb
  have hN : Null (fun c => Rows c ∧ NoTwins c) p :=
    null_of _ p (h2 Ω p hp hm) (fun c hc => h3 Ω p hp hm c hc.1) (h4 Ω p hp hm)
  filter_upwards [h1 Ω p hp hm B b hb, independent_support hN] with ω h1 h2 hs
  obtain ⟨h, E, hE, hpos, hc⟩ := h2 B b (h1 hs)
  refine ⟨h, E, hE, hpos, fun m hm => ?_⟩
  obtain ⟨c, hr, hrest⟩ := hc m hm
  exact ⟨c, ⟨hr.1.1, hr.2⟩, hrest⟩

/-- `Gap3` also closes the piece of P881 on discrepancies. -/
theorem discrepancy_link (h3 : CriticalFK.P867.Gap3) : CriticalFK.P881.Gap2 := by
  intro Ω _ p hp c hc bound
  have hr : Rows c := by
    constructor <;> intro b i <;> have h := hc.2 b i <;> split <;> simp_all only
  filter_upwards [h3 Ω p (Or.inl hp.1) hp.2 c hr bound] with z hz hs γ κ hγ hh
  refine hz hs γ κ hγ (hh.mono fun j hj => ?_)
  simpa using hj

#print axioms Gap4_plan
#print axioms discrepancy_link

end CriticalFK.P867
