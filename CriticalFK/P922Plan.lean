import CriticalFK.P922Charts

/-! P922: full-height sphere comparison through four separate chart operations. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P922

/-- Identify the truncated sphere observations with the explicit end-marked
cylinder observations. Use P54.chargedSample_law and planeSample_state_field
(P54SampleLocal), P54.charged_mul (P54EndChart), and P555.measurable_fieldGauge.
Use N24_4.scale_preserving and N28_4.isWPField_move for the independent auxiliary
field. P922Charts supplies joint measurability. Expand both heightMix summands. -/
def Gap1 : Prop :=
  S01.P2_6 → S01.P2_6_ends → S01.L2_2 → ∀ x n,
    (truncatedSphere x n).map (P555.pairRestriction x n) = markedLocal x n

/-- Absorb the nonzero area sample into the independent complex multiplier.
Use P54.planeSampleLaw_fst and planeSampleLaw_nonzero (P54SampleTransport).
For a mark z and cylinder translation s replace a by exp(-s)*a/z;
the nondegenerate planar Gaussian is equivalent under this multiplication.
Fubini removes the mark; discarding the second exclusion only enlarges the law. -/
def Gap2 : Prop :=
  S01.P2_6 → S01.L2_2 → ∀ x n,
    markedLocal x n ≪ cylinderLocal S14.unitPairFieldLaw x n

/-- Transfer each safe affine chart through the already proved full-height
P922.unit_cylinder_compact_ac (P922Cylinder). For each fixed gauge its
inverse closed disk is compact away from zero. Factor chartRead through
cylinderWithAux on that inverse window, retaining the whole auxiliary field;
integrate over gauges and heightMix using P922.measurable_chartRead and Fubini. -/
def Gap3 : Prop :=
  S01.E2_1 → ∀ x n,
    cylinderLocal S14.unitPairFieldLaw x n ≪
      cylinderLocal S14.arbitraryPairFieldLaw x n

/-- Compare the arbitrary cylinder in each safe affine chart with an ordinary
full-height plane restriction. Use P35.slab_class and the freeNull/ordinary_free
argument of P342.fixed_end (P342Main), extending its translation to the affine
inverse. P53.reference_comp_ac supplies the conformal pinned comparison;
the independent height and the smooth charge are handled before restoring J. -/
def Gap4 : Prop :=
  S15.U8_2_localclass → ∀ x n,
    cylinderLocal S14.arbitraryPairFieldLaw x n ≪
      P555.ordinaryReference.map (P555.pairRestriction x n)

theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h26 : S01.P2_6) (hends : S01.P2_6_ends) (h22 : S01.L2_2)
    (hE : S01.E2_1) : P555.Gap4 := by
  intro hlocal
  apply Filter.Eventually.of_forall
  intro x
  refine ⟨truncatedSphere x, truncatedSphere_mono x, truncatedSphere_le x,
    truncatedSphere_exhausts x, ?_⟩
  intro n
  rw [h1 h26 hends h22 x n]
  exact (h2 h26 h22 x n).trans ((h3 hE x n).trans (h4 hlocal x n))

end CriticalFK.P922

#print axioms CriticalFK.P922.Gap4_plan
