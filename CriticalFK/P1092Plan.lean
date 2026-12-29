import CriticalFK.P1092Resample

/-! The remaining analytic steps for `P1022.Gap1` concern one fixed resampling
law. None assumes another gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1092
open S10 P801 P1022 P203

/-- Exact original marginals after simultaneous interior resampling.
Use `interiorProjection_markov` and `IsMarkovDecomposition.map_pair_eq`
in InteractingSLE/GFF/Markov.lean. Identify the restriction of `freshNoise`
with the projected noise in each smaller ambient disk using its centered
Gaussian characteristic functional (`N22_1AmbientGaussian`, `N22_1FieldChar`).
Then apply `Measure.map_prod_map`. -/
def Gap1 : Prop :=
  ∀ (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (P : Measure (DiskPair R T)), FieldPair p e f R T P →
    FieldPair p e f R T (resampledLaw p e f n R T hR hT P)

/-- Agreement on a larger collar survives erasure and common resampling.
For a period-aligned input pair, prove that its two interior projections
coincide on the intermediate disk. Use Gaussian-energy projection locality
and invariance under harmonic constants (`GFF/Markov.lean`,
`N22_1AmbientIso.lean`); the outer collar gives room for cutoff tests.
The fresh terms have identical restrictions, so the original shift survives.
Use `measurable_resampleReadout` to push the event bound. -/
def Gap2 : Prop :=
  ∀ (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T),
    n + 2 ≤ R → n + 2 ≤ T →
    ∀ P : Measure (DiskPair R T), FieldPair p e f R T P →
    (resampledLaw p e f n R T hR hT P) (FieldAgreement n R T)ᶜ ≤
      P (FieldAgreement (n + 2) R T)ᶜ

/-- Joint-exterior Markov property with the output agreement flag retained.
Decompose the fresh intermediate-disk noise on each smaller STABLE window D.
Its zero-D component is independent of both erased fields and the fresh
exterior; the agreement flag depends only on their harmonic difference.
Recover the first field's harmonic mean from its exterior using cutoff
measurability (`N25_1.proper_cutoff_orth_mem_supported`: orthogonal to all tests
off D means supported in every neighbourhood V of the closure); `StableWindow`
with `N25_1.norm_sq_proj_supportedEnergy` replaces the collar limit. Push the conditional characters to the output pair. -/
def Gap3 : Prop :=
  ∀ (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (P : Measure (DiskPair R T)), FieldPair p e f R T P →
    @InteriorMarkov _ (agreementFlags n R T) Prod.instMeasurableSpace
      (resampledLaw p e f n R T hR hT P)
      (fieldBall R) (fieldBall T) (fieldBall n)
      Prod.fst Prod.snd (FieldAgreement n R T)

theorem bufferedRepair_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : BufferedRoundRepair := by
  intro p e f n R T hR hT P hp
  have hR' : n + 1 ≤ R := by omega
  have hT' : n + 1 ≤ T := by omega
  refine ⟨resampledLaw p e f n R T hR' hT' P, agreementFlags n R T,
    FieldAgreement n R T, h1 p e f n R T hR' hT' P hp,
    agreementFlags_le (by omega) (by omega), agreementFlags_success n R T,
    ?_, h3 p e f n R T hR' hT' P hp, h2 p e f n R T hR' hT' hR hT P hp⟩
  exact ae_of_all _ fun x hx => aligned_of_agreement (by omega) (by omega) hx

theorem Gap1_repaired_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : RoundGap1 :=
  Gap1_outline rawCouplings (bufferedRepair_plan h1 h2 h3)

/-- The exact target of the shared plan. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P1022.Gap1 :=
  Gap1_repaired_plan h1 h2 h3

#print axioms Gap1_plan
end CriticalFK.P1092
