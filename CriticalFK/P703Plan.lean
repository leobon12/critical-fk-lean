import CriticalFK.P703Assemble
import CriticalFK.P703Rect
import CriticalFK.I01StatementsDiagonal

/-! P703, plan for `I01.P8_5_surface` (p. 150). `I01.ExactRectanglesConverge` is proved in `P703Rect.lean`.
Proved around the gaps: `P703Conf` (budgets, orientation, rotation and convergent tests give convergence of
the charts), `P703Orient` (homotopy class of the charts), `P703Surface`, `P703Transfer` (from a recoupling back to
the given surface), `P703Profiles` (close charts have equal profiles), `P703Assemble` (all together). -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P703
open CriticalFK.I01

/-- Recoupling for the maps with exactly n edges, pp.124--128: `I01.RawDecoratedRecoupling` with length unit one, for
`IsUnitChartExtraction`. Corrected text: every stage has its own copy of sphere and height.
Plan: `P1382Plan.lean`. -/
def Gap1 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    ∀ B : ℕ → Set (S09.SphereMarked × ℝ), (∀ c, MeasurableSet (B c)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsUnitChartExtraction (n ∘ r) y ∧ NearRawStages x y r B ∧
      HasRawELLimits y (fun _ => 1)

/-- Density budgets on the whole sphere for maps of random size, pp.147--148. Idea: Corollary 8.4a gives the advance
budget, 8.4b the ring budget away from 0, 1 and near no pole, in the repaired form with the hypothesis
`HasRawELLimits x 1` (`P542Repair.lean`: `C8_4a'`, `C8_4b'`; rings around 0, 1, ∞: cover the ring by finitely many small
rings which avoid the three points, `P542Cover.advance_of_rings`). Pass to the Möbius charts χ by a finite atlas:
χ maps a round ring in K to a ring which contains a round one of comparable shape, `P30.comparison'`. Bounded extremal
length from below gives an `S16.ELBudget` with energy at most 1 by choosing a nearly optimal density. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) →
    HasRawELLimits x (fun _ => 1) →
      ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω)

/-- The same budgets for maps with exactly n edges, p.148 ("by Lemma 7.27"). Idea: "all tests which force a crossing of
an ordinary ring have lower profile at least c" is an almost sure statement on the length profiles in a compact set.
It passes from random size to n edges by `I01.L7_27_actual`, on surfaces with common scales and units from
`I01.SurfaceFamilyExists`; the measurable set of bad profiles and the transfer are written in `P542Profiles.lean`
(`Bad`, `transfer`), the way back from tests to rings in `P542Volume.lean` (`rings_of_lower`). A subsequence is enough
because the tests of x converge. Then the atlas as in Gap2. -/
def Gap3 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    HasRawELLimits x (fun _ => 1) →
      ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω)

/-- A quarter turn does not change the germ of the rectangle readings, maps of random size, pp.144, 149. Idea: by the
squeeze `P703.exists_test` every directional reading at 0 is a countable limit of buffered tests in small balls, hence a
germ reading Φ of `germArray`; make it bounded by t ↦ t/(1+t). `I01.L8_2_similarity_actual` for `rawGermLaw x`, unit one,
gives one value c for the coordinates a(z - x) with a = 1 and with a = ±i, at almost every x and almost surely; the
second one turns the rectangle by a quarter turn (`S16.quarterAxis`). Exchange "almost every x" and "almost every ω" by
Fubini; joint measurability from continuity in x (`P703.tendsto_imageEL`) and `HasMeasurableCharts`. Proved: `P1383.Gap4Shared_final`. All readings (`HasSurfaceLimits`), which L8.2 needs, come from a recoupling of x
(`P557.Gap2` = `P1600.Gap2_of`). -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) →
    HasRawELLimits x (fun _ => 1) → ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z)
          (S16.quarterAxis i)

/-- Second name of `Gap4` (K37). -/
abbrev Gap4Shared : Prop := Gap4

/-- The same for maps with exactly n edges. Idea: `I01.ForActualGerms` does not cover the exact map with a central loop,
so use the transfer: for fixed z "the directional readings at z are unchanged by a quarter turn" is a Borel property of the
length profiles in one small ball about z (`P703.exists_test`), and it has probability one for random size by Gap4.
`I01.L7_27_actual` with `I01.SurfaceFamilyExists` gives it for n edges (pattern: `P542Profiles.transfer`, with another
set of bad profiles); then Fubini in z as in Gap4. -/
def Gap5 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    HasRawELLimits x (fun _ => 1) → ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z)
          (S16.quarterAxis i)

/-- Every homeomorphism F of the sphere is isotopic to the identity, or becomes so after a complex conjugation (Kneser).
Idea: move F(∞) to ∞ by a path of Möbius maps (`P495MobiusOrientation.matrix_path_positive`), so F is a homeomorphism of
the plane. Let φ be the Riemann map of F(disk), extended to the closed disk (`IGBlueprint.Lib.N8_2Normal`,
`MoT.S05M3.riemann`); k = φ⁻¹F on the disk is a homeomorphism. Its boundary map lifts to a monotone map of the line,
increasing after a conjugation; join it to the identity linearly and extend radially. So k is the identity on the
circle, and Alexander's trick inside the disk makes F = φ there, conformal near 0. Then F(tz)/t, 0 < t ≤ 1, is an
isotopy to z ↦ φ'(0)z. Also needed for `I01.ExactMarksOrientation` (P517). -/
def Gap6 : Prop :=
  ∀ F : ST1.Sphere ≃ₜ ST1.Sphere,
    S16.PositiveOrientation F ∨ S16.PositiveOrientation (F.trans conjSphere)

/-- Complex conjugation of the sphere is not homotopic to the identity. Idea without homology: let p: S³ → S² be the Hopf
map (z,w) ↦ z/w. A homotopy H from the identity to the conjugation lifts, along S³ × [0,1], to maps from S³ to S³ which
begin with the identity (local triviality over w ≠ 0 and z ≠ 0, or `Mathlib.Topology.Homotopy.Lifting` in the fibres).
On one fibre circle the lift turns once around the fibre over H_t for all t. At t = 1 the lift is
λ(z,w)·(z̄,w̄) with λ: S³ → S¹ continuous, and λ has a logarithm since S³ is simply connected, so it turns -1 times.
Contradiction. Also needed for `I01.ExactMarksOrientation` (P517). -/
def Gap7 : Prop :=
  ¬ ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere) ⟨conjSphere, conjSphere.continuous⟩

/-! The assembly is `P703.P8_5_surface_plan` in `P703Near.lean`. -/

end CriticalFK.P703
