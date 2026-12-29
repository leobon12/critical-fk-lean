import CriticalFK.P1092Plan
import IGBlueprint.Lib.N22_1AmbientIso
import IGBlueprint.Lib.N30_2AmbientMean

/-! Interior projections of two fields which agree up to a constant on the
interior window. No collar is needed: the pairings with `-Δf/2π`, `f` a test
in the window, are read from the field itself, and they are dense. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1221
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
  QuantumZipper QuantumZipper.K3
open Lib.N30_2ZeroBoundaryIso

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U D E : Window}

/-- A harmonic density does not see the Laplacian of a compact test. -/
theorem integral_harmonic_cmTestOn {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (U : Set ℂ)) (f : zsSub (U : Set ℂ)) :
    ∫ z, g z * cmTestOn f z = 0 := by
  have hcm : (cmTestOn f : ℂ → ℝ) =
      fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z :=
    funext fun z => by rw [cmTestOn_apply, cmTest_apply]; rfl
  rw [hcm]
  have hpull : (fun z => g z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z)) =
      fun z => -(2 * Real.pi)⁻¹ * (g z * Laplacian.laplacian f.1 z) := by
    funext z; ring
  rw [hpull, integral_const_mul,
    LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic U.isOpen hg
      (f.2.1.of_le (by norm_num)) f.2.2.1 f.2.2.2, mul_zero]

theorem regular_const_cmTestOn (c : ℝ) (f : zsSub (U : Set ℂ)) :
    regular U (fun _ => c) (cmTestOn f) = 0 := by
  rw [Lib.N25_2.regular_apply ((continuous_const.locallyIntegrable).locallyIntegrableOn _)]
  exact integral_harmonic_cmTestOn (fun z _ => InnerProductSpace.harmonicAt_const c) f

theorem restrictDist_regular_const (hUD : U ≤ D) (c : ℝ) :
    restrictDist U (regular D (fun _ => c)) = regular U (fun _ => c) := by
  ext φ
  rw [restrictDist_apply,
    Lib.N25_2.regular_apply ((continuous_const.locallyIntegrable).locallyIntegrableOn _),
    Lib.N25_2.regular_apply ((continuous_const.locallyIntegrable).locallyIntegrableOn _),
    coe_testIncl hUD]

omit [IsProbabilityMeasure P] in
/-- The Dirichlet pairings of the interior part are those of the field,
whatever constant has been subtracted. -/
theorem ae_projection_cmTestOn (hUD : U ≤ D) {h Z : Ω → Fld D} (c : ℝ)
    (hd : IsMarkovDecomposition U D (fun ω => h ω - regular D (fun _ => c)) Z P)
    (f : zsSub (U : Set ℂ)) :
    ∀ᵐ ω ∂P, restrictDist U (Z ω) (cmTestOn f) = restrictDist U (h ω) (cmTestOn f) := by
  filter_upwards [hd.ae_harmonic] with ω ⟨g, hg, hrep⟩
  have h1 := hrep (cmTestOn f)
  rw [integral_harmonic_cmTestOn hg] at h1
  have h2 : restrictDist U (h ω - regular D (fun _ => c) - Z ω) (cmTestOn f) =
      restrictDist U (h ω) (cmTestOn f) -
        restrictDist U (regular D (fun _ => c)) (cmTestOn f) -
        restrictDist U (Z ω) (cmTestOn f) := rfl
  rw [h2, restrictDist_regular_const hUD, regular_const_cmTestOn] at h1
  linarith

/-- Two zero-boundary fields whose Dirichlet pairings agree on an event
agree on that event. -/
theorem ae_eq_of_cmTestOn (hU : ZBAdmissible U) {X Y : Ω → Fld U}
    (hX : IsZeroBoundaryGFF U X P) (hY : IsZeroBoundaryGFF U Y P)
    {A : Set Ω} (hA : MeasurableSet A)
    (hXY : ∀ f : zsSub (U : Set ℂ), ∀ᵐ ω ∂P, ω ∈ A →
      X ω (cmTestOn f) = Y ω (cmTestOn f)) :
    ∀ᵐ ω ∂P, ω ∈ A → X ω = Y ω := by
  let R : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (P.restrict A) := LpToLpRestrictCLM Ω ℝ ℝ P 2 A
  have hR (F : Lp ℝ 2 P) : R F =ᵐ[P.restrict A] F := LpToLpRestrictCLM_coeFn ℝ A F
  have hv (v : gradClosure U (zeroSpace U)) :
      R (zbIso hX hU v) = R (zbIso hY hU v) := by
    refine (denseRange_gradLin U).induction_on v
      (isClosed_eq (R.continuous.comp (zbIso hX hU).continuous)
        (R.continuous.comp (zbIso hY hU).continuous)) fun f => ?_
    rw [zbIso_gradLin, zbIso_gradLin]
    apply Lp.ext
    filter_upwards [hR (zbLin hX f), hR (zbLin hY f),
      ae_restrict_of_ae (memLp_eval hX (cmTestOn f)).coeFn_toLp,
      ae_restrict_of_ae (memLp_eval hY (cmTestOn f)).coeFn_toLp,
      (ae_restrict_iff' hA).2 (hXY f)] with ω h1 h2 h3 h4 h5
    exact h1.trans (h3.trans (h5.trans (h4.symm.trans h2.symm)))
  apply (ae_restrict_iff' hA).1
  apply Lib.N30_2AmbientMean.ae_eq_of_tests
  intro φ
  have h := hv ⟨zbRiesz U φ, zbRiesz_mem φ⟩
  rw [zbIso_riesz, zbIso_riesz] at h
  filter_upwards [hR ((memLp_eval hX φ).toLp _), hR ((memLp_eval hY φ).toLp _),
    ae_restrict_of_ae (memLp_eval hX φ).coeFn_toLp,
    ae_restrict_of_ae (memLp_eval hY φ).coeFn_toLp] with ω h1 h2 h3 h4
  rw [h] at h1
  exact h3.symm.trans (h1.symm.trans (h2.trans h4))

/-- Interior projections of two fields in different ambient windows coincide
on every event on which the fields agree up to a (random) constant. -/
theorem ae_projection_eq (hU : ZBAdmissible U) (hUD : U ≤ D) (hUE : U ≤ E)
    {h Z : Ω → Fld D} {k W : Ω → Fld E} (c d : ℝ)
    (hh : IsMarkovDecomposition U D (fun ω => h ω - regular D (fun _ => c)) Z P)
    (hk : IsMarkovDecomposition U E (fun ω => k ω - regular E (fun _ => d)) W P)
    {A : Set Ω} (hA : MeasurableSet A)
    (hag : ∀ ω ∈ A, ∃ s : ℝ, restrictDist U (k ω) = shift (restrictDist U (h ω)) s) :
    ∀ᵐ ω ∂P, ω ∈ A → restrictDist U (Z ω) = restrictDist U (W ω) := by
  refine ae_eq_of_cmTestOn hU hh.isZeroBoundaryGFF hk.isZeroBoundaryGFF hA fun f => ?_
  filter_upwards [ae_projection_cmTestOn hUD c hh f,
    ae_projection_cmTestOn hUE d hk f] with ω h1 h2 hω
  obtain ⟨s, hs⟩ := hag ω hω
  have h3 : shift (restrictDist U (h ω)) s (cmTestOn f) =
      restrictDist U (h ω) (cmTestOn f) + regular U (fun _ => s) (cmTestOn f) := rfl
  rw [h1, h2, hs, h3, regular_const_cmTestOn, add_zero]

end CriticalFK.P1221
