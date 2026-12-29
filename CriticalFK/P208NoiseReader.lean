import CriticalFK.P208GaussianNoise
import QuantumZipper.Proofs.GFF.LateralGerm

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm LQGMetric.MarkovGauss InteractingSLE.GFF
namespace CriticalFK.P208
open Lib.N22_1 Lib.N30_2ZeroBoundaryIso Lib.N30_2EnergyDistribution

/-- A deterministic fast energy approximation, chosen before any field
law or ambient killed domain. -/
def energyApprox (B : Window) (v : gradClosure B (zeroSpace B)) (n : ℕ) : zsSub B :=
  Classical.choose ((denseRange_gradLin B).exists_dist_lt v
    (show 0 < (1 / 2 : ℝ) ^ n by positivity))

theorem energyApprox_dist (B : Window) (v : gradClosure B (zeroSpace B)) (n : ℕ) :
    ‖gradLin B (energyApprox B v n) - v‖ < (1 / 2 : ℝ) ^ n := by
  rw [← dist_eq_norm, dist_comm]
  exact Classical.choose_spec ((denseRange_gradLin B).exists_dist_lt v
    (show 0 < (1 / 2 : ℝ) ^ n by positivity))

/-- The same Borel reader is used under every Gaussian law containing B.
Its value on a divergent sequence is the ordinary `limUnder` fallback. -/
def energyReader {U : Window} (B : Window) (v : gradClosure B (zeroSpace B))
    (T : Fld U) : ℝ :=
  limUnder atTop fun n => T (testIncl B U (cmTestOn (energyApprox B v n)))

theorem measurable_energyReader {U : Window} (B : Window)
    (v : gradClosure B (zeroSpace B)) : Measurable (energyReader (U := U) B v) :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_distOn_apply (testIncl B U (cmTestOn (energyApprox B v n)))).stronglyMeasurable).measurable

/-- The noise reader is intrinsic to its test domain, including its
fallback on exceptional fields: restriction does not change its input
sequence. -/
theorem energyReader_restrict {U V B : Window} (hVU : V ≤ U) (hBV : B ≤ V)
    (v : gradClosure B (zeroSpace B)) (T : Fld U) :
    energyReader B v (restrictField V T) = energyReader B v T := by
  unfold energyReader
  congr 1
  funext n
  rw [Lib.N25_2.restrictField_eq hVU, restrictDist_apply]
  congr 1
  ext z
  rw [coe_testIncl hVU, coe_testIncl hBV, coe_testIncl (hBV.trans hVU)]

/-- Extending a test to a larger ambient window leaves its intrinsic
energy vector unchanged. -/
theorem ambientVector_testIncl {U V : Window} (hVU : V ≤ U)
    (B : Window) (φ : Test V) :
    ambientVector B (testIncl V U φ) = ambientVector B φ := by
  apply Subtype.ext
  change Lib.N30_2AmbientCov.ambientRiesz B (testIncl V U φ) =
    Lib.N30_2AmbientCov.ambientRiesz B φ
  simp only [Lib.N30_2AmbientCov.ambientRiesz, coe_testIncl hVU]

theorem energyReader_testIncl_restrict {U V B : Window}
    (hVU : V ≤ U) (hBV : B ≤ V) (φ : Test V) (T : Fld U) :
    energyReader B (ambientVector B (testIncl V U φ)) T =
      energyReader B (ambientVector B φ) (restrictField V T) := by
  rw [ambientVector_testIncl hVU, energyReader_restrict hVU hBV]

/-- The summable approximation rate works simultaneously as a theorem
for every ambient killed law. No law-dependent subsequence is selected. -/
theorem energyReader_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W B : Window}
    (hW : ZBAdmissible W) (hWU : W ≤ U) (hBW : B ≤ W)
    {h : Ω → Fld U} (hh : IsZBGFFExtOn W U h P)
    (M : Fld U) (hM : ∀ f : zsSub B, M (testIncl B U (cmTestOn f)) = 0)
    (v : gradClosure B (zeroSpace B)) :
    (fun ω => energyReader B v (h ω + M)) =ᵐ[P]
      fun ω => zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) hW
        (inclEnergy hBW v) ω := by
  let I := zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) hW
  let u := I (inclEnergy hBW v)
  let a (n : ℕ) := I (inclEnergy hBW (gradLin B (energyApprox B v n)))
  have ha (n : ℕ) : (fun ω => a n ω) =ᵐ[P]
      fun ω => (h ω + M) (testIncl B U (cmTestOn (energyApprox B v n))) := by
    have he : testIncl W U (cmTestOn (inclEnergyTest hBW (energyApprox B v n))) =
        testIncl B U (cmTestOn (energyApprox B v n)) := by
      ext z
      rw [coe_testIncl hWU, coe_testIncl (hBW.trans hWU)]
      rfl
    dsimp only [a]
    rw [inclEnergy_gradLin, zbIso_gradLin]
    filter_upwards [(memLp_eval (hh.isZeroBoundaryGFF_restrictDist hWU)
      (cmTestOn (inclEnergyTest hBW (energyApprox B v n)))).coeFn_toLp] with ω hω
    change _ = h ω _ + M _
    rw [hM, add_zero]
    exact hω.trans ((restrictDist_apply W (h ω) _).trans (congrArg (h ω) he))
  have hn (n : ℕ) : ‖a n - u‖ < (1 / 2 : ℝ) ^ n := by
    dsimp only [a, u]
    rw [← map_sub, I.norm_map, ← map_sub, (inclEnergy hBW).norm_map]
    exact energyApprox_dist B v n
  have hs : Summable fun n => ∫ ω, ((a n - u) ω) ^ 2 ∂P := by
    have hi (n : ℕ) : (∫ ω, ((a n - u) ω) ^ 2 ∂P) = ‖a n - u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      funext ω
      simp [pow_two]
    simp_rw [hi]
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    have hnp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hn n).le |>.trans
      (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
  have ht := LateralGerm.ae_tendsto_zero_of_summable_sq
    (fun n => (Lp.aestronglyMeasurable (a n - u)).aemeasurable)
    (fun n => (Lp.memLp (a n - u)).integrable_sq) hs
  filter_upwards [ht, ae_all_iff.2 ha,
    ae_all_iff.2 (fun n => Lp.coeFn_sub (a n) u)] with ω ht ha he
  have ht' : Tendsto (fun n => (h ω + M)
      (testIncl B U (cmTestOn (energyApprox B v n)))) atTop (𝓝 (u ω)) := by
    have := ht.add_const (u ω)
    rw [zero_add] at this
    exact this.congr fun n => by rw [he, Pi.sub_apply, sub_add_cancel, ha]
  exact ht'.limUnder_eq

/-- An intrinsic Borel interior-noise reader has the same Gaussian law
and joint independence in every surrounding killed domain. The deterministic
mean only has to annihilate Laplacians supported in the interior. -/
theorem energyReader_collar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {h : Ω → Fld U} (hh : IsZBGFFExtOn W U h P)
    (M : Fld U) (hM : ∀ f : zsSub B, M (testIncl B U (cmTestOn f)) = 0)
    (φ : Test U) :
    let E := fun ω => energyReader B (ambientVector B φ) (h ω + M)
    P.map E = gaussianReal 0 (greenCov (points B) φ φ).toNNReal ∧
      IndepFun E (fun ω => ((h ω + M) φ - E ω,
        restrictField C (h ω + M))) P := by
  let I := zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) (zbAdmissible_mono hWU hU)
  let E₀ : Ω → ℝ := fun ω => I (inclEnergy hBW (ambientVector B φ)) ω
  have he := energyReader_ae (zbAdmissible_mono hWU hU) hWU hBW hh M hM
    (ambientVector B φ)
  obtain ⟨-, hL, hI⟩ := ambient_collar_energy_noise hU hWU hBW hBne hCU hBC hh M φ
  refine ⟨(Measure.map_congr he).trans hL, ?_⟩
  have hi := hI.comp measurable_id
    ((measurable_fst.add_const (M φ)).prodMk measurable_snd)
  apply hi.congr he.symm
  filter_upwards [he] with ω hω
  change (h ω φ - E₀ ω + M φ, _) = ((h ω + M) φ - _, _)
  rw [hω]
  congr 1
  change h ω φ - E₀ ω + M φ = h ω φ + M φ - E₀ ω
  ring

end CriticalFK.P208
