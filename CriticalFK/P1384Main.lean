import CriticalFK.P1384Budget
import CriticalFK.P1384Stages
import CriticalFK.P1384Pass
import CriticalFK.P542Restrict
import CriticalFK.P513Action
import CriticalFK.P589Profiles
import CriticalFK.I01StatementsSpatial
import CriticalFK.K15Companion

/-! P1384: density budgets of the maps with exactly n edges, from the convergence of the coordinates of the exact maps
(P8.5), carried by the companion and by L7.26 to every surface with exactly n edges whose readings converge. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1384
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Length profiles in the ball of radius R which violate the bound given by the rings. -/
def Short (R : ℝ) : Set LocalProfiles :=
  {φ | ∃ q k, testSupport q ⊆ Metric.closedBall 0 R ∧ (φ q).2.1 < low base q k}

theorem measurableSet_short (R : ℝ) : MeasurableSet (Short R) := by
  have : Short R = ⋃ (q : ℕ) (k : ℕ) (_ : testSupport q ⊆ Metric.closedBall 0 R),
      {φ : LocalProfiles | (φ q).2.1 < low base q k} := by ext φ; simp [Short]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_pi_apply q).snd.fst measurable_const

theorem restrict_short (R : ℝ) (v : SurfaceProfiles) :
    restrictProfiles (Metric.closedBall 0 R) v 0 ∈ Short R ↔ v 0 ∈ Short R := by
  have h : ∀ q, testSupport q ⊆ Metric.closedBall 0 R → restrictProfiles (Metric.closedBall 0 R) v 0 q = v 0 q :=
    fun q hq => by rw [restrictProfiles, supportCoordinate_exact _ _ hq]
  constructor
  · rintro ⟨q, k, hq, h1⟩; exact ⟨q, k, hq, by rwa [h q hq] at h1⟩
  · rintro ⟨q, k, hq, h1⟩; exact ⟨q, k, hq, by rwa [h q hq]⟩

/-- The chart with the three marks at 0, 1, ∞. -/
def gauged (s : S09.SphereSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) : ST1.Sphere ≃ₜ ST1.Sphere :=
  (S16.prescribedNormalization s.2).symm.trans f

theorem stageMap_marks (s : S09.SphereSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) (z : ST1.Sphere) :
    stageMap .marks s f z = (gauged s f).symm z := by simp [stageMap, gaugeMap, gauged]

theorem surface_marks (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) (q : ℕ) :
    (surfaceProfiles .marks x T ω 0 q).2.1 =
      lower (fun j => gauged (x.sphere ω).1 (primaryCoordinate x.primary ω j)) q :=
  iSup_congr fun k => congrArg (fun v : ℕ → ℝ≥0∞ => liminf v atTop) (funext fun j =>
    placedLength_value _ (fun j => gauged (x.sphere ω).1 (primaryCoordinate x.primary ω j))
      (fun j z => stageMap_marks _ _ z) _ hT j q k)

theorem spatial_marks (x : SpatialData Ω) (T : ℕ → ℝ) (ω : Ω) (q : ℕ) :
    (spatialProfiles .marks x T ω 0 q).2.1 = lower (fun j => gauged (x.limit ω) (x.coordinate ω j)) q :=
  iSup_congr fun k => congrArg (fun v : ℕ → ℝ≥0∞ => liminf v atTop) (funext fun j =>
    placedLength_value _ (fun j => gauged (x.limit ω) (x.coordinate ω j))
      (fun j z => stageMap_marks _ _ z) _ (fun _ => rfl) j q k)

/-- The exact maps: their coordinates converge, so no test is short. -/
theorem spatial_good {x : SpatialData Ω} (h : x.CoordinateLimit) (T : ℕ → ℝ) (R : ℝ) :
    ∀ᵐ ω ∂x.law, spatialProfiles .marks x T ω 0 ∉ Short R := by
  change ∀ᵐ ω ∂x.law, _ at h
  filter_upwards [h] with ω hω
  rintro ⟨q, k, -, hlt⟩
  have hM := P513.prescribed_mobius (x.marks ω)
  have h1 : Rings base fun j => gauged (x.limit ω) (x.coordinate ω j) :=
    (rings_of_tendsto hM hω.1).comp (P48.isMobius_symm _ hM)
  rw [spatial_marks] at hlt
  exact absurd hlt (not_lt.2 ((h1.liminf q k).trans (le_iSup (fun k => liminf (fun j => extremalLength roundArea
    (testFam (gauged (x.limit ω) (x.coordinate ω j)) q k)) atTop) k)))

/-- The companion with a central loop. -/
theorem companion_good (hP : I01.SpatialProfilesMeasurable) {x : SpatialData Ω} {T : ℕ → ℝ}
    (hx : IsEarlySpatialExtraction x T) (h : x.CoordinateLimit) {y : RawSurfaceData Ω'}
    (hy : IsUnitChartExtraction x.index y) (hl : HasSurfaceLimits y (sizeUnits T x.index))
    (hlaw : y.primary.law.map (P534.companionRecord y (sizeUnits T x.index)) ≪ x.law.map (P534.sphereRecord x T)) (R : ℝ) :
    ∀ᵐ ω ∂y.primary.law, surfaceProfiles .marks y (sizeUnits T x.index) ω 0 ∉ Short R := by
  obtain ⟨-, hxl, hxp⟩ := hP Ω x T hx
  let S : Set (S09.SphereSample × (ReadChart → SurfaceProfiles)) := {v | v.2 .marks 0 ∈ Short R}
  have hS : MeasurableSet S :=
    ((measurable_pi_apply 0).comp ((measurable_pi_apply ReadChart.marks).comp measurable_snd)) (measurableSet_short R)
  have hym : Measurable (P534.companionRecord y (sizeUnits T x.index)) :=
    hy.2.2.1.fst.prodMk (Measurable.of_eval fun g => (hl g).2.1)
  have h1 : (x.law.map (P534.sphereRecord x T)) S = 0 := by
    rw [Measure.map_apply (f := P534.sphereRecord x T) (hxl.prodMk hxp) hS]
    exact measure_eq_zero_iff_ae_notMem.2 (spatial_good h T R)
  have h2 := hlaw h1
  rw [Measure.map_apply hym hS] at h2
  exact measure_eq_zero_iff_ae_notMem.1 h2

/-- No short test in the chart of the marks: the rings of the comparison charts are bounded below. -/
theorem rings_of_good {y : RawSurfaceData Ω} {T : CostUnits} (hT : ∀ j, T.length 0 j = 1) {ω : Ω}
    (h : ∀ R : ℕ, surfaceProfiles .marks y T ω 0 ∉ Short R) : Rings (half base) (primaryCoordinate y.primary ω) := by
  have h1 : Rings (half base) fun j => gauged (y.sphere ω).1 (primaryCoordinate y.primary ω j) := by
    refine rings_of_lower base_pos fun q k ⟨R, hR⟩ => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge R
    rw [← surface_marks y T hT]
    exact not_lt.1 fun hlt => h n ⟨q, k, hR.trans (Metric.closedBall_subset_closedBall hn), hlt⟩
  have h2 := h1.comp (P513.prescribed_mobius (y.sphere ω).1.2)
  have e : (fun j => (S16.prescribedNormalization (y.sphere ω).1.2).trans
      (gauged (y.sphere ω).1 (primaryCoordinate y.primary ω j))) = primaryCoordinate y.primary ω := by
    funext j; ext z; simp [gauged]
  rwa [e] at h2

/-- **The budgets of a surface with exactly n edges**, from a recoupling along which all readings converge and which
stays an extraction along subsequences. -/
theorem budgets (hE : CommonExtractionExists) (h85 : P8_5) (hP : I01.SpatialProfilesMeasurable)
    (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hBC : P705.BothColours) (h26 : L7_26_actual) {n : ℕ → ℕ} {x : RawSurfaceData Ω}
    (hx : IsUnitChartExtraction n x) (hl : HasRawELLimits x (fun _ => 1)) {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hr : StrictMono r) (hy : IsUnitChartExtraction (n ∘ r) y) (hset : Settled y.primary) (hxy : SameCharts x y r)
    (hyl : HasSurfaceLimits y (sizeUnits b (n ∘ r))) :
    ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω) := by
  obtain ⟨Ω₀, m₀, z, s, hs, hidx, hz⟩ := hE b b_pos (n ∘ r) hy.1.1
  have hearly := commonExtraction_early hz
  have hPz := hP Ω₀ z b hearly
  obtain ⟨Ω₁, m₁, y₀, h0, h0l, hlaw, -⟩ := P534.repaired_null (hPz.2.1.prodMk hPz.2.2) hearly.2.2.2.1.2
  have g0 := companion_good hP hearly (h85.1 Ω₀ z hz) h0 h0l hlaw
  rw [hidx] at h0 h0l g0
  have hy1 : IsSurface (.unit ((n ∘ r) ∘ s)) (y.restrict s) := surface_restrict (κ := .unit (n ∘ r)) hy hset hs
  have hl1 : HasSurfaceLimits (y.restrict s) (sizeUnits b ((n ∘ r) ∘ s)) := surfaceLimits_restrict hyl hs
  have hpos : ∀ j, 0 < y₀.primary.scale j := fun j => by rw [h0.1.2.1]; exact unitScale_pos _
  have g1 : ∀ᵐ ω ∂(y.restrict s).primary.law, ∀ R : ℕ,
      surfaceProfiles .marks (y.restrict s) (sizeUnits b ((n ∘ r) ∘ s)) ω 0 ∉ Short R := by
    refine ae_all_iff.2 fun R => ?_
    have := pass hS hU hBC h26 (y := y₀) h0 (y' := y.restrict s) hy1 (T := sizeUnits b ((n ∘ r) ∘ s))
      (fun _ j => ⟨b_pos _, one_pos⟩) h0l hl1 (hy1.1.2.1.trans h0.1.2.1.symm) hpos
      (isCompact_closedBall (0 : ℂ) R) (measurableSet_short R)
      ((g0 R).mono fun ω h h' => h ((restrict_short R _).1 h'))
    exact this.mono fun ω h h' => h ((restrict_short R _).2 h')
  have g2 : ∀ᵐ ω ∂(y.restrict s).primary.law, Rings (half base) (primaryCoordinate (y.restrict s).primary ω) :=
    g1.mono fun ω h => rings_of_good (fun _ => rfl) h
  have hstage : SameCharts x (y.restrict s) (r ∘ s) := fun j => hxy (s j)
  have p1 : IsProbabilityMeasure x.primary.law := (P589.surface_core (.unit n) x hx).1
  have p2 : IsProbabilityMeasure (y.restrict s).primary.law := (P589.surface_core (.unit (n ∘ r)) y hy).1
  have g3 : ∀ᵐ ω ∂x.primary.law, ∀ q k, low (half base) q k ≤ liminf (fun j => extremalLength roundArea
      (testFam (primaryCoordinate x.primary ω j) q k)) atTop :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun k =>
      long_back (hr.comp hs) hstage hl q k _ (g2.mono fun ω h => h.liminf q k)
  filter_upwards [g3] with ω hω
  have hb := half_pos' base_pos
  exact budgets_of_rings (half_pos' hb) (rings_of_lower hb fun q k _ =>
    (hω q k).trans (le_iSup (fun k => liminf (fun j => extremalLength roundArea
      (testFam (primaryCoordinate x.primary ω j) q k)) atTop) k))

end CriticalFK.P1384
