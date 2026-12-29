import CriticalFK.P546Chart
import CriticalFK.P52Weyl
import CriticalFK.P701Zoom

/-! P569: the height of an ordinary sample is read from the critical area of its field, so a bounded change
of the field in a small ball changes it only a little. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

/-- The critical area of a field in the plane without the two finite marks. -/
def areaOf (h : PlaneField) : Measure ℂ := S01.criticalChaos (restrictField prototypeChart.1 h)

/-- What is used of the area of one sample. -/
structure AreaRead (h : PlaneField) (height : ℝ) : Prop where
  mass : areaOf h univ = ENNReal.ofReal (Real.exp (2 * height))
  no_atoms : ∀ z, areaOf h {z} = 0

theorem area_read (h9 : S01.P2_9) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) : ∀ᵐ ω ∂x.law, AreaRead (x.field ω) (x.height ω) := by
  obtain ⟨-, hA, -, -, hchart, -⟩ := h9
  have h : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      areaOf (ST2.localField 2 s.1) univ = 1 ∧ ∀ z, areaOf (ST2.localField 2 s.1) {z} = 0 := by
    filter_upwards [hchart, hA.no_atoms, hA.mass_one] with s h1 h2 h3
    have hpt : Measurable (pt : ℂ → ST2.Sphere) := OnePoint.continuous_coe.measurable
    have hinj : Function.Injective (pt : ℂ → ST2.Sphere) := OnePoint.coe_injective
    have h1' : (areaOf (ST2.localField 2 s.1)).map pt = (ST2.criticalArea s.1).restrict ST2.punctured := h1
    constructor
    · have h4 := congrArg (fun m : Measure ST2.Sphere => m univ) h1'
      simp only [Measure.map_apply hpt MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter] at h4
      rw [h4, ← h3]
      have h5 : ST2.criticalArea s.1 ST2.marks = 0 := by
        have hf : ST2.marks.Countable := by
          unfold ST2.marks
          exact (Set.toFinite _).countable
        rw [← biUnion_of_singleton ST2.marks]
        exact (measure_biUnion_null_iff hf).2 fun x _ => h2 x
      exact measure_congr (by
        rw [ae_eq_univ, ST2.punctured, compl_compl]; exact h5)
    · intro z
      have h4 := congrArg (fun m : Measure ST2.Sphere => m {pt z}) h1'
      simp only [Measure.map_apply hpt (measurableSet_singleton _),
        Measure.restrict_apply (measurableSet_singleton _)] at h4
      have h5 : pt ⁻¹' {pt z} = ({z} : Set ℂ) := by
        ext w; simp only [mem_preimage, mem_singleton_iff]; exact hinj.eq_iff
      rw [h5] at h4
      rw [h4]
      exact measure_mono_null inter_subset_left (h2 _)
  filter_upwards [P546.state_ae hx h] with ω ⟨h1, h2⟩
  have he : areaOf (x.field ω) = ENNReal.ofReal (Real.exp (2 * x.height ω)) •
      areaOf (ST2.localField 2 (x.state ω).1) := by
    unfold areaOf
    rw [OrdinaryData.field, P02.restrictField_shift_general le_top, P52.criticalChaos_shift]
  constructor
  · rw [he, Measure.smul_apply, h1, smul_eq_mul, mul_one]
  · intro z; rw [he, Measure.smul_apply, h2, smul_zero]

theorem restrict_add {U : Window} {f : ℂ → ℝ} (hf : Continuous f) (h : PlaneField) :
    restrictField U (h + regular ⊤ f) = restrictField U h + regular U f := by
  ext φ
  rw [P701.restrict_apply]
  change h _ + regular ⊤ f _ = restrictField U h φ + regular U f φ
  rw [P701.restrict_apply, Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _),
    Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _),
    InteractingSLE.GFF.coe_testIncl le_top]

theorem area_weyl {f : ℂ → ℝ} (hf : Continuous f) (h : PlaneField) :
    areaOf (h + regular ⊤ f) = (areaOf h).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * f z))) := by
  unfold areaOf
  rw [restrict_add hf, P52.criticalChaos_weyl _ hf.measurable hf.continuousOn]

/-- The total area changes by at most a multiple of the old area of the ball. -/
theorem area_change {f : ℂ → ℝ} (hf : Continuous f) (h : PlaneField) {c : ℂ} {R M : ℝ}
    (hM : ∀ z, f z ≤ M) (hM0 : 0 ≤ M) (hsupp : ∀ z ∉ Metric.closedBall c R, f z = 0) :
    areaOf (h + regular ⊤ f) univ ≤ areaOf h univ +
      ENNReal.ofReal (Real.exp (2 * M)) * areaOf h (Metric.closedBall c R) ∧
    areaOf h univ ≤ areaOf (h + regular ⊤ f) univ +
      ENNReal.ofReal (Real.exp (2 * M)) * areaOf h (Metric.closedBall c R) := by
  set B := Metric.closedBall c R
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hout : ∫⁻ z in Bᶜ, ENNReal.ofReal (Real.exp (2 * f z)) ∂areaOf h = areaOf h Bᶜ := by
    rw [setLIntegral_congr_fun hB.compl (g := fun _ => 1) fun z hz => by simp [hsupp z hz]]
    simp
  have hin : ∫⁻ z in B, ENNReal.ofReal (Real.exp (2 * f z)) ∂areaOf h ≤
      ENNReal.ofReal (Real.exp (2 * M)) * areaOf h B := by
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (2 * M))) fun z =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hM z]))).trans ?_
    simp
  have htot : areaOf (h + regular ⊤ f) univ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (2 * f z)) ∂areaOf h +
      areaOf h Bᶜ := by
    rw [area_weyl hf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_add_compl _ hB, hout]
  have hu : areaOf h univ = areaOf h B + areaOf h Bᶜ := (measure_add_measure_compl hB).symm
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * M)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  constructor
  · rw [htot, add_comm (areaOf h univ)]
    exact add_le_add hin (measure_mono (subset_univ _))
  · rw [htot, hu, add_comm (areaOf h B)]
    exact add_le_add le_add_self (le_mul_of_one_le_left' h1)

/-- From the area to the height. -/
theorem height_change {a b k δ : ℝ} (hk : 0 ≤ k) (ha : |a| ≤ k) (hδ : 0 ≤ δ)
    (hsmall : δ * Real.exp (2 * k) ≤ 1 / 2) (h1 : Real.exp (2 * b) ≤ Real.exp (2 * a) + δ)
    (h2 : Real.exp (2 * a) ≤ Real.exp (2 * b) + δ) : |b| ≤ k + δ * Real.exp (2 * k) := by
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  set u := δ * Real.exp (2 * k)
  have hu : 0 ≤ u := by positivity
  have hE : 1 ≤ Real.exp (2 * k) := Real.one_le_exp (by linarith)
  have hδu : δ ≤ u := le_mul_of_one_le_right hδ hE
  refine abs_le.2 ⟨?_, ?_⟩
  · have h3 : Real.exp (-(2 * k)) * (1 - u) ≤ Real.exp (2 * b) := by
      have : Real.exp (-(2 * k)) * u = δ := by
        simp only [u]; rw [mul_left_comm, ← Real.exp_add]; simp
      have h4 : Real.exp (-(2 * k)) ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    have h5 : Real.exp (-(2 * u)) ≤ 1 - u := by
      have h6 := Real.add_one_le_exp (2 * u)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ h6
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have h7 : Real.exp (-(2 * k) + -(2 * u)) ≤ Real.exp (2 * b) := by
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans h3
    linarith [Real.exp_le_exp.1 h7]
  · have h3 : Real.exp (2 * b) ≤ Real.exp (2 * k + u) := by
      have h4 : Real.exp (2 * a) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp u]
    linarith [Real.exp_le_exp.1 h3]

/-- Small balls around a compact set have small mass, uniformly. -/
theorem small_balls {μ : Measure ℂ} [IsFiniteMeasure μ] (h0 : ∀ z, μ {z} = 0) {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, μ (Metric.closedBall z ρ) ≤ ε := by
  refine hK.induction_on (p := fun S => ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ S, μ (Metric.closedBall z ρ) ≤ ε)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨ρ, h, h'⟩
    exact ⟨ρ, h, fun y hy => h' y (hST hy)⟩
  · rintro S T ⟨ρ, h, h'⟩ ⟨σ, k, k'⟩
    refine ⟨min ρ σ, lt_min h k, ?_⟩
    rintro y (hy | hy)
    · exact (measure_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans (h' y hy)
    · exact (measure_mono (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans (k' y hy)
  · intro z _
    have h1 : Tendsto (fun r : ℝ => μ (Metric.closedBall z r)) (𝓝[>] 0) (𝓝 (μ (⋂ r > (0:ℝ), Metric.closedBall z r))) :=
      tendsto_measure_biInter_gt (fun _ _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
        (fun _ _ _ hij => Metric.closedBall_subset_closedBall hij) ⟨1, one_pos, measure_ne_top _ _⟩
    have h2 : ⋂ r > (0:ℝ), Metric.closedBall z r = {z} := by
      ext w
      simp only [gt_iff_lt, mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
      exact ⟨fun h => dist_le_zero.1 (le_of_forall_gt_imp_ge_of_dense h), fun h r hr => by simp [h, hr.le]⟩
    rw [h2, h0] at h1
    obtain ⟨r, hr, hr0⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    have hr0' : (0:ℝ) < r := hr0
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (half_pos hr0')), r / 2, half_pos hr0', ?_⟩
    intro w hw
    refine (measure_mono (Metric.closedBall_subset_closedBall' ?_)).trans hr.le
    have : dist w z < r / 2 := hw
    linarith

#print axioms area_read
#print axioms area_change
#print axioms small_balls
end CriticalFK.P569
