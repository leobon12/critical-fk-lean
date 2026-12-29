import CriticalFK.P30Conf
import CriticalFK.S15DefsBackground

/-! P30: the plane as a conformal chart of the round sphere; extremal lengths of families which stay
off the pole are those of the plane. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- The line element of the round sphere in the plane. -/
def rho (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)

theorem rho_pos (z : ℂ) : 0 < rho z := by unfold rho; positivity

theorem rho_cont : Continuous rho := by
  unfold rho
  exact continuous_const.div (by fun_prop) fun z => by positivity

theorem dist_pt (z w : ℂ) : dist (pt z : ST2.Sphere) (pt w) =
    Real.sqrt (rho z) * Real.sqrt (rho w) * dist z w := by
  have h := IGBlueprint.Lib.CurveBorel.sph_dist (pt z) (pt w)
  have e : IGBlueprint.Lib.CurveBorel.sarg (pt z) (pt w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  refine h.trans ?_
  rw [e, rho, rho, Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two, dist_eq_norm]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have a1 : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have a2 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp
  linear_combination -‖z - w‖ * h2

/-- The value of a point of the sphere in the plane; the pole goes to `0`. -/
def val (y : ST2.Sphere) : ℂ := y.elim 0 id

@[simp] theorem val_pt (z : ℂ) : val (pt z) = z := rfl

theorem pt_val {y : ST2.Sphere} (h : y ≠ pole) : pt (val y) = y := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

theorem range_pt : range (pt : ℂ → ST2.Sphere) = {pole}ᶜ := by
  ext y; constructor
  · rintro ⟨z, rfl⟩; exact OnePoint.coe_ne_infty z
  · intro h; exact ⟨val y, pt_val h⟩

theorem isOpenEmbedding_pt : IsOpenEmbedding (pt : ℂ → ST2.Sphere) := OnePoint.isOpenEmbedding_coe

theorem measurable_pt : Measurable (pt : ℂ → ST2.Sphere) := isOpenEmbedding_pt.continuous.measurable

theorem continuousAt_val {y : ST2.Sphere} (h : y ≠ pole) : ContinuousAt val y := by
  rw [← pt_val h]
  refine isOpenEmbedding_pt.continuousAt_iff.1 ?_
  exact continuousAt_id

theorem measurable_val : Measurable val := by
  have hp : MeasurableSet ({pole} : Set ST2.Sphere) := isClosed_singleton.measurableSet
  refine measurable_of_restrict_of_restrict_compl hp ?_ ?_
  · have : ({pole} : Set ST2.Sphere).domRestrict val = fun _ => 0 := by
      funext ⟨y, hy⟩; rw [mem_singleton_iff] at hy; subst hy; rfl
    rw [this]; exact measurable_const
  · refine Continuous.measurable ?_
    rw [← continuousOn_iff_continuous_restrict]
    exact fun y hy => (continuousAt_val hy).continuousWithinAt

theorem locSim_pt : LocSim (pt : ℂ → ST2.Sphere) univ (fun z => (rho z).toNNReal) := by
  intro z _
  refine ⟨Real.toNNReal_pos.2 (rho_pos z), fun K hK => ?_⟩
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have h0 := rho_pos z
  have h1 : ∀ᶠ w in 𝓝 z, rho w < K * rho z :=
    rho_cont.continuousAt.eventually_lt continuousAt_const (by nlinarith)
  have h2 : ∀ᶠ w in 𝓝 z, rho z < K * rho w :=
    continuousAt_const.eventually_lt (rho_cont.continuousAt.const_mul _) (by nlinarith)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have co : ∀ w, ((rho w).toNNReal : ℝ) = rho w := fun w => Real.coe_toNNReal _ (rho_pos w).le
  refine ⟨r, hr, fun a ha b hb => ?_, fun a ha => ?_⟩
  · have ha' := h a ha.1; have hb' := h b hb.1
    rw [dist_pt, co]
    have e : ∀ w, Real.sqrt (rho w) * Real.sqrt (rho w) = rho w := fun w =>
      Real.mul_self_sqrt (rho_pos w).le
    have pa := Real.sqrt_nonneg (rho a); have pb := Real.sqrt_nonneg (rho b)
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      have h3 : Real.sqrt (rho a) ≤ Real.sqrt (K * rho z) := Real.sqrt_le_sqrt ha'.1.le
      have h4 : Real.sqrt (rho b) ≤ Real.sqrt (K * rho z) := Real.sqrt_le_sqrt hb'.1.le
      calc _ ≤ Real.sqrt (K * rho z) * Real.sqrt (K * rho z) :=
            mul_le_mul h3 h4 pb (Real.sqrt_nonneg _)
        _ = K * rho z := Real.mul_self_sqrt (by positivity)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      have h3 : Real.sqrt (rho z) ≤ Real.sqrt (K * rho a) := Real.sqrt_le_sqrt ha'.2.le
      have h4 : Real.sqrt (rho z) ≤ Real.sqrt (K * rho b) := Real.sqrt_le_sqrt hb'.2.le
      have h5 := mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [e z, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h5
      have h6 : Real.sqrt (K : ℝ) * Real.sqrt K = K := Real.mul_self_sqrt (by positivity)
      calc rho z ≤ _ := h5
        _ = K * (Real.sqrt (rho a) * Real.sqrt (rho b)) := by
          linear_combination (Real.sqrt (rho a) * Real.sqrt (rho b)) * h6
  · have ha' := h a ha.1
    constructor
    · rw [← NNReal.coe_le_coe, NNReal.coe_mul, co, co]; exact ha'.1.le
    · rw [← NNReal.coe_le_coe, NNReal.coe_mul, co, co]; exact ha'.2.le

/-- **The plane is a conformal chart of the round sphere.** -/
def sphChart : ConfChart (volume : Measure ℂ) roundArea univ ({pole}ᶜ : Set ST2.Sphere) where
  g := pt
  h := val
  lam := fun z => ((rho z).toNNReal : ℝ≥0∞)
  hg := measurable_pt
  hh := measurable_val
  hlam := (rho_cont.measurable.real_toNNReal).coe_nnreal_ennreal
  hS := MeasurableSet.univ
  hT := isClosed_singleton.measurableSet.compl
  gmem := fun z _ => OnePoint.coe_ne_infty z
  hmem := fun _ _ => mem_univ _
  hgx := fun _ _ => rfl
  ghy := fun _ hy => pt_val hy
  pos := fun z _ => by simpa using rho_pos z
  fin := fun _ _ => ENNReal.coe_ne_top
  len := fun F hF => by
    have := lintegral_hausdorff_image measurable_pt (rho_cont.measurable.real_toNNReal)
      MeasurableSet.univ (isOpenEmbedding_pt.injective.injOn)
      (fun E _ hE => isOpenEmbedding_pt.measurableEmbedding.measurableSet_image.2 hE) locSim_pt hF
    rwa [image_univ, range_pt] at this
  area := fun F hF => by
    have hgr : ∀ z, ST2.ground z = rho z ^ 2 := fun z => by
      rw [ST2.ground, rho, div_pow]; norm_num
    have hgm : Measurable fun z : ℂ => ENNReal.ofReal (ST2.ground z) := by
      simp only [hgr]; exact (rho_cont.pow 2).measurable.ennreal_ofReal
    rw [roundArea, Measure.restrict_map measurable_pt isClosed_singleton.measurableSet.compl,
      lintegral_map hF measurable_pt, ← range_pt, preimage_range, Measure.restrict_univ,
      Measure.restrict_univ]
    refine (lintegral_withDensity_eq_lintegral_mul _ hgm (hF.comp measurable_pt)).trans ?_
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, Function.comp]
    rw [mul_comm]; congr 1
    rw [hgr, ENNReal.ofReal_pow (rho_pos z).le]; rfl

theorem exists_density_round : ∃ ρ, AdmissibleDensity roundArea ρ := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_density_univ
  refine ⟨fun y => ({pole}ᶜ : Set ST2.Sphere).indicator (fun y => ρ (val y) *
    (sphChart.lam (val y))⁻¹) y, ?_⟩
  have hm : Measurable fun y => ({pole}ᶜ : Set ST2.Sphere).indicator (fun y => ρ (val y) *
      (sphChart.lam (val y))⁻¹) y :=
    ((h1.comp measurable_val).mul (sphChart.hlam.comp measurable_val).inv).indicator sphChart.hT
  have he : S15.energy roundArea (fun y => ({pole}ᶜ : Set ST2.Sphere).indicator
      (fun y => ρ (val y) * (sphChart.lam (val y))⁻¹) y) = S15.energy volume ρ := by
    have e1 : ∀ y, (({pole}ᶜ : Set ST2.Sphere).indicator (fun y => ρ (val y) *
        (sphChart.lam (val y))⁻¹) y) ^ 2 = ({pole}ᶜ : Set ST2.Sphere).indicator
        (fun y => (ρ (val y) * (sphChart.lam (val y))⁻¹) ^ 2) y := fun y => by
      by_cases h : y ∈ ({pole}ᶜ : Set ST2.Sphere)
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    simp only [S15.energy, e1]
    rw [lintegral_indicator sphChart.hT]
    refine (sphChart.area _ (((h1.comp measurable_val).mul
      (sphChart.hlam.comp measurable_val).inv).pow_const 2)).trans ?_
    rw [Measure.restrict_univ]
    refine lintegral_congr fun z => ?_
    show (ρ z * (sphChart.lam z)⁻¹) ^ 2 * sphChart.lam z ^ 2 = ρ z ^ 2
    rw [← mul_pow, mul_assoc, ENNReal.inv_mul_cancel (sphChart.pos z (mem_univ z))
      (sphChart.fin z (mem_univ z)), mul_one]
  exact ⟨hm, by rw [he]; exact h2, by rw [he]; exact h3⟩

/-- Crossing families of the plane, seen on the sphere, have the same extremal length. -/
theorem extremalLength_pt (V E F : Set ℂ) :
    extremalLength roundArea (crossingFamily (pt '' V : Set ST2.Sphere) (pt '' E) (pt '' F)) =
      extremalLength volume (crossingFamily V E F) := by
  refine sphChart.extremalLength_eq exists_density_univ exists_density_round (fun γ hγ => ?_)
    fun η hη => ?_
  · exact ⟨⟨fun t => pt (γ t), isOpenEmbedding_pt.continuous.comp γ.continuous⟩,
      ⟨mem_image_of_mem _ hγ.1, mem_image_of_mem _ hγ.2.1,
        fun t h0 h1 => mem_image_of_mem _ (hγ.2.2 t h0 h1)⟩, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · have hp : ∀ t, η t ≠ pole := by
      intro t
      have key : ∀ {W : Set ℂ} {y : ST2.Sphere}, y ∈ (pt '' W : Set ST2.Sphere) → y ≠ pole := by
        rintro W _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z
      rcases eq_or_lt_of_le t.2.1 with h | h
      · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
        rw [this]; exact key hη.1
      rcases eq_or_lt_of_le t.2.2 with h' | h'
      · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
        rw [this]; exact key hη.2.1
      · exact key (hη.2.2 t h h')
    have back : ∀ {W : Set ℂ} {y : ST2.Sphere}, y ∈ (pt '' W : Set ST2.Sphere) → val y ∈ W := by
      rintro W _ ⟨z, hz, rfl⟩; exact hz
    refine ⟨⟨fun t => val (η t), continuous_iff_continuousAt.2 fun t =>
      (continuousAt_val (hp t)).comp η.continuous.continuousAt⟩,
      ⟨back hη.1, back hη.2.1, fun t h0 h1 => back (hη.2.2 t h0 h1)⟩,
      fun t _ _ => ⟨mem_univ _, (pt_val (hp t)).symm⟩⟩

end CriticalFK.P30
