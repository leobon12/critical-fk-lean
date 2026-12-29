import CriticalFK.P30Sph

/-! P515: the plane as a chart of the round sphere without one finite point `p`:
`u ↦ p + 1/u`, with `0 ↦ ∞`. Length and area change together, also at `∞` (p. 138). -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.P30

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- `u ↦ p + 1/u`, and `0 ↦ ∞`. -/
def fwd (p u : ℂ) : ST2.Sphere := if u = 0 then pole else pt (p + u⁻¹)

/-- The inverse; the omitted point goes to `0`. -/
def bwd (p : ℂ) (y : ST2.Sphere) : ℂ := y.elim 0 fun z => (z - p)⁻¹

@[simp] theorem bwd_pole (p : ℂ) : bwd p pole = 0 := rfl
@[simp] theorem bwd_pt (p z : ℂ) : bwd p (pt z) = (z - p)⁻¹ := rfl

theorem fwd_ne (p u : ℂ) : fwd p u ≠ pt p := by
  unfold fwd
  split_ifs with h
  · exact (OnePoint.coe_ne_infty p).symm
  · intro e
    have := OnePoint.coe_injective e
    exact inv_ne_zero h (by simpa using this)

theorem bwd_fwd (p u : ℂ) : bwd p (fwd p u) = u := by
  unfold fwd
  split_ifs with h
  · simp [h]
  · simp

theorem fwd_bwd {p : ℂ} {y : ST2.Sphere} (h : y ≠ pt p) : fwd p (bwd p y) = y := by
  induction y using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe z =>
    have hz : z - p ≠ 0 := fun e => h (congrArg pt (sub_eq_zero.1 e))
    change fwd p (z - p)⁻¹ = pt z
    rw [fwd, ite_eq_right (inv_ne_zero hz), inv_inv, add_sub_cancel]

theorem fwd_injective (p : ℂ) : Function.Injective (fwd p) :=
  (show Function.LeftInverse (bwd p) (fwd p) from bwd_fwd p).injective

theorem range_fwd (p : ℂ) : range (fwd p) = {pt p}ᶜ := by
  ext y; constructor
  · rintro ⟨u, rfl⟩; exact fwd_ne p u
  · intro h; exact ⟨_, fwd_bwd h⟩

theorem continuous_fwd (p : ℂ) : Continuous (fwd p) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h : u = 0
  · subst h
    rw [continuousAt_iff_punctured_nhds]
    have h1 : Tendsto (fun u : ℂ => p + u⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact (tendsto_const_add_cobounded p).comp tendsto_inv₀_nhdsNE_zero
    have h2 : Tendsto (pt : ℂ → ST2.Sphere) (cocompact ℂ) (𝓝 pole) := by
      have := OnePoint.tendsto_coe_infty (X := ℂ)
      rwa [coclosedCompact_eq_cocompact] at this
    have h3 : fwd p 0 = pole := ite_eq_left rfl
    rw [h3]
    refine (h2.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (ite_eq_right hu).symm
  · have : fwd p =ᶠ[𝓝 u] fun u => pt (p + u⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds h] with v hv
      exact ite_eq_right hv
    rw [continuousAt_congr this]
    exact isOpenEmbedding_pt.continuous.continuousAt.comp
      (continuousAt_const.add (continuousAt_inv₀ h))

theorem continuousAt_bwd {p : ℂ} {y : ST2.Sphere} (h : y ≠ pt p) : ContinuousAt (bwd p) y := by
  induction y using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    change Tendsto (fun z : ℂ => (z - p)⁻¹) (coclosedCompact ℂ) (𝓝 0)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded p)
  | coe z =>
    have hz : z - p ≠ 0 := fun e => h (congrArg pt (sub_eq_zero.1 e))
    refine isOpenEmbedding_pt.continuousAt_iff.1 ?_
    exact (continuousAt_id.sub continuousAt_const).inv₀ hz

theorem measurable_bwd (p : ℂ) : Measurable (bwd p) := by
  have hp : MeasurableSet ({pt p} : Set ST2.Sphere) := isClosed_singleton.measurableSet
  refine measurable_of_restrict_of_restrict_compl hp ?_ ?_
  · have : ({pt p} : Set ST2.Sphere).domRestrict (bwd p) = fun _ => bwd p (pt p) := by
      funext ⟨y, hy⟩; rw [mem_singleton_iff] at hy; subst hy; rfl
    rw [this]; exact measurable_const
  · refine Continuous.measurable ?_
    rw [← continuousOn_iff_continuous_domRestrict]
    exact fun y hy => (continuousAt_bwd hy).continuousWithinAt

/-- The factor of arclength, continuous also at `0`. -/
def lam (p u : ℂ) : ℝ := 2 / (‖u‖ ^ 2 + ‖p * u + 1‖ ^ 2)

theorem lam_den (p u : ℂ) : 0 < ‖u‖ ^ 2 + ‖p * u + 1‖ ^ 2 := by
  by_cases h : u = 0
  · subst h; simp
  · have := norm_pos_iff.2 h; positivity

theorem lam_pos (p u : ℂ) : 0 < lam p u := div_pos two_pos (lam_den p u)

theorem continuous_lam (p : ℂ) : Continuous (lam p) := by
  unfold lam
  exact continuous_const.div (by fun_prop) fun u => (lam_den p u).ne'

theorem lam_eq (p : ℂ) {u : ℂ} (h : u ≠ 0) : lam p u = rho (p + u⁻¹) * ‖u⁻¹‖ ^ 2 := by
  have hn := norm_pos_iff.2 h
  have e : p * u + 1 = (p + u⁻¹) * u := by field_simp
  rw [lam, rho, e, norm_mul, norm_inv]
  field_simp

theorem roundArea_singleton (y : ST2.Sphere) : roundArea {y} = 0 := by
  rw [roundArea, Measure.map_apply measurable_pt isClosed_singleton.measurableSet]
  refine withDensity_absolutelyContinuous _ _ ?_
  exact (subsingleton_singleton.preimage isOpenEmbedding_pt.injective).measure_zero _

/-- The inversion part, away from `0` and `∞`. -/
def f0 (p u : ℂ) : ℂ := p + u⁻¹

theorem f0_diff (p : ℂ) : DifferentiableOn ℂ (f0 p) {0}ᶜ := fun _ hu =>
  ((differentiableAt_inv hu).const_add p).differentiableWithinAt

theorem f0_inj (p : ℂ) : InjOn (f0 p) {0}ᶜ := fun _ _ _ _ e =>
  inv_injective (add_left_cancel e)

theorem f0_deriv (p : ℂ) (u : ℂ) : deriv (f0 p) u = -(u ^ 2)⁻¹ := by
  unfold f0; rw [deriv_const_add, deriv_inv]

theorem f0_image (p : ℂ) : f0 p '' {0}ᶜ = {p}ᶜ := by
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩ e
    exact inv_ne_zero hu (by simpa [f0] using e)
  · intro hz
    refine ⟨(z - p)⁻¹, inv_ne_zero (sub_ne_zero.2 hz), ?_⟩
    simp [f0]

/-- Composition of two charts, up to null sets, in one integral identity. -/
theorem change (p : ℂ) (μ : Measure ℂ) (ν : Measure ST2.Sphere) (m : ℝ≥0∞ → ℝ≥0∞)
    (hμ : ∀ z, μ {z} = 0) (hν : ν {pole} = 0) (hm : Measurable m)
    (mm : ∀ a b, m (a * b) = m a * m b)
    (h1 : ∀ F : ST2.Sphere → ℝ≥0∞, Measurable F → ∫⁻ y in {pole}ᶜ, F y ∂ν =
      ∫⁻ z, F (pt z) * m ((rho z).toNNReal : ℝ≥0∞) ∂μ)
    (h2 : ∀ F : ℂ → ℝ≥0∞, Measurable F → ∫⁻ y in f0 p '' {0}ᶜ, F y ∂μ =
      ∫⁻ x in {0}ᶜ, F ((holoChart isOpen_compl_singleton (f0_diff p) (f0_inj p)).g x) *
        m (‖deriv (f0 p) x‖₊ : ℝ≥0∞) ∂μ)
    (F : ST2.Sphere → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y in {pt p}ᶜ, F y ∂ν = ∫⁻ u, F (fwd p u) * m (ENNReal.ofReal (lam p u)) ∂μ := by
  have hp : MeasurableSet ({pt p}ᶜ : Set ST2.Sphere) := isClosed_singleton.measurableSet.compl
  have hq : MeasurableSet ({p}ᶜ : Set ℂ) := (measurableSet_singleton p).compl
  have n1 : (univ : Set ℂ) =ᵐ[μ] ({0}ᶜ : Set ℂ) :=
    (ae_eq_univ.2 (by rw [compl_compl]; exact hμ 0)).symm
  have n2 : (univ : Set ST2.Sphere) =ᵐ[ν] ({pole}ᶜ : Set ST2.Sphere) :=
    (ae_eq_univ.2 (by rw [compl_compl]; exact hν)).symm
  have hr : Measurable fun z : ℂ => m ((rho z).toNNReal : ℝ≥0∞) :=
    hm.comp (rho_cont.measurable.real_toNNReal).coe_nnreal_ennreal
  rw [← lintegral_indicator hp, ← setLIntegral_univ, setLIntegral_congr n2,
    h1 _ (hF.indicator hp)]
  have e1 : ∀ z, ({pt p}ᶜ : Set ST2.Sphere).indicator F (pt z) * m ((rho z).toNNReal : ℝ≥0∞) =
      ({p}ᶜ : Set ℂ).indicator (fun z => F (pt z) * m ((rho z).toNNReal : ℝ≥0∞)) z := fun z => by
    by_cases h : z = p
    · subst h; simp
    · have h' : pt z ≠ (pt p : ST2.Sphere) := fun e => h (OnePoint.coe_injective e)
      rw [indicator_of_mem (show pt z ∈ ({pt p}ᶜ : Set ST2.Sphere) from h'),
        indicator_of_mem (show z ∈ ({p}ᶜ : Set ℂ) from h)]
  simp only [e1]
  rw [lintegral_indicator hq, ← f0_image p,
    h2 (fun z => F (pt z) * m ((rho z).toNNReal : ℝ≥0∞)) ((hF.comp measurable_pt).mul hr),
    ← setLIntegral_univ (f := fun u => F (fwd p u) * _), setLIntegral_congr n1]
  refine setLIntegral_congr_fun isOpen_compl_singleton.measurableSet fun u hu => ?_
  have hu' : u ≠ 0 := hu
  simp only [holoChart_g isOpen_compl_singleton (f0_diff p) (f0_inj p) hu]
  rw [mul_assoc, ← mm]
  have e2 : fwd p u = pt (f0 p u) := ite_eq_right hu'
  rw [e2]
  congr 2
  rw [lam_eq p hu', ENNReal.ofReal_mul (rho_pos _).le, f0_deriv]
  congr 1
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

/-- **The plane as a chart of the sphere without the point `p`.** -/
def chart (p : ℂ) : ConfChart (volume : Measure ℂ) roundArea univ ({pt p}ᶜ : Set ST2.Sphere) where
  g := fwd p
  h := bwd p
  lam := fun u => ENNReal.ofReal (lam p u)
  hg := (continuous_fwd p).measurable
  hh := measurable_bwd p
  hlam := (continuous_lam p).measurable.ennreal_ofReal
  hS := MeasurableSet.univ
  hT := isClosed_singleton.measurableSet.compl
  gmem := fun u _ => fwd_ne p u
  hmem := fun _ _ => mem_univ _
  hgx := fun u _ => bwd_fwd p u
  ghy := fun _ hy => fwd_bwd hy
  pos := fun u _ => by simpa using lam_pos p u
  fin := fun _ _ => ENNReal.ofReal_ne_top
  len := fun F hF => by
    rw [Measure.restrict_univ]
    refine change p _ _ id (fun z => hausdorff_countable (countable_singleton z))
      (hausdorff_countable (countable_singleton _)) measurable_id (fun _ _ => rfl)
      (fun F hF => ?_) (fun F hF => ?_) F hF
    · have := sphChart.len F hF
      rwa [Measure.restrict_univ] at this
    · exact (holoChart isOpen_compl_singleton (f0_diff p) (f0_inj p)).len F hF
  area := fun F hF => by
    rw [Measure.restrict_univ]
    refine change p _ _ (fun a => a ^ 2) (fun z => measure_singleton z)
      (roundArea_singleton _) (measurable_id.pow_const 2) (fun a b => mul_pow a b 2)
      (fun F hF => ?_) (fun F hF => ?_) F hF
    · have := sphChart.area F hF
      rwa [Measure.restrict_univ] at this
    · exact (holoChart isOpen_compl_singleton (f0_diff p) (f0_inj p)).area F hF

end CriticalFK.P515
