import CriticalFK.P129Slab
import CriticalFK.P125Costs
import CriticalFK.P124Proxy
import CriticalFK.P93Tilt

/-! The coarse costs of the normalized whole-plane field have all moments. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P125 CriticalFK.P120

/-! ### Variables with all moments -/

section All
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ≥0∞}

def AllM (P : Measure Ω) (f : Ω → ℝ≥0∞) : Prop := AEMeasurable f P ∧ ∀ p : ℝ, 0 < p → ∫⁻ ω, f ω ^ p ∂P ≠ ⊤

theorem AllM.mono (h : AllM P g) (hf : AEMeasurable f P) (hfg : ∀ ω, f ω ≤ g ω) : AllM P f :=
  ⟨hf, fun p hp => ne_top_of_le_ne_top (h.2 p hp) (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hfg ω) hp.le)⟩

theorem AllM.mul_const (h : AllM P f) {c : ℝ≥0∞} (hc : c ≠ ⊤) : AllM P fun ω => c * f ω := by
  refine ⟨h.1.const_mul c, fun p hp => ?_⟩
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (h.1.pow_const p)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hc) (h.2 p hp)

theorem AllM.sum {ι : Type} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (h : ∀ i ∈ s, AllM P (f i)) : AllM P fun ω => ∑ i ∈ s, f i ω := by
  refine ⟨Finset.aemeasurable_fun_sum _ fun i hi => (h i hi).1, fun p hp => ?_⟩
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => sum_rpow_le s (fun i => f i ω) hp)
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun i hi => (h i hi).1.pow_const p),
    lintegral_finsetSum' _ fun i hi => (h i hi).1.pow_const p]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top _))
    (ENNReal.sum_ne_top.2 fun i hi => (h i hi).2 p hp)

theorem AllM.add (hf : AllM P f) (hg : AllM P g) : AllM P fun ω => f ω + g ω := by
  have := AllM.sum (P := P) Finset.univ (f := fun b : Bool => if b then f else g) fun b _ => by cases b <;> simpa
  simpa using this

end All

/-! ### Crossings -/

theorem good_aff {U A B : Set ℂ} (h : Good U A B) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Good (aff r z '' U) (aff r z '' A) (aff r z '' B) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hc : Continuous (P125.aff r z) := (continuous_const.mul continuous_id).add continuous_const
  have hi : Function.Injective (P125.aff r z) := fun u v h => mul_left_cancel₀ hr0 (add_right_cancel h)
  refine ⟨?_, h.cU.image _ hc.continuousOn, h.kA.image hc, h.kB.image hc, h.cA.image _ hc.continuousOn, h.cB.image _ hc.continuousOn,
    image_mono h.sA, image_mono h.sB, (disjoint_image_iff hi).2 h.dj, fun hs => h.nA (subsingleton_of_image hi _ hs),
    fun hs => h.nB (subsingleton_of_image hi _ hs)⟩
  have : P125.aff r z = (Homeomorph.mulLeft₀ (r : ℂ) hr0).trans (Homeomorph.addRight z) := rfl
  rw [this]; exact (Homeomorph.isOpenMap _) _ h.oU

theorem aff_id : aff 1 0 = id := by funext w; simp [aff]

/-- The crossing cost of the whole-plane field has all moments. -/
theorem cross_all {U A B : Set ℂ} (h : Good U A B) : AllM S01.wholePlaneLaw fun k => setCost (ext (proxy k)) U A B := by
  have hD := P124.D4_6_proxy_repaired_of
  have hm : Measurable proxy := hD.1.1.measurable
  have hp : IsProbabilityMeasure S01.wholePlaneLaw := P93.W_gauss.prob
  refine ⟨aem_setCost_ext hm h.oU h.kA.isClosed.measurableSet h.kB.isClosed.measurableSet, fun p hp => ?_⟩
  obtain ⟨C, -, H⟩ := set_moments hD h.oU h.cU h.kA h.kB h.cA h.cB h.sA h.sB h.dj h.nA h.nB hp
  have h1 := (H S01.wholePlaneLaw id P40.wholePlaneLaw_normalized 0 1 one_pos).1
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_trans (le_of_eq ?_) h1)
  refine lintegral_congr_ae ?_
  filter_upwards [P40.wholePlaneLaw_normalized.2] with k hk
  have hk' : circleAvg k 1 0 = 0 := hk
  simp only [aff_id, id, image_id', nrm, hk', mul_zero, Real.exp_zero, Real.one_rpow, mul_one, ENNReal.ofReal_one, div_one]

theorem winding_all (z : ℂ) {r : ℝ} (hr : 0 < r) : AllM S01.wholePlaneLaw fun k => windingCost (ext (proxy k)) z r := by
  have hm : Measurable proxy := P124.D4_6_proxy_repaired_of.1.1.measurable
  refine ((AllM.sum Finset.univ fun k _ => cross_all (good_aff (st_good k) hr z)).mul_const (c := 3) (by norm_num)).mono (aem_winding_ext hm z r)
    fun k => winding_strips (proxy k) hr (by rw [sub_self, norm_zero]; positivity)

/-! ### The coarse box -/

def Bx : Set ℂ := {z | -(3 / 4) < z.re ∧ z.re < 5 / 4 ∧ 1 / 25 < z.im ∧ z.im < 5 / 4}

theorem Bx_open : IsOpen Bx := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
  ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))

theorem Bx_convex : Convex ℝ Bx := (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
  ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))

theorem Bx_coarse : Bx ⊆ coarseBox := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

theorem ball_Bx {c : ℂ} {r : ℝ} (h1 : -(3 / 4) < c.re - r) (h2 : c.re + r < 5 / 4) (h3 : 1 / 25 < c.im - r) (h4 : c.im + r < 5 / 4) :
    Metric.closedBall c r ⊆ Bx := fun w hw => by
  have a := abs_le.1 ((re_close w c).trans hw)
  have b := abs_le.1 ((im_close w c).trans hw)
  exact ⟨by linarith [a.1], by linarith [a.2], by linarith [b.1], by linarith [b.2]⟩

theorem good_balls {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : Metric.closedBall c r ⊆ Bx) (h' : Metric.closedBall c' r' ⊆ Bx)
    (hd : r + r' < dist c c') : Good Bx (Metric.closedBall c r) (Metric.closedBall c' r') := by
  have two : ∀ (c : ℂ) {r : ℝ}, 0 < r → ¬ (Metric.closedBall c r).Subsingleton := fun c r hr hs => by
    have := hs (x := c) (Metric.mem_closedBall_self hr.le) (y := c + r) (by simp [abs_of_pos hr])
    simp at this; exact hr.ne' this
  exact ⟨Bx_open, Bx_convex.isConnected ⟨c, h (Metric.mem_closedBall_self hr.le)⟩, isCompact_closedBall _ _, isCompact_closedBall _ _,
    (convex_closedBall _ _).isConnected ⟨c, Metric.mem_closedBall_self hr.le⟩,
    (convex_closedBall _ _).isConnected ⟨c', Metric.mem_closedBall_self hr'.le⟩, h, h', Metric.closedBall_disjoint_closedBall hd,
    two c hr, two c' hr'⟩

theorem hub_in {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Metric.closedBall (hub x) (1 / 8) ⊆ Bx := by
  refine ball_Bx ?_ ?_ ?_ ?_ <;> simp only [hub_re, hub_im] <;> linarith [hx.1, hx.2]

theorem term_in {x : ℝ} (hx : x ∈ Icc (-(6 / 10) : ℝ) (6 / 10)) : Metric.closedBall (boxCenter 0 x) (scale 0 / 4) ⊆ Bx := by
  have h := scale_zero_bounds
  refine ball_Bx ?_ ?_ ?_ ?_ <;> simp only [boxCenter_re, boxCenter_im] <;> linarith [hx.1, hx.2, h.1, h.2]

theorem coarse_all : AllM S01.wholePlaneLaw fun k => coarseIn Bx (ext (proxy k)) := by
  have hs := scale_zero_bounds
  have hs0 := scale_pos 0
  unfold coarseIn
  refine (((winding_all _ (by norm_num)).add (winding_all _ (by norm_num))).add (cross_all ?_)).add
    (AllM.sum _ fun j hj => (winding_all _ hs0).add (cross_all ?_))
  · refine good_balls (by norm_num) (by norm_num) (hub_in (by norm_num)) (hub_in (by norm_num)) ?_
    have : dist (hub 0) (hub 1) = 1 := by simp [hub, dist_eq_norm]
    rw [this]; norm_num
  · refine good_balls (by positivity) (by norm_num) (term_in (coarse_range hj)) (hub_in (by norm_num)) ?_
    have := im_close (boxCenter 0 ((j : ℝ) * scale 0)) (hub 0)
    rw [boxCenter_im, hub_im] at this
    have h2 := neg_abs_le (4 * scale 0 - 1)
    have h3 : 1 - 4 * scale 0 ≤ dist (boxCenter 0 ((j : ℝ) * scale 0)) (hub 0) := by linarith
    linarith [hs.1, hs.2]

end CriticalFK.P129
