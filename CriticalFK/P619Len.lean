import CriticalFK.P619Edge
import CriticalFK.P619Shape
import CriticalFK.P619Dil
import CriticalFK.P626Weyl
import CriticalFK.P44CouplingPaths

/-! P619: the perimeter of the inside of a loop under the addition of the radial part. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01 P603
open S04 (boundaryCircle boundaryCritical)

theorem circleLen_eq (k : PField) : circleLen 2 k = ENNReal.ofReal (S04.boundaryScale 2) •
    (boundaryCritical (slab 0) Jc (chg 2 (slab 0) E k)).map (fun x : ℝ => E x) := by
  unfold S49.circleLen S04.boundaryInitial
  simp only [ite_true]
  rfl

theorem circleLen_off (k : PField) : circleLen 2 k boundaryCircleᶜ = 0 := by
  have hm : Measurable fun x : ℝ => E x := (continuous_E.comp Complex.continuous_ofReal).measurable
  rw [circleLen_eq, Measure.smul_apply, Measure.map_apply hm P88.meas_circle.compl]
  have : (fun x : ℝ => E x) ⁻¹' boundaryCircleᶜ = ∅ := by
    ext x; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact norm_Er x
  rw [this, measure_empty, smul_zero]

/-- The length of every field under the addition of a function which is continuous up to the circle. -/
theorem circleLen_add (k : PField) {u : ℂ → ℝ} (hu : ContinuousOn u (ring 0 ∪ boundaryCircle)) :
    circleLen 2 (k + regular pWin u) = (circleLen 2 k).withDensity fun z => ENNReal.ofReal (Real.exp (u z)) := by
  have hm : Measurable fun x : ℝ => E x := (continuous_E.comp Complex.continuous_ofReal).measurable
  have hwU : ContinuousOn u (points pWin) := by rw [P625.points_ring]; exact hu.mono subset_union_left
  have hE : MapsTo E (points (slab 0) ∪ MoT.Anc.onLine Jc) (ring 0 ∪ boundaryCircle) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact Or.inl (P625.points_ring 0 ▸ (P625.conf_angle 0).maps hz)
    · exact Or.inr (norm_Er x)
  have hc := crit_weyl (P625.flat_slab one_pos) (chg 2 (slab 0) E k) (hu.comp continuous_E.continuousOn hE)
  have he := S03S2.chg_add 2 (P625.conf_angle 0) k hwU
  have hf : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (u z))) ((boundaryCritical (slab 0) Jc (chg 2 (slab 0) E k)).map fun x : ℝ => E x) := by
    refine (P625.aem_supported P88.meas_circle ?_ (hu.mono subset_union_right)).exp.ennreal_ofReal
    rw [Measure.map_apply hm P88.meas_circle.compl]
    have : (fun x : ℝ => E x) ⁻¹' boundaryCircleᶜ = ∅ := by
      ext x; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact norm_Er x
    rw [this, measure_empty]
  rw [circleLen_eq, circleLen_eq, withDensity_smul_measure]
  congr 1
  rw [← P626.map_density hm.aemeasurable hf]
  congr 1
  refine Eq.trans (congrArg _ he) ?_
  exact hc

theorem perim_le {k : PField} {u : ℂ → ℝ} (hu : ContinuousOn u (ring 0 ∪ boundaryCircle)) {b : ℝ} (hb : ∀ z ∈ boundaryCircle, u z ≤ b) :
    perim 2 (k + regular pWin u) ≤ ENNReal.ofReal (Real.exp b) * perim 2 k := by
  rw [perim, circleLen_add k hu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, perim, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (circleLen_off k)] with z hz
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hb z (not_not.1 hz)))

theorem le_perim {k : PField} {u : ℂ → ℝ} (hu : ContinuousOn u (ring 0 ∪ boundaryCircle)) {b : ℝ} (hb : ∀ z ∈ boundaryCircle, b ≤ u z) :
    ENNReal.ofReal (Real.exp b) * perim 2 k ≤ perim 2 (k + regular pWin u) := by
  rw [perim, perim, circleLen_add k hu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (circleLen_off k)] with z hz
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hb z (not_not.1 hz)))

/-! ## The chart of a good shape -/

variable {φ : ℂ → ℂ} {a : ChainShape}

theorem ring_ball : ring 0 ⊆ ball (0 : ℂ) 1 := fun u hu => by simpa using hu.2

theorem Closed.seam (h : Closed φ a) (t : ℝ) {u : ℂ} (hu : u ∈ ring 0) : S49.seamChart t a u = (Real.exp t : ℂ) * φ u := by
  rw [S49.seamChart, h.eq (ring_ball hu)]

theorem Closed.ne (h : Closed φ a) {u : ℂ} (hu : u ∈ ring 0 ∪ boundaryCircle) : φ u ≠ 0 := by
  rcases hu with hu | hu
  · intro h0
    have := h.inj (ball_subset_closedBall (ring_ball hu)) (mem_closedBall_self zero_le_one) (h0.trans h.zero.symm)
    rw [this] at hu; simp [ring] at hu
  · exact (h.rim u (by simpa [boundaryCircle] using hu)).1

theorem Closed.conf (h : Closed φ a) (t : ℝ) : Conf (S49.seamChart t a) pWin deletedPlane := by
  have hc : Conf (fun u => (Real.exp t : ℂ) * φ u) pWin deletedPlane := by
    have e : ((Real.exp t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
    refine ⟨?_, ?_, ?_⟩ <;> rw [P625.points_ring]
    · exact (h.diff.mono ring_ball).const_mul _
    · exact fun x hx y hy hxy => h.inj (ball_subset_closedBall (ring_ball hx)) (ball_subset_closedBall (ring_ball hy)) (mul_left_cancel₀ e hxy)
    · exact fun u hu => MoT.S08K.mem_del.2 (mul_ne_zero e (h.ne (Or.inl hu)))
  have he : EqOn (fun u => (Real.exp t : ℂ) * φ u) (S49.seamChart t a) (points pWin) := fun u hu => by
    rw [P625.points_ring] at hu; exact (h.seam t hu).symm
  exact ⟨hc.diff.congr fun u hu => (he hu).symm, hc.inj.congr he, hc.maps.congr he⟩

theorem Closed.log (h : Closed φ a) (t : ℝ) {u : ℂ} (hu : u ∈ ring 0 ∪ boundaryCircle) :
    Real.log ‖(Real.exp t : ℂ) * φ u‖ = t + Real.log ‖φ u‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_pos t).ne' (norm_ne_zero_iff.2 (h.ne hu)), Real.log_exp]

/-! ## The radial part -/

abbrev Starts (ω : ShapeSample) : Prop := (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0

theorem twoEnded_add (m : ℝ) (ω : ShapeSample) : twoEndedAt (m, ω) =
    Lat ω + regular deletedPlane fun z => -radialDeficit 0 ω (Real.log ‖z‖) + m := by
  have hr := P47.radial_plane_locallyIntegrable 0 ω
  rw [S03S2.reg_add (f := fun z => -radialDeficit 0 ω (Real.log ‖z‖)) (g := fun _ => m) hr.neg (S03S2.loc_cont continuousOn_const),
    S03S2.reg_neg (g := fun z => radialDeficit 0 ω (Real.log ‖z‖)) hr]
  show chargedCylinder 2 (shift (cylinderShape 0 ω) m) = _
  unfold Lat chargedCylinder cylinderShape shift
  abel

theorem sphere_eq (ω : ShapeSample) : chargedCylinder 2 (criticalCylinderField ω) = twoEndedAt (-Real.log (criticalTotal ω).toReal / 2, ω) := rfl

/-- The perimeter of the inside of the loop. -/
def ell (t : ℝ) (a : ChainShape) (h : CField) : ℝ≥0∞ := perim 2 (chg 2 pWin (S49.seamChart t a) h)

theorem Closed.chg_add (h : Closed φ a) (t m : ℝ) {ω : ShapeSample} (hω : Starts ω) :
    let u := fun z => -radialDeficit 0 ω (Real.log ‖(Real.exp t : ℂ) * φ z‖) + m
    ContinuousOn u (ring 0 ∪ boundaryCircle) ∧
      chg 2 pWin (S49.seamChart t a) (twoEndedAt (m, ω)) = chg 2 pWin (S49.seamChart t a) (Lat ω) + regular pWin u := by
  intro u
  have hR : Continuous (radialDeficit 0 ω) := (P44.radial_continuous hω 0).1
  have e : ((Real.exp t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have hφ : ContinuousOn φ (ring 0 ∪ boundaryCircle) := h.cont.mono fun u hu => by
    rcases hu with hu | hu
    · exact ball_subset_closedBall (ring_ball hu)
    · rw [mem_closedBall_zero_iff]; exact (show ‖u‖ = 1 from hu).le
  refine ⟨((hR.comp_continuousOn ((continuousOn_const.mul hφ).norm.log fun z hz =>
    norm_ne_zero_iff.2 (mul_ne_zero e (h.ne hz)))).neg).add continuousOn_const, ?_⟩
  have hc : ContinuousOn (fun z : ℂ => -radialDeficit 0 ω (Real.log ‖z‖) + m) (points deletedPlane) :=
    ((hR.comp_continuousOn P47.continuousOn_lognorm).neg).add continuousOn_const
  rw [twoEnded_add, S03S2.chg_add 2 (h.conf t) _ hc]
  congr 1
  refine S03S2.fext fun ψ => ?_
  have h1 : ContinuousOn (fun z => -radialDeficit 0 ω (Real.log ‖S49.seamChart t a z‖) + m) (points pWin) := hc.comp (h.conf t).diff.continuousOn (h.conf t).maps
  have h2 : ContinuousOn u (points pWin) := h1.congr fun z hz => by
    rw [P625.points_ring] at hz; simp only [u]; rw [h.seam t hz]
  rw [S03S2.reg_apply (S03S2.loc_cont h1), S03S2.reg_apply (S03S2.loc_cont h2)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ points pWin
  · have hz' : z ∈ ring 0 := by rwa [P625.points_ring] at hz
    simp only [u]; rw [h.seam t hz']
  · have h0 : ψ z = 0 := ψ.zero_on_compl hz
    simp only [h0, mul_zero]

/-- **The radial part changes the length at most by its extremes over the span.** -/
theorem Closed.bounds (h : Closed φ a) (t m : ℝ) {ω : ShapeSample} (hω : Starts ω) {lo hi : ℝ}
    (hr : ∀ s ∈ Icc (t - a.2.1) (t + a.2.1), lo ≤ radialDeficit 0 ω s ∧ radialDeficit 0 ω s ≤ hi) :
    ENNReal.ofReal (Real.exp (m - hi)) * ell t a (Lat ω) ≤ ell t a (twoEndedAt (m, ω)) ∧
    ell t a (twoEndedAt (m, ω)) ≤ ENNReal.ofReal (Real.exp (m - lo)) * ell t a (Lat ω) := by
  obtain ⟨hu, he⟩ := h.chg_add t m hω
  have hb : ∀ z ∈ boundaryCircle, Real.log ‖(Real.exp t : ℂ) * φ z‖ ∈ Icc (t - a.2.1) (t + a.2.1) := fun z hz => by
    have h1 := abs_le.1 (h.rim z (by simpa [boundaryCircle] using hz)).2
    rw [h.log t (Or.inr hz)]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  unfold ell
  rw [he]
  exact ⟨le_perim hu fun z hz => by linarith [(hr _ (hb z hz)).2], perim_le hu fun z hz => by linarith [(hr _ (hb z hz)).1]⟩

end CriticalFK.P619
