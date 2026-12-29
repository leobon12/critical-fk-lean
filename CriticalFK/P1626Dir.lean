import CriticalFK.P321Law
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! P1626, part 1: smooth directions with angular mean zero, supported in a small disk off the origin, and the joint
law of the moved shape and the old area constant in such a direction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical Real
namespace CriticalFK.P1626
open S01 P321

/-- The bump about c with radius r. -/
def hump (c : ℂ) {r : ℝ} (hr : 0 < r) : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

/-- Its angular derivative. -/
def dirFun (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : ℝ := fderiv ℝ (hump c hr) z (Complex.I * z)

theorem hump_smooth (c : ℂ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (hump c hr) := (hump c hr).contDiff

theorem dir_smooth (c : ℂ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (dirFun c hr) :=
  ((hump_smooth c hr).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiff_const.mul contDiff_id)

theorem dir_support (c : ℂ) {r : ℝ} (hr : 0 < r) : tsupport (dirFun c hr) ⊆ Metric.closedBall c r := by
  have h1 : tsupport (hump c hr) = Metric.closedBall c r := (hump c hr).tsupport_eq
  rw [← h1]
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hn
  apply hz
  have : fderiv ℝ (hump c hr) z = 0 := by
    by_contra h
    exact hn (support_fderiv_subset ℝ h)
  simp [dirFun, this]

theorem dir_compact (c : ℂ) {r : ℝ} (hr : 0 < r) : HasCompactSupport (dirFun c hr) :=
  (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _) (dir_support c hr)

theorem dir_zero {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∉ Metric.closedBall c r) : dirFun c hr z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (dir_support c hr h)

/-- The direction as a test function. -/
def dir (c : ℂ) {r : ℝ} (hr : 0 < r) : PlaneTest where
  toFun := dirFun c hr
  contDiff' := dir_smooth c hr
  hasCompactSupport' := dir_compact c hr
  tsupport_subset' := fun _ _ => trivial

theorem dir_apply (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : dir c hr z = dirFun c hr z := rfl

theorem hump_circle (c : ℂ) {r : ℝ} (hr : 0 < r) (s θ : ℝ) :
    HasDerivAt (fun θ : ℝ => hump c hr (circleMap 0 s θ)) (dirFun c hr (circleMap 0 s θ)) θ := by
  have h1 : HasFDerivAt (hump c hr) (fderiv ℝ (hump c hr) (circleMap 0 s θ)) (circleMap 0 s θ) :=
    ((hump_smooth c hr).differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp_hasDerivAt θ (hasDerivAt_circleMap 0 s θ)
  rw [mul_comm] at h2
  exact h2

theorem dir_mean (c : ℂ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, dir c hr (circleMap 0 s θ) = 0 := by
  have hc : Continuous fun θ => dirFun c hr (circleMap 0 s θ) :=
    (dir_smooth c hr).continuous.comp (continuous_circleMap 0 s)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hump_circle c hr s θ)
    (hc.intervalIntegrable 0 (2 * π))
  have e : circleMap 0 s (2 * π) = circleMap 0 s 0 := by
    have := periodic_circleMap 0 s 0
    rwa [zero_add] at this
  rw [e, sub_self] at h
  exact h

theorem dir_ne {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : r < ‖c‖) : ∃ z, dir c hr z ≠ 0 := by
  by_contra! h
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => hump c hr (circleMap 0 ‖c‖ θ)) 0 θ := by
    have := hump_circle c hr ‖c‖ θ
    rwa [← dir_apply, h] at this
  have hk := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt) (fun θ => (hd θ).deriv)
  have e1 : circleMap 0 ‖c‖ c.arg = c := by
    rw [circleMap_zero]; exact Complex.norm_mul_exp_arg_mul_I c
  have e2 : circleMap 0 ‖c‖ (c.arg + π) = -c := by
    rw [circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]; ring
  have h2 := hk c.arg (c.arg + π)
  simp only [e1, e2] at h2
  have h3 : hump c hr c = 1 := (hump c hr).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  have h4 : hump c hr (-c) = 0 := by
    refine (hump c hr).zero_of_le_dist ?_
    change r ≤ _
    rw [dist_eq_norm, show -c - c = (-2 : ℂ) * c by ring, norm_mul]
    norm_num
    linarith [norm_nonneg c]
  rw [h3, h4] at h2
  exact one_ne_zero h2

/-- A direction which moves only the lateral coordinate. -/
structure IsDirection (g : PlaneTest) : Prop where
  mean : ∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 r θ) = 0
  ne : ∃ z, g z ≠ 0

theorem dir_direction {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : r < ‖c‖) : IsDirection (dir c hr) :=
  ⟨fun s _ => dir_mean c hr s, dir_ne hr hc⟩

/-- Cameron–Martin for the lateral field. -/
theorem lateral_shift {g : PlaneTest} (hg : IsDirection g) (u : ℝ) :
    lateralLaw.map (fun Y => Y + regular ⊤ (fun z => u * g z)) ≪ lateralLaw := by
  have h0 : ∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, (u • g) (circleMap 0 r θ) = 0 := by
    intro r hr
    change ∫ θ in (0 : ℝ)..2 * π, u * g (circleMap 0 r θ) = 0
    rw [intervalIntegral.integral_const_mul, hg.mean r hr, mul_zero]
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  have H := MoT.S03J1.shift_gauss (MoT.S03J1.ker_latC ⊤) lateralLaw_gauss (u • g) 0
    (hne.mono fun z hz _ => by rw [sub_zero]; exact MoT.S03J1.pot_latC _ h0 hz)
  have e : (fun Y : PlaneField => Y + regular ⊤ (fun z => u * g z)) =
      fun Y => Y + regular ⊤ (fun z => (u • g) z - 0) := by
    simp only [sub_zero]; rfl
  rw [e, H]
  exact withDensity_absolutelyContinuous _ _

theorem shape_move_ac {g : PlaneTest} (hg : IsDirection g) (u : ℝ) : shapeLaw.map (move g u) ≪ shapeLaw := by
  have hm : Measurable (fun Y : PlaneField => Y + regular ⊤ (fun z => u * g z)) :=
    Lib.N25_2.measurable_add_fld _
  have e : move g u = Prod.map id (Prod.map id
      (fun Y : PlaneField => Y + regular ⊤ (fun z => u * g z))) := rfl
  have : IsProbabilityMeasure (lateralLaw.map (fun Y : PlaneField => Y + regular ⊤ (fun z => u * g z))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [e]
  unfold shapeLaw
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  exact Measure.AbsolutelyContinuous.rfl.prod (Measure.AbsolutelyContinuous.rfl.prod (lateral_shift hg u))

/-- The moved shape and the OLD constant have a joint law with the null sets of a product. -/
theorem pair_ae (hE : S01.E2_1) {g : PlaneTest} (hd : IsDirection g) {N : Set (ShapeSample × ℝ)}
    (hN : MeasurableSet N) (h0 : ∀ᵐ x ∂shapeLaw.prod gam, x ∉ N) :
    ∀ᵐ p ∂shapeLaw.prod gam, (move g p.2 p.1, oldC p.1) ∉ N := by
  have hg : Continuous g := g.continuous
  have hmv := measurable_move hg
  have hF : Measurable (fun q : ShapeSample × ℝ => (q.1, oldC (move g (-q.2) q.1))) :=
    measurable_fst.prodMk (measurable_oldC.comp (hmv.comp (measurable_fst.prodMk measurable_snd.neg)))
  have h1 : ∀ᵐ ω ∂shapeLaw, ∀ᵐ u ∂gam, (ω, oldC (move g (-u) ω)) ∉ N := by
    filter_upwards [ae_good hE, Measure.ae_ae_of_ae_prod h0] with ω hω h2
    have h3 : volume (Prod.mk ω ⁻¹' N) = 0 := by
      refine (gaussianReal_absolutelyContinuous' 0 one_ne_zero) ?_
      exact measure_eq_zero_iff_ae_notMem.2 h2
    have hneg : ∃ z, (fun z => -g z) z ≠ 0 := by
      obtain ⟨z, hz⟩ := hd.ne
      exact ⟨z, neg_ne_zero.2 hz⟩
    have hb : ∃ M : ℝ, ∀ z, |(fun z => -g z) z| ≤ M := by
      obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support g.hasCompactSupport
      exact ⟨M, fun z => by rw [abs_neg]; exact hM z⟩
    filter_upwards [oldC_ac hg.neg hb hneg hω h3] with u hu
    have e : move g (-u) ω = move (fun z => -g z) u ω := by
      unfold move
      simp only [neg_mul, mul_neg]
    rw [e]
    exact hu
  have h2 := (Measure.ae_ae_comm (p := fun ω u => (ω, oldC (move g (-u) ω)) ∉ N) (hF hN.compl)).1 h1
  have hT : Measurable (fun p : ShapeSample × ℝ => (move g p.2 p.1, oldC p.1)) :=
    hmv.prodMk (measurable_oldC.comp measurable_fst)
  refine (Measure.ae_prod_iff_ae_ae (hT hN.compl)).2 ?_
  refine (Measure.ae_ae_comm (p := fun ω u => (move g u ω, oldC ω) ∉ N) (hT hN.compl)).2 ?_
  filter_upwards [h2] with u hu
  have hmu : Measurable (move g u) := hmv.comp (measurable_id.prodMk measurable_const)
  filter_upwards [ae_of_ae_map hmu.aemeasurable ((shape_move_ac hd u).ae_le hu)] with ω hω
  rwa [move_neg hg] at hω

end CriticalFK.P1626
