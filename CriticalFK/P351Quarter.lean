import CriticalFK.S16StatementsConformal
import CriticalFK.P350Budget
import CriticalFK.P350Rings
import CriticalFK.P350Separate

/-! P351: the quarter bound of page 149. One round ring of the source with extremal length at least
`c₀` is crossed by every circle about `f x` whose radius lies between the two radial extrema. The
bound passes to a uniform limit, since it does not depend on the index. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P351
open CriticalFK.P350

/-- The quarter bound at one scale, for one homeomorphism of the sphere. -/
theorem quarter_one (h : ST2.Sphere ≃ₜ ST2.Sphere) {x : ℂ} {r Λ : ℝ} {c₀ : ℝ≥0∞} (hr : 0 < r)
    (hΛ : 0 < Λ) (hc : ENNReal.ofReal (2 * Real.pi / Λ) < c₀)
    (hb : c₀ ≤ S16.imageEL h (S16.planarRing x (r / 2) (2 * (r / 2))))
    (hp : ∀ z ∈ Metric.closedBall x r, h (pt z) ≠ pole) {y z : ℂ}
    (hy : y ∈ Metric.sphere x (r / 4)) (hz : z ∈ Metric.sphere x r) :
    ‖S16.planarVersion h y - S16.planarVersion h x‖ ≤
      Real.exp Λ * ‖S16.planarVersion h z - S16.planarVersion h x‖ := by
  have hpt : ∀ w ∈ Metric.closedBall x r, pt (S16.planarVersion h w) = h (pt w) :=
    fun w hw => P30.pt_val (hp w hw)
  have hxB : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hyB : y ∈ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hy)
  have hzB : z ∈ Metric.closedBall x r := Metric.sphere_subset_closedBall hz
  have hl : 0 < ‖S16.planarVersion h z - S16.planarVersion h x‖ := by
    refine norm_pos_iff.2 fun e => ?_
    have e1 := congrArg pt (sub_eq_zero.1 e)
    rw [hpt z hzB, hpt x hxB] at e1
    have e2 : z = x := pt_injective (h.injective e1)
    rw [Metric.mem_sphere, e2, dist_self] at hz
    exact hr.ne hz
  by_contra hne
  push Not at hne
  have hL := (mul_pos (Real.exp_pos Λ) hl).trans hne
  have hlog : Real.log ‖S16.planarVersion h z - S16.planarVersion h x‖ + Λ <
      Real.log ‖S16.planarVersion h y - S16.planarVersion h x‖ := by
    rw [Real.lt_log_iff_exp_lt hL, Real.exp_add, Real.exp_log hl, mul_comm]
    exact hne
  have hab := (lt_add_of_pos_right _ hΛ).trans hlog
  obtain ⟨s, hs, h1⟩ := exists_avoiding h x hr 1
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using hb) (S16.planarVersion h x) hab (by
      rw [Nat.cast_one, one_mul]
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hc
      exact div_le_div_of_nonneg_left (by positivity) hΛ (by linarith))
  have h2 := (Real.log_lt_iff_lt_exp hl).1 hs.1
  have h3 := (Real.lt_log_iff_exp_lt hL).1 hs.2
  rcases h1 with h1 | h1
  · obtain ⟨w, h4, h5⟩ := meets_circle
      ((preconnected_disk x (r / 2 ^ 1)).image h h.continuous.continuousOn)
      (mem_image_of_mem h (mem_image_of_mem pt (Metric.mem_closedBall_self (by positivity))))
      (mem_image_of_mem h (mem_image_of_mem pt
        (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hy))))
      (c := S16.planarVersion h x) (r := Real.exp s)
      (by rw [← hpt x hxB]; exact mem_inside.2 (by simpa using Real.exp_pos s))
      (by rw [← hpt y hyB]; exact mem_outside.2 h3)
    exact h1 w h4 h5
  · obtain ⟨w, h4, v, h5, h6⟩ := meets_circle
      ((preconnected_compl_inside x hr).image h h.continuous.continuousOn)
      (x := h (pt z)) (y := pole)
      (mem_image_of_mem h fun h7 => absurd (mem_inside.1 h7)
        (by rw [← dist_eq_norm, Metric.mem_sphere.1 hz]; exact lt_irrefl r))
      ⟨h.symm pole, fun ⟨v, hv, e⟩ => hp v (Metric.ball_subset_closedBall hv)
        (by rw [e, h.apply_symm_apply]), h.apply_symm_apply _⟩
      (c := S16.planarVersion h x) (r := Real.exp s)
      (by rw [← hpt z hzB]; exact mem_inside.2 h2) (pole_mem_outside _ _)
    obtain ⟨v', h7, h8⟩ := h1 w h4
    exact h5 (h.injective (h8.trans h6.symm) ▸ h7)

theorem isMobius_refl : ST2.IsMobius (Homeomorph.refl ST2.Sphere) := by
  refine ⟨1, 0, 0, 1, by norm_num, fun p => ?_⟩
  induction p using OnePoint.rec with
  | infty => simp [ST2.fractional, pole]
  | coe z => simp [ST2.fractional, pt]

section limit
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}

/-- Uniform convergence on the sphere, read in the plane on a disc whose image avoids the pole. -/
theorem planar_uniform (hfg : TendstoUniformly (fun n => f n) g atTop) {x : ℂ} {R : ℝ}
    (hg : ∀ z ∈ Metric.closedBall x R, g (pt z) ≠ pole) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x R, f n (pt z) ≠ pole ∧
      ‖S16.planarVersion (f n) z - S16.planarVersion g z‖ < ε := by
  classical
  have hA : IsCompact ((fun z => g (pt z)) '' Metric.closedBall x R) :=
    (isCompact_closedBall x R).image (g.continuous.comp OnePoint.continuous_coe)
  have hne : ∀ p ∈ (fun z => g (pt z)) '' Metric.closedBall x R, p ≠ pole := by
    rintro _ ⟨z, hz, rfl⟩; exact hg z hz
  let φ : ST2.Sphere → ℝ := fun p => if p = pole then 1 else 0
  have hφ : ∀ p ∈ (fun z => g (pt z)) '' Metric.closedBall x R, ContinuousAt φ p := by
    intro p hp
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds (hne p hp)] with q hq
    exact (ite_eq_right hq).symm
  have h1 := hfg _ (hA.uniformContinuousAt_of_continuousAt φ hφ (Metric.dist_mem_uniformity one_pos))
  have h2 := hfg _ (hA.uniformContinuousAt_of_continuousAt P30.val
    (fun p hp => P30.continuousAt_val (hne p hp)) (Metric.dist_mem_uniformity hε))
  filter_upwards [h1, h2] with n h1 h2 z hz
  refine ⟨fun e => ?_, ?_⟩
  · have h3 : dist (φ (g (pt z))) (φ (f n (pt z))) < 1 := h1 (pt z) (mem_image_of_mem _ hz)
    simp [φ, e, hg z hz] at h3
  · have h3 : dist (P30.val (g (pt z))) (P30.val (f n (pt z))) < ε :=
      h2 (pt z) (mem_image_of_mem _ hz)
    rw [dist_comm, dist_eq_norm] at h3
    exact h3

theorem planar_tendsto (hfg : TendstoUniformly (fun n => f n) g atTop) {z : ℂ}
    (hg : g (pt z) ≠ pole) :
    Tendsto (fun n => S16.planarVersion (f n) z) atTop (𝓝 (S16.planarVersion g z)) :=
  (P30.continuousAt_val hg).tendsto.comp (hfg.tendsto_at (pt z))

/-- A disc about a point with finite image, whose image avoids the pole. -/
theorem exists_disc (g : ST2.Sphere ≃ₜ ST2.Sphere) {x : ℂ} (hx : g (pt x) ≠ pole) :
    ∃ R > 0, ∀ z ∈ Metric.closedBall x R, g (pt z) ≠ pole := by
  have ho : IsOpen {z : ℂ | g (pt z) ≠ pole} :=
    (isClosed_singleton (x := (pole : ST2.Sphere))).isOpen_compl.preimage
      (g.continuous.comp OnePoint.continuous_coe)
  exact Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hx)

/-- **The quarter bound for the limit**, with one constant on a relatively compact set. -/
theorem quarter_limit (hR : S16.RingBudgets f) (hfg : TendstoUniformly (fun n => f n) g atTop)
    {V : Set ℂ} (hV : IsCompact (closure V)) (hg : ∀ z ∈ closure V, g (pt z) ≠ pole) :
    ∃ K : ℝ≥0, S16.HasQuarterBound (S16.planarVersion g) V K := by
  obtain ⟨c₀, hc₀, hring⟩ := hR.2 (Homeomorph.refl _) isMobius_refl
    (Metric.cthickening 1 (closure V)) hV.cthickening 2 one_lt_two
  obtain ⟨Λ, hΛ, hc⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ENNReal.ofReal (2 * Real.pi / Λ) < c₀ := by
    obtain ⟨q, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc₀
    have hq : (0 : ℝ) < q := by exact_mod_cast h1
    have hpi := Real.pi_pos
    refine ⟨2 * Real.pi / q, by positivity, ?_⟩
    rwa [show 2 * Real.pi / (2 * Real.pi / (q : ℝ)) = q by field_simp, ENNReal.ofReal_coe_nnreal]
  refine ⟨(Real.exp Λ).toNNReal, fun x hx => ?_⟩
  obtain ⟨R, hR0, hRg⟩ := exists_disc g (hg x (subset_closure hx))
  refine ⟨min 1 R, lt_min one_pos hR0, fun r hr hrδ => ?_⟩
  have hr1 : r ≤ 1 := (hrδ.trans_le (min_le_left _ _)).le
  have hrR : r ≤ R := (hrδ.trans_le (min_le_right _ _)).le
  have hgr : ∀ z ∈ Metric.closedBall x r, g (pt z) ≠ pole := fun z hz =>
    hRg z (Metric.closedBall_subset_closedBall hrR hz)
  have hev : ∀ᶠ n in atTop, c₀ ≤ S16.imageEL (f n) (S16.planarRing x (r / 2) (2 * (r / 2))) :=
    hring x (r / 2) (by positivity) (by
      rw [mul_div_cancel₀ r two_ne_zero]
      exact (Metric.closedBall_subset_closedBall hr1).trans
        (Metric.closedBall_subset_cthickening (subset_closure hx) 1))
  have key : ∀ y ∈ Metric.sphere x (r / 4), ∀ z ∈ Metric.sphere x r,
      ‖S16.planarVersion g y - S16.planarVersion g x‖ ≤
        Real.exp Λ * ‖S16.planarVersion g z - S16.planarVersion g x‖ := by
    intro y hy z hz
    have tx := planar_tendsto hfg (hgr x (Metric.mem_closedBall_self hr.le))
    have ty := planar_tendsto hfg (hgr y (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.sphere_subset_closedBall hy)))
    have tz := planar_tendsto hfg (hgr z (Metric.sphere_subset_closedBall hz))
    refine le_of_tendsto_of_tendsto (ty.sub tx).norm ((tz.sub tx).norm.const_mul _) ?_
    filter_upwards [hev, planar_uniform hfg hgr one_pos] with n h1 h2
    exact quarter_one (f n) hr hΛ hc h1 (fun w hw => (h2 w hw).1) hy hz
  refine iSup_le fun y => ?_
  rw [S16.innerRadius, ENNReal.mul_iInf_of_ne (by
    simpa using Real.exp_pos Λ) ENNReal.coe_ne_top]
  refine le_iInf fun z => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ ENNReal.ofReal (Real.exp Λ) * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos Λ).le]
  exact ENNReal.ofReal_le_ofReal (key y y.2 z z.2)

end limit

end CriticalFK.P351
