import CriticalFK.P351Quarter
import CriticalFK.P29OrientedMetric

/-! P351: U8.5b (p. 149), without hypotheses. The quarter bound of `P351Quarter` enters the metric
criterion proved in P29; the sign of the Jacobian comes from the turn of small circles, which passes
from the oriented maps `f n` to their uniform limit. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P351
open CriticalFK.S15 CriticalFK.P29

theorem continuousOn_planar (h : ST2.Sphere ≃ₜ ST2.Sphere) {B : Set ℂ}
    (hp : ∀ z ∈ B, h (pt z) ≠ pole) : ContinuousOn (S16.planarVersion h) B := fun z hz =>
  (ContinuousAt.comp (f := fun z : ℂ => h (pt z)) (P30.continuousAt_val (hp z hz))
    (h.continuous.comp OnePoint.continuous_coe).continuousAt).continuousWithinAt

theorem injOn_planar (h : ST2.Sphere ≃ₜ ST2.Sphere) {B : Set ℂ}
    (hp : ∀ z ∈ B, h (pt z) ≠ pole) : InjOn (S16.planarVersion h) B := by
  intro z hz w hw e
  have e1 := congrArg pt e
  change pt (P30.val (h (pt z))) = pt (P30.val (h (pt w))) at e1
  rw [P30.pt_val (hp z hz), P30.pt_val (hp w hw)] at e1
  exact P350.pt_injective (h.injective e1)

/-- The turn of small circles is the turn of every circle in a disc of injectivity. -/
theorem LocalTurn.at_radius {F : ℂ → ℂ} {x v : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn F (Metric.closedBall x R)) (hi : InjOn F (Metric.closedBall x R))
    (h : LocalTurn F x v) : HasTurn (fun t => F (circleLoop x R t) - F x) v := by
  obtain ⟨δ, hδ, hd⟩ := h
  set r₀ := min δ R
  have hr₀ : 0 < r₀ := lt_min hδ hR
  let ρ : Time → ℝ := fun s => r₀ + s * (R - r₀)
  have hle : r₀ ≤ R := min_le_right _ _
  have hρ : ∀ s : Time, 0 < ρ s ∧ ρ s ≤ R := fun s =>
    ⟨add_pos_of_pos_of_nonneg hr₀ (mul_nonneg s.2.1 (sub_nonneg.2 hle)), by
      have := mul_le_of_le_one_left (sub_nonneg.2 hle) s.2.2
      change r₀ + s * (R - r₀) ≤ R
      linarith⟩
  have hm : ∀ s t, circleLoop x (ρ s) t ∈ Metric.closedBall x R := fun s t => by
    rw [Metric.mem_closedBall, circleLoop_dist x (hρ s).1.le]; exact (hρ s).2
  have hcirc : Continuous fun p : Time × Time => circleLoop x (ρ p.1) p.2 := by
    change Continuous fun p : Time × Time => x + ((r₀ + p.1 * (R - r₀) : ℝ) : ℂ) * unitLoop p.2
    fun_prop
  let H : C(Time × Time, ℂ) := ⟨fun p => F (circleLoop x (ρ p.1) p.2) - F x,
    (hc.comp_continuous hcirc fun p => hm p.1 p.2).sub continuous_const⟩
  have h1 := (hasTurn_homotopy H
    (fun p he => circleLoop_ne x (hρ p.1).1 p.2
      (hi (hm _ _) (Metric.mem_closedBall_self hR.le) (sub_eq_zero.1 he)))
    (fun s => by
      change F (circleLoop x (ρ s) 1) - _ = F (circleLoop x (ρ s) 0) - _
      rw [circleLoop_closed]) v).1 (by
        have := hd r₀ hr₀ (min_le_left _ _)
        simpa [H, ρ] using this)
  simpa [H, ρ] using h1

/-- **A uniform limit of oriented homeomorphisms turns small circles positively.** -/
theorem localTurn_limit {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (ho : ∀ n, S16.PositiveOrientation (f n)) (hfg : TendstoUniformly (fun n => f n) g atTop)
    {x : ℂ} (hx : g (pt x) ≠ pole) :
    LocalTurn (S16.planarVersion g) x (2 * Real.pi * Complex.I) := by
  obtain ⟨R, hR, hg⟩ := exists_disc g hx
  refine ⟨R, hR, fun r hr hrR => ?_⟩
  have hgr : ∀ z ∈ Metric.closedBall x r, g (pt z) ≠ pole := fun z hz =>
    hg z (Metric.closedBall_subset_closedBall hrR hz)
  have hm : ∀ t, circleLoop x r t ∈ Metric.closedBall x r := fun t => by
    rw [Metric.mem_closedBall, circleLoop_dist x hr.le]
  have hxB : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have loop : ∀ h : ST2.Sphere ≃ₜ ST2.Sphere, (∀ z ∈ Metric.closedBall x r, h (pt z) ≠ pole) →
      Continuous fun t : Time => S16.planarVersion h (circleLoop x r t) - S16.planarVersion h x :=
    fun h hh => ((continuousOn_planar h hh).comp_continuous (circleLoop x r).continuous hm).sub
      continuous_const
  let γ : Curve ℂ := ⟨_, loop g hgr⟩
  have hγ : ∀ t, γ t ≠ 0 := fun t e => circleLoop_ne x hr t
    (injOn_planar g hgr (hm t) hxB (sub_eq_zero.1 e))
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Time))
    (γ.continuous.norm.continuousOn)
  have hmin : ∀ t, ‖γ t₀‖ ≤ ‖γ t‖ := fun t => ht₀ (mem_univ t)
  have hε : 0 < ‖γ t₀‖ / 2 := half_pos (norm_pos_iff.2 (hγ t₀))
  obtain ⟨n, hn⟩ := (planar_uniform hfg hgr hε).exists
  have hfr : ∀ z ∈ Metric.closedBall x r, f n (pt z) ≠ pole := fun z hz => (hn z hz).1
  let η : Curve ℂ := ⟨_, loop (f n) hfr⟩
  have hη : HasTurn η (2 * Real.pi * Complex.I) :=
    LocalTurn.at_radius hr (continuousOn_planar _ hfr) (injOn_planar _ hfr)
      (positiveOrientation_localTurn (f n) (ho n) (hfr x hxB))
  refine (hasTurn_perturb γ η ?_ ?_ (fun t => ?_) _).2 hη
  · change S16.planarVersion g (circleLoop x r 1) - _ = S16.planarVersion g (circleLoop x r 0) - _
    rw [circleLoop_closed]
  · change S16.planarVersion (f n) (circleLoop x r 1) - _ =
      S16.planarVersion (f n) (circleLoop x r 0) - _
    rw [circleLoop_closed]
  · refine lt_of_lt_of_le ?_ (hmin t)
    have h1 := (hn _ (hm t)).2
    have h2 := (hn x hxB).2
    have e : η t - γ t = (S16.planarVersion (f n) (circleLoop x r t) -
        S16.planarVersion g (circleLoop x r t)) -
        (S16.planarVersion (f n) x - S16.planarVersion g x) := by
      change (S16.planarVersion (f n) (circleLoop x r t) - S16.planarVersion (f n) x) -
        (S16.planarVersion g (circleLoop x r t) - S16.planarVersion g x) = _
      ring
    rw [e]
    linarith [norm_sub_le (S16.planarVersion (f n) (circleLoop x r t) -
        S16.planarVersion g (circleLoop x r t)) (S16.planarVersion (f n) x - S16.planarVersion g x)]

theorem U8_5b_of : CriticalFK.S16.U8_5b := by
  intro f g hD ho hfg U hU hg
  obtain ⟨K, hK⟩ := quarter_limit (P350.ringBudgets f hD) hfg hU hg
  have hgU : ∀ z ∈ points U, g (pt z) ≠ pole := fun z hz => hg z (subset_closure hz)
  obtain ⟨h1, -, h2, -⟩ := oriented_metric_of_jacobian_nonneg g U hgU K
    (quarter_bound_of_eventual hK) fun x hx hd =>
      determinant_nonneg_of_localTurn (localTurn_limit ho hfg (hgU x hx)) hd.hasFDerivAt
  exact ⟨⟨K, ENNReal.coe_lt_top, hK⟩, h1, h2.mono fun x hx => ⟨hx.1, hx.2.1⟩⟩

end CriticalFK.P351
#print axioms CriticalFK.P351.U8_5b_of
