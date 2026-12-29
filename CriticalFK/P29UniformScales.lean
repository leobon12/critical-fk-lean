import CriticalFK.P29BallOscillation

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A closed, finite-scale version of the metric condition. Offsets, rather
than moving boundary points, make its dependence on the center explicit. -/
def uniformMetricSet (f : ℂ → ℂ) (Q : Set ℂ) (H : ℝ≥0) (δ : ℝ) : Set ℂ :=
  {x ∈ Q | ∀ u v : ℂ, 0 < ‖v‖ → ‖v‖ ≤ δ → ‖u‖ ≤ ‖v‖ / 4 →
    dist (f (x + u)) (f x) ≤ (H : ℝ) * dist (f (x + v)) (f x)}

theorem uniformMetricSet_antitone (f : ℂ → ℂ) (Q : Set ℂ) (H : ℝ≥0) :
    Antitone (uniformMetricSet f Q H) := by
  intro a b hab x hx
  exact ⟨hx.1, fun u v hv hvb hu => hx.2 u v hv (hvb.trans hab) hu⟩

theorem isClosed_uniformMetricSet (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsClosed Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsource : ∀ x ∈ Q, closedBall x δ ⊆ f.source) (H : ℝ≥0) :
    IsClosed (uniformMetricSet f Q H δ) := by
  have hf : ContinuousOn f Q := f.continuousOn.mono
    (fun x hx => hsource x hx (mem_closedBall_self hδ))
  have hshift : ∀ w : ℂ, ‖w‖ ≤ δ → ContinuousOn (fun x => f (x + w)) Q := by
    intro w hw
    exact f.continuousOn.comp (continuousOn_id.add continuousOn_const)
      (fun x hx => hsource x hx (by simpa [mem_closedBall, dist_eq_norm] using hw))
  apply isClosed_of_closure_subset
  intro x hx
  have hsub : uniformMetricSet f Q H δ ⊆ Q := fun _ hz => hz.1
  refine ⟨closure_minimal hsub hQ hx, fun u v hv hvδ huv => ?_⟩
  have huδ : ‖u‖ ≤ δ := huv.trans ((by linarith [norm_nonneg v] : ‖v‖ / 4 ≤ ‖v‖).trans hvδ)
  have hc : IsClosed {z ∈ Q | dist (f (z + u)) (f z) ≤
      (H : ℝ) * dist (f (z + v)) (f z)} :=
    hQ.isClosed_le
      (continuous_dist.comp_continuousOn ((hshift u huδ).prodMk hf))
      (continuousOn_const.mul
        (continuous_dist.comp_continuousOn ((hshift v hvδ).prodMk hf)))
  exact (closure_minimal
    (fun z hz => ⟨hz.1, hz.2 u v hv hvδ huv⟩ :
      uniformMetricSet f Q H δ ⊆ {z ∈ Q | dist (f (z + u)) (f z) ≤
        (H : ℝ) * dist (f (z + v)) (f z)}) hc hx).2

theorem mem_uniformMetricSet_of_metric (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x : ℂ} (hx : x ∈ Q) {δ : ℝ} (hδ : 0 < δ)
    (hsource : closedBall x δ ⊆ f.source) (H : ℝ≥0)
    (hmetric : ∀ r, 0 < r → r ≤ δ → S16.outerRadius f x (r / 4) ≤
      (H : ℝ≥0∞) * S16.innerRadius f x r) :
    x ∈ uniformMetricSet f Q H δ := by
  refine ⟨hx, fun u v hv hvδ huv => ?_⟩
  have hs : closedBall x ‖v‖ ⊆ f.source :=
    (closedBall_subset_closedBall hvδ).trans hsource
  have hh := quarter_closedBall_displacement_le f (y := x + u) hv hs
    (by simpa [mem_closedBall, dist_eq_norm] using huv) (hmetric ‖v‖ hv hvδ)
  have hvS : x + v ∈ sphere x ‖v‖ := by simp [mem_sphere, dist_eq_norm]
  have hlow : (S16.innerRadius f x ‖v‖).toReal ≤ dist (f (x + v)) (f x) := by
    have hi : S16.innerRadius f x ‖v‖ ≤ ENNReal.ofReal (dist (f (x + v)) (f x)) :=
      iInf_le_of_le ⟨x + v, hvS⟩ le_rfl
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  exact hh.trans (mul_le_mul_of_nonneg_left hlow H.coe_nonneg)

theorem metric_of_mem_uniformMetricSet (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x : ℂ} {δ r : ℝ} {H : ℝ≥0}
    (hx : x ∈ uniformMetricSet f Q H δ) (hr : 0 < r) (hrδ : r ≤ δ)
    (hsource : closedBall x r ⊆ f.source) :
    S16.outerRadius f x (r / 4) ≤ (H : ℝ≥0∞) * S16.innerRadius f x r := by
  obtain ⟨z, hz, heq⟩ := innerRadius_attained hr.le
    (f.continuousOn.mono (sphere_subset_closedBall.trans hsource))
  rw [heq]
  apply iSup_le
  intro u
  have hu : ‖(u : ℂ) - x‖ = r / 4 := by simpa only [mem_sphere, dist_eq_norm] using u.2
  have hv : ‖z - x‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hh := hx.2 ((u : ℂ) - x) (z - x) (by rwa [hv]) (by rwa [hv])
    (by rw [hu, hv])
  simp only [add_sub_cancel] at hh
  have he := ENNReal.ofReal_le_ofReal hh
  simpa only [ENNReal.ofReal_mul H.coe_nonneg, ENNReal.ofReal_coe_nnreal] using he

/-- The original pointwise hypothesis exhausts every buffered compact patch
by the closed uniform-scale sets. -/
theorem exists_uniform_scale (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x : ℂ} (hx : x ∈ Q) {b : ℝ} (hb : 0 < b)
    (hsource : closedBall x b ⊆ f.source) {K H : ℝ≥0}
    (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) (hKH : K < H) :
    ∃ n : ℕ, x ∈ uniformMetricSet f Q H (min b ((n + 1 : ℝ)⁻¹)) := by
  have hxS := hsource (mem_closedBall_self hb.le)
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventual_quarter_bound f hxS h hKH)
  obtain ⟨n, hn⟩ := exists_nat_gt (ε⁻¹)
  have hnp : (0 : ℝ) < n + 1 := by positivity
  have hnε : (n + 1 : ℝ)⁻¹ < ε := by
    exact (inv_lt_comm₀ hnp hε).mpr
      (lt_trans hn (by linarith : (n : ℝ) < n + 1))
  refine ⟨n, mem_uniformMetricSet_of_metric f hx (lt_min hb (inv_pos.mpr hnp))
    ((closedBall_subset_closedBall (min_le_left _ _)).trans hsource) H ?_⟩
  intro r hr hrδ
  apply hsmall
  refine ⟨?_, hr⟩
  simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
  exact (hrδ.trans (min_le_right _ _)).trans_lt hnε

end CriticalFK.P29
