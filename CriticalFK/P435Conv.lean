import CriticalFK.P435List
import CriticalFK.P290Field
import Mathlib.Analysis.Complex.OpenMapping

/-! P435, second cut, part 10: convergence of charts and of the readings by area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}

theorem isOpen_H : IsOpen H := hWin.isOpen

/-- Locally uniform convergence is convergence along moving points. -/
theorem tlu_iff (hF : ContinuousOn F H) : TendstoLocallyUniformlyOn f F atTop H ↔
    ∀ z ∈ H, Tendsto (fun q : ℕ × ℂ => f q.1 q.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) := by
  rw [isOpen_H.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun z hz => ?_
  have h1 : Tendsto (fun q : ℕ × ℂ => F q.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) := (hF.continuousAt (isOpen_H.mem_nhds hz)).tendsto.comp tendsto_snd
  rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  constructor
  · intro h
    exact tendsto_of_tendsto_of_dist h1 h
  · intro h
    have := h1.dist h
    rwa [dist_self] at this

theorem tlu_at (hF : ContinuousOn F H) (h : TendstoLocallyUniformlyOn f F atTop H) {z : ℂ} (hz : z ∈ H) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => f n (w n)) atTop (𝓝 (F z)) := ((tlu_iff hF).1 h z hz).comp (tendsto_id.prodMk hw)

/-- Compositions. -/
theorem tlu_comp {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ContinuousOn F H) (hG : ContinuousOn G H) (mG : MapsTo G H H) (h : TendstoLocallyUniformlyOn f F atTop H)
    (h' : TendstoLocallyUniformlyOn g G atTop H) : TendstoLocallyUniformlyOn (fun n => f n ∘ g n) (F ∘ G) atTop H := by
  rw [tlu_iff (hF.comp hG mG)]
  intro z hz
  have h1 := (tlu_iff hG).1 h' z hz
  exact ((tlu_iff hF).1 h (G z) (mG hz)).comp (tendsto_fst.prodMk h1)

/-- Dilations. -/
theorem tlu_mul {a : ℕ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) : TendstoLocallyUniformlyOn (fun n => mulChart (a n : ℂ)) (mulChart (b : ℂ)) atTop H := by
  have hc : ContinuousOn (mulChart (b : ℂ)) H := (continuous_const.mul continuous_id).continuousOn
  rw [tlu_iff hc]
  intro z _
  exact (((Complex.continuous_ofReal.tendsto b).comp h).comp tendsto_fst).mul tendsto_snd

/-- **The preimages converge** (Hurwitz). -/
theorem src_tendsto (hf : ∀ n, Conf (f n) hWin hWin) (hF : Conf F hWin hWin) (h : TendstoLocallyUniformlyOn f F atTop H) {w : ℂ} (hw : w ∈ H)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 (F w))) : (∀ᶠ n in atTop, z n ∈ f n '' H) ∧ Tendsto (fun n => src (f n) (z n)) atTop (𝓝 w) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∃ v ∈ H, dist v w < ε ∧ f n v = z n := by
    intro ε hε
    obtain ⟨ρ, hρ, hρH⟩ := Metric.isOpen_iff.1 isOpen_H w hw
    set r := min (ρ / 2) (ε / 2) with hr
    have r0 : 0 < r := lt_min (by linarith) (by linarith)
    have hsub : Metric.closedBall w r ⊆ H := (Metric.closedBall_subset_ball (by have := min_le_left (ρ / 2) (ε / 2); linarith)).trans hρH
    have hne : (Metric.sphere w r).Nonempty := (NormedSpace.sphere_nonempty).2 r0.le
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere w r).exists_isMinOn hne
      (((hF.diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans hsub)).sub continuousOn_const).norm (f := fun v => F v - F w))
    set δ := ‖F v₀ - F w‖ with hδ
    have δ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      have := hF.inj (hsub (Metric.sphere_subset_closedBall hv₀)) hw e
      rw [this, Metric.mem_sphere, dist_self] at hv₀; exact r0.ne hv₀)
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall w r)).1 (h.mono hsub)
    have h1 := Metric.tendstoUniformlyOn_iff.1 hu (δ / 4) (by linarith)
    have h2 := Metric.tendsto_nhds.1 hz (δ / 8) (by linarith)
    have hu' := Metric.tendstoUniformlyOn_iff.1 hu (δ / 8) (by linarith)
    filter_upwards [h1, h2, hu'] with n n1 n2 n3
    have hd : DifferentiableOn ℂ (f n) (Metric.closedBall w r) := (hf n).diff.mono hsub
    have h3 : DiffContOnCl ℂ (f n) (Metric.ball w r) :=
      ⟨hd.mono Metric.ball_subset_closedBall, by rw [closure_ball w r0.ne']; exact hd.continuousOn⟩
    have hww : w ∈ Metric.closedBall w r := Metric.mem_closedBall_self r0.le
    have h4 : ∀ v ∈ Metric.sphere w r, δ / 2 ≤ ‖f n v - f n w‖ := fun v hv => by
      have a1 : δ ≤ ‖F v - F w‖ := hmin hv
      have a2 := n1 v (Metric.sphere_subset_closedBall hv)
      have a3 := n1 w hww
      rw [dist_eq_norm] at a2 a3
      have e : F v - F w = (F v - f n v) + (f n v - f n w) - (F w - f n w) := by ring
      have a4 := (norm_sub_le ((F v - f n v) + (f n v - f n w)) (F w - f n w)).trans (add_le_add_left (norm_add_le _ _) _)
      rw [← e] at a4; linarith
    have h5 : ∃ᶠ v in 𝓝 w, f n v ≠ f n w := by
      have h6 : ∀ᶠ v in 𝓝[≠] w, f n v ≠ f n w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hw), self_mem_nhdsWithin] with v hv hne' e
        exact hne' ((hf n).inj hv hw e)
      exact h6.frequently.filter_mono nhdsWithin_le_nhds
    have h7 := h3.ball_subset_image_closedBall r0 h4 h5
    have h8 : z n ∈ Metric.ball (f n w) (δ / 2 / 2) := by
      rw [Metric.mem_ball]
      have := dist_triangle (z n) (F w) (f n w)
      have := n3 w hww
      linarith
    obtain ⟨v, hv, e⟩ := h7 h8
    refine ⟨v, hsub hv, (Metric.mem_closedBall.1 hv).trans_lt ?_, e⟩
    have := min_le_right (ρ / 2) (ε / 2); linarith
  have hi : ∀ n, P87.Inj H H (f n) (src (f n)) := fun n => P87.source_inj (hf n)
  refine ⟨(key 1 one_pos).mono fun n ⟨v, hv, _, e⟩ => ⟨v, hv, e⟩, Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono ?_⟩
  rintro n ⟨v, hv, hd, e⟩
  rw [← e, (hi n).left v hv]; exact hd

/-! ## Tests -/

/-- `Θ` is a Borel test, at most 1, continuous for convergence on smooth functions. -/
structure Ct (Θ : HField → ℝ≥0∞) : Prop where
  meas : Measurable Θ
  le : ∀ g, Θ g ≤ 1
  lim : ∀ (g : ℕ → HField) (g₀ : HField), (∀ φ : HTest, Tendsto (fun n => g n φ) atTop (𝓝 (g₀ φ))) → Tendsto (fun n => Θ (g n)) atTop (𝓝 (Θ g₀))

theorem ct_tl (l : List Cj) : Ct (tl l) := by
  refine ⟨measurable_tl l, tl_le l, fun g g₀ h => ENNReal.tendsto_ofReal ?_⟩
  unfold tr
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((differentiable_sigmoid.continuous.tendsto _).comp (h _)).mul ih

theorem ct_one : Ct fun _ => 1 := ⟨measurable_const, fun _ => le_rfl, fun _ _ _ => tendsto_const_nhds⟩

/-- The field in converging charts. -/
theorem Ct.chart {Θ : HField → ℝ≥0∞} (T : Ct Θ) (hf : ∀ n, Conf (f n) hWin hWin) (hF : Conf F hWin hWin)
    (h : TendstoLocallyUniformlyOn f F atTop H) (k : HField) : Tendsto (fun n => Θ (chg 2 hWin (f n) k)) atTop (𝓝 (Θ (chg 2 hWin F k))) :=
  T.lim _ _ fun φ => P290.chg_tendsto (γ := fun _ => 2) (γ₀ := 2) tendsto_const_nhds hf hF h (h := fun _ => k) (h₀ := k) (fun _ => tendsto_const_nhds) φ

theorem Ct.dl {Θ : HField → ℝ≥0∞} (T : Ct Θ) (hf : ∀ n, Conf (f n) hWin hWin) (hF : Conf F hWin hWin)
    (h : TendstoLocallyUniformlyOn f F atTop H) (k : HField) {a : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => Θ (dl (a n) (chg 2 hWin (f n) k))) atTop (𝓝 (Θ (dl b (chg 2 hWin F k)))) := by
  -- positive from some place on
  have hpos : ∀ᶠ n in atTop, 0 < a n := ha.eventually (lt_mem_nhds hb)
  let a' : ℕ → ℝ := fun n => if 0 < a n then a n else b
  have a0 : ∀ n, 0 < a' n := fun n => by show 0 < ite _ _ _; split_ifs with h; exacts [h, hb]
  have ea : a' =ᶠ[atTop] a := hpos.mono fun n hn => ite_eq_left hn
  have h1 := T.chart (fun n => (hf n).comp (conf_mul_half (a0 n))) (hF.comp (conf_mul_half hb))
    (tlu_comp hF.diff.continuousOn (continuous_const.mul continuous_id).continuousOn (conf_mul_half hb).maps h (tlu_mul (ha.congr' ea.symm))) k
  have e : ∀ {ψ : ℂ → ℂ} {c : ℝ}, Conf ψ hWin hWin → 0 < c → chg 2 hWin (ψ ∘ mulChart (c : ℂ)) k = CriticalFK.P435.dl c (chg 2 hWin ψ k) := fun hψ hc =>
    (chg_comp 2 hψ (conf_mul_half hc) k).symm
  rw [← e hF hb]
  refine h1.congr' (ea.mono fun n hn => ?_)
  rw [e (hf n) (a0 n), hn]

/-! ## The readings by area -/

/-- **The reading by area converges.** -/
theorem wr_tendsto {Θ : HField → ℝ≥0∞} (T : Ct Θ) (hf : ∀ n, Conf (f n) hWin hWin) (hF : Conf F hWin hWin)
    (h : TendstoLocallyUniformlyOn f F atTop H) {k : HField} (A : Af k) (ho : ∀ᵐ z ∂ar k, z ∉ F '' H → ∀ᶠ n in atTop, z ∉ f n '' H) :
    Tendsto (fun n => wr Θ (chg 2 hWin (f n) k)) atTop (𝓝 (wr Θ (chg 2 hWin F k))) := by
  have hi : ∀ {ψ : ℂ → ℂ}, Conf ψ hWin hWin → P87.Inj H H ψ (src ψ) := fun hψ => P87.source_inj hψ
  have e : ∀ {ψ : ℂ → ℂ}, Conf ψ hWin hWin → wr Θ (chg 2 hWin ψ k) = ∫⁻ z, (ψ '' H).indicator (fun z => Θ (dp ‖src ψ z‖ (chg 2 hWin ψ k))) z ∂ar k :=
    fun {ψ} hψ => by
      rw [A.wr_chart hψ T.meas, lintegral_indicator (hi hψ).openI.measurableSet]
      refine setLIntegral_congr_fun (hi hψ).openI.measurableSet ?_
      rintro _ ⟨w, hw, rfl⟩
      show Θ (dl _ _) = Θ (dp _ _)
      rw [(hi hψ).left w hw, dp_eq (norm_pos_of hw)]
  rw [e hF, funext fun n => e (hf n)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => ae_of_all _ fun z => ?_) ?_ ?_
  · exact ind_cont (hi (hf n)).openI.measurableSet (hi (hf n)).contI.norm ((T.meas.comp (measurable_dp1 (chg 2 hWin (f n) k))))
  · exact indicator_le' (fun _ _ => T.le _) (fun _ _ => zero_le) z
  · rw [lintegral_const, one_mul]; exact measure_ne_top _ _
  · filter_upwards [ho] with z hz
    by_cases hm : z ∈ F '' H
    · obtain ⟨w, hw, rfl⟩ := id hm
      obtain ⟨h1, h2⟩ := src_tendsto hf hF h hw (z := fun _ => F w) tendsto_const_nhds
      rw [indicator_of_mem hm, (hi hF).left w hw, dp_eq (norm_pos_of hw)]
      have h3 := T.dl hf hF h k (norm_pos_of hw) h2.norm
      refine h3.congr' ?_
      filter_upwards [h1, h2.norm.eventually (lt_mem_nhds (norm_pos_of hw))] with n n1 n2
      rw [indicator_of_mem n1, dp_eq n2]
    · rw [indicator_of_notMem hm]
      exact tendsto_const_nhds.congr' ((hz hm).mono fun n hn => (indicator_of_notMem hn _).symm)

end CriticalFK.P435
