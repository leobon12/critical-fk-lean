import CriticalFK.P1195Prof
import CriticalFK.P1195Center
import CriticalFK.P1195Change
import CriticalFK.P205Mean
import CriticalFK.P1169Trace
import CriticalFK.P1085Extension

/-! P1195: smooth profiles are enough; tests of the plane with a given smooth profile; the
sleeves are such tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ContDiff ENNReal
namespace CriticalFK.P1195
open S10 P205 P1194

/-- Averages against all profiles tend to zero, if they do so for smooth profiles. -/
theorem profZero_of_smooth {u : ℂ → ℝ} {K r : ℝ} (hr : r < 1)
    (hu : AEStronglyMeasurable u (volume.restrict {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}))
    (hK : ∀ z, |u z| ≤ K)
    (h : ∀ H, Shape H → ContDiff ℝ ∞ H →
      Tendsto (fun k => ∫ z in ball (0 : ℂ) 1, pr H k z * u z) atTop (𝓝 0)) : ProfZero u := by
  intro H hH
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  obtain ⟨a, b, M, ha, hb, hM, hs, hB⟩ := hH.bounds
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set e : ℝ := ε / (2 * ((K + 1) * (b + 1) * (2 * Real.pi))) with he
  have hpi := Real.pi_pos
  have he0 : 0 < e := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (hH.comp.uniformContinuous_of_continuous hH.cont) e he0
  set η : ℝ := min δ (min (a / 2) 1) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min (by positivity) one_pos)
  obtain ⟨G, hG, hd⟩ := hH.cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hη0
  have hclose (x : ℝ × ℂ) : |H x - G x| ≤ e := by
    have := hd x e fun y hy => (hδ' ((mem_ball.1 hy).trans_le (min_le_left _ _))).le
    rwa [dist_comm, Real.dist_eq] at this
  have hsupp (x : ℝ × ℂ) (hx : G x ≠ 0) : ∃ y ∈ tsupport H, dist y x < η := by
    by_contra hn
    push Not at hn
    have h0 : ∀ y ∈ ball x η, H y = 0 := fun y hy => by
      by_contra h1
      exact (hn y (subset_tsupport H h1)).not_gt (mem_ball.1 hy)
    have h1 := hd x 0 fun y hy => by rw [h0 y hy, h0 x (mem_ball_self hη0), dist_self]
    rw [h0 x (mem_ball_self hη0), dist_zero_right] at h1
    exact hx (norm_le_zero_iff.1 h1)
  have hdep (x : ℝ × ℂ) (hx : G x ≠ 0) : a / 2 ≤ x.1 ∧ x.1 ≤ b + 1 := by
    obtain ⟨y, hy, hyx⟩ := hsupp x hx
    have hcl : IsClosed {x : ℝ × ℂ | a ≤ x.1 ∧ x.1 ≤ b} :=
      (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)
    have h1 : a ≤ y.1 ∧ y.1 ≤ b := closure_minimal (fun z hz => hs z hz) hcl hy
    have h2 : |y.1 - x.1| < η := ((le_max_left _ _).trans_lt (by rwa [Prod.dist_eq] at hyx))
    have h3 := abs_lt.1 h2
    have h4 : η ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  have hGs : Shape G := by
    refine ⟨hG.continuous, ?_, fun x hx => ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (hH.comp.isCompact.cthickening (r := η)) fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := hsupp x hx
      exact mem_cthickening_of_dist_le x y _ _ hy (by rw [dist_comm]; exact hyx.le)
    · have hcl : IsClosed {x : ℝ × ℂ | a / 2 ≤ x.1} := isClosed_le continuous_const continuous_fst
      exact lt_of_lt_of_le (by positivity) (closure_minimal (fun z hz => (hdep z hz).1) hcl hx)
  have h1 := Metric.tendsto_nhds.1 (h G hGs hG) (ε / 2) (by positivity)
  filter_upwards [h1, pr_integrable hH hr hu hK, pr_integrable hGs hr hu hK,
    rim_total (b := b + 1) (K := e * K) (by positivity) (by positivity)] with k k1 k2 k3 k4
  rw [Real.dist_eq, sub_zero] at k1 ⊢
  have h5 := k4 (fun z => (H (depth k z, z) - G (depth k z, z)) * u z) (fun z _ => by
    rw [abs_mul]; exact mul_le_mul (hclose _) (hK z) (abs_nonneg _) he0.le) (fun z _ hz => by
      by_contra hn
      have e1 : H (depth k z, z) = 0 := by_contra fun h => hn ((hs _ h).2.trans (by linarith))
      have e2 : G (depth k z, z) = 0 := by_contra fun h => hn (hdep _ h).2
      exact hz (by rw [e1, e2, sub_zero, zero_mul]))
  have h6 : ∫ z in ball (0 : ℂ) 1, (sleeveWidth k)⁻¹ * ((H (depth k z, z) - G (depth k z, z)) * u z) =
      (∫ z in ball (0 : ℂ) 1, pr H k z * u z) - ∫ z in ball (0 : ℂ) 1, pr G k z * u z := by
    rw [← integral_sub k2 k3]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [pr]; ring)
  rw [h6] at h5
  have h7 : e * K * (b + 1) * (2 * Real.pi) ≤ ε / 2 := by
    have : e * ((K + 1) * (b + 1) * (2 * Real.pi)) = ε / 2 := by rw [he]; field_simp
    rw [← this]
    have h8 : K * ((b + 1) * (2 * Real.pi)) ≤ (K + 1) * ((b + 1) * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h8 he0.le]
  have h9 := abs_le.1 (h5.trans h7)
  have h10 := abs_lt.1 k1
  rw [abs_lt]
  constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]

section
variable {U W : Window} (hb : Bornology.IsBounded (points W)) (hcl : closure (points W) ⊆ points U)
  {f : SphereMap} (hf : Extended f disc (outer W))
include hb hcl hf

theorem rim_sub : frontier (outer W) ⊆ onSphere U := by
  rw [frontier_outer hb]
  exact image_mono ((frontier_subset_closure.trans isClosed_closure.closure_eq.subset).trans hcl)

/-- Near the circle the chart is in the window. -/
theorem near_window : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w, ρ < ‖w‖ → ‖w‖ < 1 →
    w ∈ finDisc f ∧ localCoord f w ∈ points U := by
  have hS : IsClosed (onSphere U)ᶜ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen).isClosed_compl
  obtain ⟨ρ, h0, h1, h2⟩ := outer_collar hf hS (compl_subset_compl.2 (by
    rw [closure_sphere hb]; exact image_mono hcl))
  refine ⟨ρ, h0, h1, fun w h3 h4 => ⟨(h2 w h3 h4).1, ?_⟩⟩
  obtain ⟨z, hz, he⟩ := not_notMem.1 (h2 w h3 h4).2.2
  rwa [← OnePoint.coe_injective he]

/-- **Tests with a given smooth profile.** -/
theorem tests_exist {H : ℝ × ℂ → ℝ} (hH : Shape H) (hHs : ContDiff ℝ ∞ H) :
    ∃ φ : ℕ → Test U, (∀ᶠ k in atTop, ∀ y, φ k y =
      if pt y ∈ outer W then pr H k (coord f y) * ‖deriv (coord f) y‖ ^ 2 else 0) ∧
      ∀ᶠ k in atTop, ∀ v : ℂ → ℝ, ∫ y, v y * φ k y =
        ∫ z in ball (0 : ℂ) 1, pr H k z * v (localCoord f z) := by
  obtain ⟨a, b, M, ha, hb0, hM, hs, hB⟩ := hH.bounds
  obtain ⟨ρ, h0, h1, h2⟩ := near_window hb hcl hf
  let N : Window := ⟨flat (outer W), flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points N) := coord_diff hf
  have hi : InjOn (coord f) (points N) := coord_inj hf
  have key : ∀ᶠ k in atTop, ⇑(asTest U (Lib.N79_1Cmn.pull N (coord f) (pr H k))) =
      Lib.N79_1Cmn.pull N (coord f) (pr H k) ∧ ∀ w ∉ coord f '' points N, pr H k w = 0 := by
    filter_upwards [deep (b := b) h1] with k hk
    have hw := width_pos k
    set S : Set ℂ := {z | a ≤ depth k z ∧ depth k z ≤ b} with hS
    have hSb : ∀ z ∈ S, ρ < ‖z‖ ∧ ‖z‖ < 1 := fun z hz => by
      refine ⟨hk z hz.2, ?_⟩
      have h3 : 0 < depth k z := ha.trans_le hz.1
      have h4 : 0 < 1 - ‖z‖ ^ 2 := (div_pos_iff_of_pos_right hw).1 h3
      nlinarith [norm_nonneg z]
    have hdc := (depth_smooth k).continuous
    have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
      (isBounded_ball.subset fun z hz => mem_ball_zero_iff.2 (hSb z hz).2)
    have hS0 : ∀ w ∉ S, pr H k w = 0 := fun w hw => by
      have : H (depth k w, w) = 0 := by_contra fun h => hw (hs _ h)
      rw [pr, this, mul_zero]
    have hSN : S ⊆ coord f '' points N := by
      show _ ⊆ coord f '' flat (outer W)
      rw [coord_image hf]; exact fun w hw => (h2 w (hSb w hw).1 (hSb w hw).2).1
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (pr H k) :=
      contDiff_const.mul (hHs.comp ((depth_smooth k).prodMk contDiff_id))
    obtain ⟨t1, t2, t3⟩ := Lib.N79_1Cmn.pull_test hd hi hsm hSc hS0 hSN
    refine ⟨IGBlueprint.QMarkov.asTest_coe t1 t2 (t3.trans ?_), fun w hw => hS0 w fun h => hw (hSN h)⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h3, h4⟩ := h2 w (hSb w hw).1 (hSb w hw).2
    have h5 : Lib.N79_1Cmn.back N (coord f) w = localCoord f w := by
      conv_lhs => rw [← coord_local hf h3]
      exact Lib.N79_1Cmn.back_chart hi (local_mem hf h3)
    rw [h5]; exact h4
  refine ⟨fun k => asTest U (Lib.N79_1Cmn.pull N (coord f) (pr H k)), ?_, ?_⟩
  · filter_upwards [key] with k hk y
    rw [hk.1]
    unfold Lib.N79_1Cmn.pull
    by_cases hy : pt y ∈ outer W
    · rw [indicator_of_mem (show y ∈ points N from hy), ite_eq_left hy]
    · rw [indicator_of_notMem (show y ∉ points N from hy), ite_eq_right hy]
  · filter_upwards [key] with k hk v
    rw [hk.1, Lib.N79_1Cmn.integral_pull hd hi v _ hk.2, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    by_cases hw : w ∈ coord f '' points N
    · obtain ⟨y, hy, rfl⟩ := hw
      rw [Lib.N79_1Cmn.back_chart hi hy, indicator_of_mem (mem_ball_zero_iff.2 (coord_spec hf hy).1),
        local_coord hf hy, mul_comm]
    · rw [hk.2 w hw, mul_zero]
      symm
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [hk.2 w hw, zero_mul]

end

/-- **All sleeves are such tests.** -/
theorem centered_of_prof {U W : Window} (hb : Bornology.IsBounded (points W))
    (hcl : closure (points W) ⊆ points U) {h : Fld U} {m : ℂ → ℝ} (hP : ProfCentered h m W) :
    Centered h m (outer W) := by
  intro f hf hi θ ψ hψ
  obtain ⟨H, hH, hHs, he⟩ := sleeve_shape θ hψ
  refine hP f hf hi H hH hHs (fun n => transportedSleeve U f θ n ψ) ?_
  filter_upwards [P1169.sleeve_coe hf U (rim_sub hb hcl hf) θ hψ,
    P1085.transportedSleeve_formula hf θ hψ] with n h1 h2 y
  rw [h1, h2]
  simp only [image_disc hf]
  split_ifs with hy
  · rw [he n _ (coord_spec hf hy).1]
  · rfl

/-- The mean may be changed on a null set of the window. -/
theorem ProfCentered.congr {U W : Window} {h : Fld U} {m m' : ℂ → ℝ} (hP : ProfCentered h m W)
    (he : ∀ᵐ z, z ∈ points U → m z = m' z) : ProfCentered h m' W := by
  intro f hf hi H hH hHs φ hφ
  refine (hP f hf hi H hH hHs φ hφ).congr fun k => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  by_cases h1 : z ∈ points U
  · rw [hz h1]
  · have : φ k z = 0 := image_eq_zero_of_notMem_tsupport fun h2 => h1 ((φ k).tsupport_subset h2)
    rw [this, mul_zero, mul_zero]

end CriticalFK.P1195
