import CriticalFK.P110Avg
import CriticalFK.S05DefsTransfer

/-! P110: the transverse average of the lateral field plus a continuous function of the horizontal coordinate is this
function, at all places at the same time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real ContDiff
namespace CriticalFK.P110
open CriticalFK.S04 Lib.N76_1Fin Lib.N76_1CirclePatch Lib.N76_1CircleRead

theorem seg_ball {u s c r : ℝ} (hs : s ∈ Icc c (π - c)) (hr : r < c) :
    Metric.closedBall (pp u s) r ⊆ points quantumStrip := fun w hw => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h := abs_le.1 ((Complex.abs_im_le_norm _).trans hw)
  rw [Complex.sub_im, pp_im] at h
  exact S06O2.mem_strip.2 ⟨by linarith [hs.1, h.1], by linarith [hs.2, h.2]⟩

theorem avg_lat {Y : HField} {a : ℕ → C(ℝ, ℝ)} (hY : S03F3.CosSeries a Y) {R : ℝ} {A : ℕ → ℝ}
    (hAs : Summable fun n => A n / ((n : ℝ) + 1)) (hA0 : ∀ n, 0 ≤ A n)
    (hAb : ∀ n, ∀ x ∈ Icc (-R) R, |a n x| ≤ A n) (hG : CircleGood (S03F1.comp quantumStrip Complex.exp Y))
    (hB : Bnd (S03F1.comp quantumStrip Complex.exp Y)) {u c : ℝ} (hc0 : 0 < c) (hc : c < π / 2) (hu : |u| + c ≤ R) :
    |∫ s in Ioo c (π - c), quantumCircle (S03F1.comp quantumStrip Complex.exp Y) (pp u s) (c / 2)| ≤
      ∑' n : ℕ, A n * min (2 / ((n : ℝ) + 1)) (2 * c) := by
  set L := S03F1.comp quantumStrip Complex.exp Y
  have hr : 0 < c / 2 := half_pos hc0
  have hK : IsCompact (pp u '' Icc c (π - c)) := isCompact_Icc.image (pp_cont u)
  obtain ⟨C, hC⟩ := hB _ (c / 2) hK hr (by rintro _ ⟨s, hs, rfl⟩; exact seg_ball hs (by linarith))
  have hSf : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo c (π - c))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hsum : Summable fun n : ℕ => A n * min (2 / ((n : ℝ) + 1)) (2 * c) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hA0 n) (le_min (by positivity) (by positivity)))
      (fun n => ?_) (hAs.mul_left 2)
    calc _ ≤ A n * (2 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (hA0 n)
      _ = _ := by ring
  have main : ∀ᶠ j : ℕ in atTop,
      AEStronglyMeasurable (fun s => L (circleTest (U := quantumStrip) (pp u s) (c / 2) j))
        (volume.restrict (Ioo c (π - c))) ∧
      |∫ s in Ioo c (π - c), L (circleTest (U := quantumStrip) (pp u s) (c / 2) j)| ≤
        ∑' n : ℕ, A n * min (2 / ((n : ℝ) + 1)) (2 * c) := by
    filter_upwards [small_scale (show 0 < c / 4 by positivity)] with j hj
    have ht : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    set K : ℂ → ℝ := circleKernel ((j : ℝ) + 1)⁻¹ (0, c / 2)
    have hK0 : ∀ w, 3 * c / 4 < ‖w‖ → K w = 0 := fun w hw => by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := circleKernel_support ht (0, c / 2) h
      rw [mem_closedBall_zero_iff, abs_of_pos hr] at this
      linarith
    obtain ⟨Φ, h1, h2, h3⟩ := fubini_col (K := K) (circleKernel_smooth ht _) (ρ := 3 * c / 4) (by positivity)
      (by linarith) hc hK0 u (fun s => circleTest (U := quantumStrip) (pp u s) (c / 2) j) (fun s hs z => by
        rw [circleTest_apply hr (seg_ball (Ioo_subset_Icc_self hs) (by linarith)),
          Lib.N76_1CircleCovariance.circleKernel_translate]) L
    refine ⟨h3, ?_⟩
    rw [← h2, ← Real.norm_eq_abs]
    refine ((S03F3.expChart_half fun z hz => S06O2.mem_strip.1 hz).2 hY Φ).norm_le_of_bounded hsum.hasSum fun n => ?_
    simp_rw [h1]
    rw [Real.norm_eq_abs]
    refine mode_col (circleKernel_smooth ht _).continuous (circleKernel_nonneg ht _) (integral_circleKernel ht 0 _)
      (ρ := 3 * c / 4) (by positivity) (by linarith) hc hK0 u (a n).continuous (fun x hx => hAb n x ?_) n
    have h4 := abs_le.1 hx
    have h5 := neg_abs_le u
    have h6 := le_abs_self u
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hlim : Tendsto (fun j : ℕ => ∫ s in Ioo c (π - c), L (circleTest (U := quantumStrip) (pp u s) (c / 2) j)) atTop
      (𝓝 (∫ s in Ioo c (π - c), quantumCircle L (pp u s) (c / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (main.mono fun j h => h.1) ?_
      (integrable_const C) ?_
    · filter_upwards [hC] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact hj _ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hG.1 _ _ ⟨hr, seg_ball (Ioo_subset_Icc_self hs) (by linarith)⟩
  exact le_of_tendsto hlim.abs (main.mono fun j h => h.2)

theorem small_sum {A : ℕ → ℝ} (hAs : Summable fun n => A n / ((n : ℝ) + 1)) (hA0 : ∀ n, 0 ≤ A n) :
    Tendsto (fun m : ℕ => ∑' n : ℕ, A n * min (2 / ((n : ℝ) + 1)) (2 * (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← tsum_zero (α := ℝ) (β := ℕ)]
  refine tendsto_tsum_of_dominated_convergence (hAs.mul_left 2) (fun n => ?_) (Eventually.of_forall fun m n => ?_)
  · have h1 : Tendsto (fun m : ℕ => A n * (2 * (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using (h0.const_mul 2).const_mul (A n)
    refine squeeze_zero (fun m => mul_nonneg (hA0 n) (le_min (by positivity) (by positivity))) (fun m => ?_) h1
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hA0 n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA0 n) (le_min (by positivity) (by positivity)))]
    calc _ ≤ A n * (2 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (hA0 n)
      _ = _ := by ring

theorem circle_add {U : Window} {h : Fld U} (H : CircleGood h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {z : ℂ}
    {r : ℝ} (hz : (z, r) ∈ circleDomain U) :
    quantumCircle (h + regular U u) z r = quantumCircle h z r + Real.circleAverage u z r := by
  have h1 : RawTo (h + regular U u) fun p => quantumCircle h p.1 p.2 + Real.circleAverage u p.1 p.2 := by
    refine ⟨H.2.add (avg_cont hu), fun z r hz => ?_⟩
    obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
    have ht := tendsto_average hu hz.1 hrρ hρ
    convert (H.1 z r hz).add ht using 1
    funext n
    rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hu)]
  exact h1.quantum hz

/-- What is needed of a sample of the lateral field. -/
def LatGood (Y : HField) : Prop := (∃ a, S03F3.CosSeries a Y ∧ S22G8.Bounded a) ∧
  CircleGood (S03F1.comp quantumStrip Complex.exp Y) ∧ Bnd (S03F1.comp quantumStrip Complex.exp Y)

theorem ae_latGood : ∀ᵐ Y ∂gaussField hWin latH, LatGood Y := by
  obtain ⟨Ψ, mΨ, hl, hs⟩ := S03F3.modes_half
  have hb : ∀ᵐ Y ∂gaussField hWin latH, S22G8.Bounded (Ψ Y) :=
    ae_of_ae_map mΨ.aemeasurable (by rw [hl]; exact S22G8.ae_bounded)
  filter_upwards [hs, hb, lat_circleGood, lat_bnd] with Y h1 h2 h3 h4
  exact ⟨⟨_, h1, h2⟩, h3, h4⟩

/-- **The transverse average of a good field.** -/
theorem transverse_eq {Y : HField} (hY : LatGood Y) {X : ℝ → ℝ} (hX : Continuous X) (u : ℝ) :
    S05.transverseAverage (S03F1.comp quantumStrip Complex.exp Y + regular quantumStrip fun z => X z.re) u = X u := by
  obtain ⟨⟨a, hs, hb⟩, hG, hB⟩ := hY
  set L := S03F1.comp quantumStrip Complex.exp Y with hL
  have hXc : Continuous fun z : ℂ => X z.re := hX.comp Complex.continuous_re
  obtain ⟨A, hA0, hAs, hAb⟩ := hb (⌈|u|⌉₊ + 1)
  let m : ℝ → ℝ := fun r => Real.circleAverage (fun z : ℂ => X z.re) (u : ℂ) r
  have hm : Continuous m := by
    show Continuous fun r => Real.circleAverage (fun z : ℂ => X z.re) (u : ℂ) r
    fun_prop
  have hm0 : m 0 = X u := by simp [m]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let I : ℕ → ℝ := fun n => ∫ s in Ioo (c n) (π - c n), quantumCircle L (pp u s) (c n / 2)
  have hI : Tendsto I atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small_sum hAs hA0)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc0 : 0 < c n := by positivity
    have hc1 : c n ≤ 1 / 2 := by
      show 1 / ((n : ℝ) + 1) ≤ 1 / 2
      exact one_div_le_one_div_of_le two_pos (by linarith)
    refine avg_lat (R := ((⌈|u|⌉₊ + 1 : ℕ) : ℝ)) hs hAs hA0 hAb hG hB hc0 (by linarith [Real.pi_gt_three]) ?_
    push_cast
    linarith [Nat.le_ceil |u|]
  have hterm : ∀ n : ℕ, 1 ≤ n → (π)⁻¹ * ∫ s in Ioo (1 / ((n : ℝ) + 1)) (π - 1 / ((n : ℝ) + 1)),
      quantumCircle (L + regular quantumStrip fun z => X z.re) ((u : ℂ) + (s : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1))) =
        π⁻¹ * (I n + (π - 2 * c n) * m (c n / 2)) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc0 : 0 < c n := by positivity
    have hc1 : c n ≤ 1 / 2 := by
      show 1 / ((n : ℝ) + 1) ≤ 1 / 2
      exact one_div_le_one_div_of_le two_pos (by linarith)
    have e1 : 1 / (2 * ((n : ℝ) + 1)) = c n / 2 := by simp only [c]; field_simp
    have hd : ∀ s ∈ Icc (c n) (π - c n), (pp u s, c n / 2) ∈ circleDomain quantumStrip := fun s hs =>
      ⟨half_pos hc0, seg_ball hs (half_lt_self hc0)⟩
    congr 1
    rw [e1]
    have h1 : ∫ s in Ioo (c n) (π - c n), quantumCircle (L + regular quantumStrip fun z => X z.re) (pp u s) (c n / 2) =
        ∫ s in Ioo (c n) (π - c n), (quantumCircle L (pp u s) (c n / 2) + m (c n / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [circle_add hG hXc.continuousOn (hd s (Ioo_subset_Icc_self hs))]
      congr 1
      simp only [m]
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [circleMap]
    have hi : IntegrableOn (fun s => quantumCircle L (pp u s) (c n / 2)) (Ioo (c n) (π - c n)) := by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
      exact hG.2.comp (f := fun s : ℝ => (pp u s, c n / 2)) ((pp_cont u).prodMk continuous_const).continuousOn hd
    refine h1.trans ?_
    rw [integral_add hi (integrable_const _), integral_const]
    simp only [I]
    congr 1
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith [Real.pi_gt_three]), smul_eq_mul]
    ring
  unfold S05.transverseAverage
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun n : ℕ => π⁻¹ * (I n + (π - 2 * c n) * m (c n / 2))) atTop
      (𝓝 (π⁻¹ * (0 + (π - 2 * 0) * m (0 / 2)))) := by
    refine (hI.add (((h0.const_mul 2).const_sub π).mul ((hm.tendsto _).comp (h0.div_const 2)))).const_mul _
  have e : π⁻¹ * (0 + (π - 2 * 0) * m (0 / 2)) = X u := by
    rw [zero_div, hm0]; field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hterm n hn).symm

end CriticalFK.P110
