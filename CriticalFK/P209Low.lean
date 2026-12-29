import CriticalFK.P209Cover
import CriticalFK.P209Bumps

/-! P209: tests of mass one with small variance near a boundary point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P209

/-- The constant of the variance bound. -/
def lowK : ℝ := (8 * Real.pi * 256) ^ 2 * (2 * Real.pi) ^ 2

theorem lowK_pos : 0 < lowK := by unfold lowK; positivity

/-- If an open set `N` meets every circle of radius in `(a, b)` around `z`, the family has a test
of mass one supported in `N`, of variance at most `lowK / log (b / a)` for every domain whose
complement meets these circles. -/
theorem exists_low {N : Set ℂ} (hN : IsOpen N) {z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hhit : ∀ s ∈ Ioo a b, ∃ w ∈ N, ‖w - z‖ = s) :
    ∃ l, mass (fam l) = 1 ∧ tsupport (fam l : ℂ → ℝ) ⊆ N ∧
      ∀ Ω : Window, ZBAdmissible Ω → tsupport (fam l : ℂ → ℝ) ⊆ points Ω →
        (∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, w ∉ points Ω) →
          greenCov (points Ω) (fam l) (fam l) ≤ lowK / Real.log (b / a) := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  choose! w hwN hws using hhit
  have hball : ∀ s ∈ Ioo a b, ∃ δ > 0, ball (w s) δ ⊆ N := fun s hs =>
    Metric.isOpen_iff.1 hN _ (hwN s hs)
  choose! δ hδ hδN using hball
  obtain ⟨F, r, hF, hdis, hsum⟩ := exists_intervals ha hab δ hδ
  have hrat : ∀ s ∈ F, ∃ p : BumpData, ‖p.w - w s‖ < r s / 8 ∧ r s / 2 < p.ρ ∧ p.ρ < 3 * r s / 4 ∧
      1 / (2 * (r s * s)) < p.c ∧ p.c < 1 / (r s * s) := fun s hs => by
    obtain ⟨h1, h2, -⟩ := hF s hs
    have hs0 : 0 < s := ha.trans h1.1
    obtain ⟨q, hq⟩ := exists_rat_near (w s) (show 0 < r s / 8 by positivity)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r s / 2 < 3 * r s / 4 by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show 1 / (2 * (r s * s)) < 1 / (r s * s) from
      one_div_lt_one_div_of_lt (by positivity) (by linarith [mul_pos h2 hs0]))
    exact ⟨(q, ρ, c), hq, hρ1, hρ2, hc1, hc2⟩
  choose! p hpw hpρ1 hpρ2 hpc1 hpc2 using hrat
  let l := F.toList.map p
  have hpos : ∀ s ∈ F, 0 < s ∧ 0 < r s ∧ 0 < (p s).ρ ∧ 0 < (p s).c := fun s hs => by
    obtain ⟨h1, h2, -⟩ := hF s hs
    have hs0 : 0 < s := ha.trans h1.1
    exact ⟨hs0, h2, (half_pos h2).trans (hpρ1 s hs), lt_trans (by positivity) (hpc1 s hs)⟩
  have hbsub : ∀ s ∈ F, closedBall (p s).w (p s).ρ ⊆ ball (w s) (r s) := fun s hs u hu => by
    have h1 := dist_triangle u (p s).w (w s)
    have h2 : dist (p s).w (w s) < r s / 8 := by rw [dist_eq_norm]; exact hpw s hs
    have h3 := hpρ2 s hs
    have h4 := (hpos s hs).2.1
    rw [mem_closedBall] at hu
    rw [mem_ball]; linarith
  -- the mass
  have hM : Real.log (b / a) / 256 ≤ mass (rawSum l) := by
    rw [mass_sum]
    have h1 : ∀ s ∈ F, 1 / 16 * (r s / s) ≤ (p s).c * mass (bt (p s).w (p s).ρ) := fun s hs => by
      obtain ⟨h0, h2, h3, h4⟩ := hpos s hs
      have h5 : (r s) ^ 2 / 8 ≤ mass (bt (p s).w (p s).ρ) := by
        refine le_trans ?_ (mass_bt h3)
        have := pow_le_pow_left₀ (by positivity) (hpρ1 s hs).le 2
        nlinarith
      calc 1 / 16 * (r s / s) = 1 / (2 * (r s * s)) * ((r s) ^ 2 / 8) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul (hpc1 s hs).le h5 (by positivity) h4.le
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at h2
    linarith [div_pos hL (by norm_num : (0 : ℝ) < 256)]
  have hM0 : 0 < mass (rawSum l) := lt_of_lt_of_le (by positivity) hM
  have hnn : ∀ u, 0 ≤ rawSum l u := fun u => by
    rw [sum_toList_apply]
    exact Finset.sum_nonneg fun s hs => mul_nonneg (hpos s hs).2.2.2.le (bt_nonneg _ _ _)
  have hle : ∀ u, rawSum l u ≤ ∑ s ∈ F, (ball (w s) (r s)).indicator (fun _ => 1 / (r s * s)) u :=
    fun u => by
      rw [sum_toList_apply]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨h0, h2, h3, h4⟩ := hpos s hs
      have h5 := bt_le (w := (p s).w) h3 u
      by_cases hu : u ∈ ball (p s).w (p s).ρ
      · rw [indicator_of_mem hu] at h5
        rw [indicator_of_mem (hbsub s hs (ball_subset_closedBall hu))]
        calc _ ≤ (p s).c * 1 := mul_le_mul_of_nonneg_left h5 h4.le
          _ ≤ _ := by rw [mul_one]; exact (hpc2 s hs).le
      · rw [indicator_of_notMem hu] at h5
        have h6 : bt (p s).w (p s).ρ u = 0 := le_antisymm h5 (bt_nonneg _ _ _)
        rw [h6, mul_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
  -- the support
  have hsupp : tsupport (rawSum l : ℂ → ℝ) ⊆ ⋃ s ∈ F, closedBall (p s).w (p s).ρ := by
    refine closure_minimal (fun u hu => ?_)
      (F.finite_toSet.isClosed_biUnion fun s _ => isClosed_closedBall)
    by_contra hn
    refine hu ?_
    rw [sum_toList_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h1 : u ∉ closedBall (p s).w (p s).ρ := fun h => hn (mem_iUnion₂.2 ⟨s, hs, h⟩)
    rw [← tsupport_bt (hpos s hs).2.2.1] at h1
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
  have hsuppf : tsupport (fam l : ℂ → ℝ) ⊆ tsupport (rawSum l : ℂ → ℝ) :=
    tsupport_smul_subset_right (fun _ : ℂ => (mass (rawSum l))⁻¹) (rawSum l : ℂ → ℝ)
  have hsuppN : tsupport (fam l : ℂ → ℝ) ⊆ N := fun u hu => by
    obtain ⟨s, hs, hu⟩ := mem_iUnion₂.1 (hsupp (hsuppf hu))
    obtain ⟨h1, -, h3, -⟩ := hF s hs
    exact hδN s h1 (ball_subset_ball h3.le (hbsub s hs hu))
  have hann : ∀ s ∈ F, ∀ u ∈ ball (w s) (r s), ‖u - z‖ ∈ Ioo (s - r s) (s + r s) := fun s hs u hu => by
    have h1 := hws s (hF s hs).1
    rw [mem_ball, dist_eq_norm] at hu
    have h2 := abs_norm_sub_norm_le (u - z) (w s - z)
    rw [sub_sub_sub_cancel_right, h1] at h2
    have h3 := abs_lt.1 (h2.trans_lt hu)
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hsuppA : tsupport (fam l : ℂ → ℝ) ⊆ {u | ‖u - z‖ ∈ Ioo a b} := fun u hu => by
    obtain ⟨s, hs, hu⟩ := mem_iUnion₂.1 (hsupp (hsuppf hu))
    obtain ⟨-, -, -, -, h5, h6⟩ := hF s hs
    have := hann s hs u (hbsub s hs hu)
    exact ⟨h5.trans this.1, this.2.trans h6⟩
  -- the radial density
  have hrad : RadialBound (rawSum l) z a b (8 * Real.pi) := fun H hH => by
    have hHz : Measurable fun u : ℂ => H ‖u - z‖ := hH.comp (measurable_id.sub_const z).norm
    have hHi : Measurable fun t : ℝ => H t * ENNReal.ofReal t⁻¹ :=
      hH.mul (ENNReal.measurable_ofReal.comp measurable_inv)
    calc ∫⁻ u, ENNReal.ofReal |rawSum l u| * H ‖u - z‖
        ≤ ∫⁻ u, ∑ s ∈ F, ENNReal.ofReal (1 / (r s * s)) *
            (ball (w s) (r s)).indicator (fun u => H ‖u - z‖) u := by
          refine lintegral_mono fun u => ?_
          rw [abs_of_nonneg (hnn u)]
          refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hle u)) _).trans ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun s hs => indicator_nonneg (fun _ _ => by
            obtain ⟨h0, h2, -⟩ := hpos s hs; positivity) _, Finset.sum_mul]
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hu : u ∈ ball (w s) (r s)
          · rw [indicator_of_mem hu, indicator_of_mem hu]
          · rw [indicator_of_notMem hu, indicator_of_notMem hu]; simp
      _ = ∑ s ∈ F, ENNReal.ofReal (1 / (r s * s)) * ∫⁻ u in ball (w s) (r s), H ‖u - z‖ := by
          have hm : ∀ s ∈ F, Measurable fun u : ℂ => ENNReal.ofReal (1 / (r s * s)) *
              (ball (w s) (r s)).indicator (fun u => H ‖u - z‖) u := fun s _ =>
            measurable_const.mul (hHz.indicator measurableSet_ball)
          rw [lintegral_finset_sum _ hm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [lintegral_const_mul _ (hHz.indicator measurableSet_ball),
            lintegral_indicator measurableSet_ball]
      _ ≤ ∑ s ∈ F, ENNReal.ofReal (8 * Real.pi) *
            ∫⁻ t in Ioo (s - r s) (s + r s), H t * ENNReal.ofReal t⁻¹ := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨h0, h2, -⟩ := hpos s hs
          obtain ⟨h1, -, -, h4, -⟩ := hF s hs
          have h5 := push_ball (z := z) (w₀ := w s) (ρ := r s) (by rw [hws s h1]; exact h0)
            (by rw [hws s h1]; exact h4) hH
          rw [hws s h1] at h5
          refine (mul_le_mul_right h5 _).trans ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← lintegral_const_mul _ hH, ← lintegral_const_mul _ hHi]
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          have ht0 : 0 < t := by linarith [ht.1]
          rw [mul_comm (H t), ← mul_assoc (ENNReal.ofReal (8 * Real.pi)),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * Real.pi)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h6 : t ≤ 2 * s := by linarith [ht.2]
          calc 1 / (r s * s) * (4 * Real.pi * r s) = 4 * Real.pi / s := by field_simp
            _ ≤ 8 * Real.pi / t := by
              rw [div_le_div_iff₀ h0 ht0]; nlinarith [Real.pi_pos]
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdis fun _ _ => measurableSet_Ioo]
          refine mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun s hs => ?_)) _
          obtain ⟨-, -, -, -, h5, h6⟩ := hF s hs
          exact Ioo_subset_Ioo h5.le h6.le
  set M := mass (rawSum l) with hMdef
  have hradf : RadialBound (fam l) z a b (8 * Real.pi / M) := fun H hH => by
    have e : ∀ u, ENNReal.ofReal |fam l u| * H ‖u - z‖ =
        ENNReal.ofReal M⁻¹ * (ENNReal.ofReal |rawSum l u| * H ‖u - z‖) := fun u => by
      rw [show fam l u = M⁻¹ * rawSum l u from rfl, abs_mul, abs_of_pos (inv_pos.2 hM0),
        ENNReal.ofReal_mul (inv_pos.2 hM0).le, mul_assoc]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hrad H hH) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hM0).le]
    congr 2; ring
  refine ⟨l, mass_fam hM0, hsuppN, fun Ω hΩ hsΩ hcross => ?_⟩
  let φ : TestOn Ω := ⟨fam l, (fam l).contDiff, (fam l).hasCompactSupport, hsΩ⟩
  have h1 : greenCov (points Ω) (fam l) (fam l) ≤
      (8 * Real.pi / M) ^ 2 * (2 * Real.pi) ^ 2 * Real.log (b / a) :=
    cov_le_of_radial hΩ φ ha hab (by positivity) hradf hsuppA hcross
  refine h1.trans ?_
  have h2 : 8 * Real.pi / M ≤ 8 * Real.pi * 256 / Real.log (b / a) := by
    rw [div_le_div_iff₀ hM0 hL]
    have : Real.log (b / a) ≤ 256 * M := by linarith
    nlinarith [Real.pi_pos]
  calc _ ≤ (8 * Real.pi * 256 / Real.log (b / a)) ^ 2 * (2 * Real.pi) ^ 2 * Real.log (b / a) := by
        gcongr
    _ = _ := by unfold lowK; field_simp

end CriticalFK.P209
