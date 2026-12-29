import CriticalFK.P1194Modes

/-! P1194: every field reads the Fourier series of a collar test term by term;
on the event of `P1194Modes` all smooth collar profiles have the limit zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Real ContDiff
namespace CriticalFK.P1194
open S10 P205 P206 P1168

theorem iterated_wave (n : ℕ) : iteratedDeriv n (fun t : ℝ => Complex.exp (t * Complex.I)) =
    fun t : ℝ => Complex.I ^ n * Complex.exp (t * Complex.I) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    rw [(h1.cexp.const_mul (Complex.I ^ n)).deriv]
    ring

theorem wave_bound (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => Complex.exp (t * Complex.I)) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iterated_wave, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem wave_smooth : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- Finitely many derivatives are bounded on the closed disc. -/
theorem bound_on {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F}
    (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ j, ∀ z ∈ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ i u z‖ ≤ M := by
  have h (i : ℕ) : ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ i u z‖ ≤ M :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using h
  refine ⟨∑ i ∈ Finset.range (j + 1), |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi z hz => ?_⟩
  refine (hM i z hz).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The derivatives of the phase grow linearly in the frequency. -/
theorem phase_bound (L k j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ j, ∀ q : Freq,
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ i (fun z => phase q (pos L k z)) z‖ ≤ M * wt q := by
  choose M hM h using fun a : Fin 3 => bound_on (pos_smooth L k a) j
  refine ⟨2 * π * ∑ a, M a, mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hM a),
    fun i hi q z hz => ?_⟩
  have hc (a : Fin 3) : ContDiffAt ℝ i (fun z => pos L k z a) z :=
    (pos_smooth L k a).contDiffAt.of_le (by exact_mod_cast le_top)
  have e0 : (fun z => phase q (pos L k z)) =
      fun z => ∑ a, (2 * π * (q a : ℝ)) • pos L k z a := by
    funext z
    unfold phase
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul]; ring
  have e1 : iteratedFDeriv ℝ i (fun z => phase q (pos L k z)) z =
      ∑ a, (2 * π * (q a : ℝ)) • iteratedFDeriv ℝ i (fun z => pos L k z a) z := by
    rw [e0, iteratedFDeriv_fun_sum_apply fun a _ => (hc a).const_smul _]
    exact Finset.sum_congr rfl fun a _ => iteratedFDeriv_const_smul_apply' (hc a)
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  have h1 : |(q a : ℝ)| ≤ wt q := by linarith [abs_le_wt q a]
  have hw := wt_pos q
  calc _ ≤ 2 * π * wt q * M a := by
        refine mul_le_mul ?_ (h a i hi z hz) (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

theorem mode_growth (L k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Freq) (b : Bool) (z : ℂ),
    ‖iteratedFDeriv ℝ j (modeF L k q b) z‖ ≤ C * wt q ^ j := by
  obtain ⟨M, hM, h1⟩ := phase_bound L k j
  obtain ⟨A, hA, h2⟩ := bound_on (amp_smooth L k) j
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A *
    (((j - i).factorial : ℝ) * 1 * (M + 1) ^ j), by positivity, fun q b z => ?_⟩
  have hw := one_le_wt q
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · let E : ℂ → ℂ := (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ fun z => phase q (pos L k z)
    have hE : ContDiff ℝ ∞ E := wave_smooth.comp (phase_smooth L k q)
    have hpE : ContDiff ℝ ∞ (partL b ∘ E) := (partL b).contDiff.comp hE
    have hD : 1 ≤ (M + 1) * wt q := by nlinarith
    have hE1 (m : ℕ) (hm : m ≤ j) : ‖iteratedFDeriv ℝ m (partL b ∘ E) z‖ ≤
        (m.factorial : ℝ) * 1 * ((M + 1) * wt q) ^ j := by
      refine ((partL b).norm_iteratedFDeriv_comp_left (hE.contDiffAt (x := z))
        (by exact_mod_cast le_top)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (partL_norm b)).trans ?_
      refine (norm_iteratedFDeriv_comp_le (N := ∞) wave_smooth (phase_smooth L k q)
        (by exact_mod_cast le_top) z (C := 1) (D := (M + 1) * wt q)
        (fun i _ => wave_bound i _) fun i hi hi' => ?_).trans ?_
      · refine (h1 i (hi'.trans hm) q z hz).trans ?_
        refine le_trans ?_ (le_self_pow₀ hD (by omega))
        nlinarith
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hm) (by positivity)
    have h3 := norm_iteratedFDeriv_mul_le (N := ∞) (amp_smooth L k) hpE z
      (n := j) (by exact_mod_cast le_top)
    refine h3.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc _ ≤ (j.choose i : ℝ) * A * (((j - i).factorial : ℝ) * 1 * ((M + 1) * wt q) ^ j) := by
          gcongr
          · exact h2 i hi' z hz
          · exact hE1 (j - i) (Nat.sub_le _ _)
      _ = _ := by rw [mul_pow]; ring
  · have h0 : modeF L k q b =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(collar_compact L k).isClosed.isOpen_compl.mem_nhds fun h =>
        hz (ball_subset_closedBall (collar_ball L k h))] with y hy
      exact modeF_off hy q b
    have h1 : iteratedFDeriv ℝ j (modeF L k q b) z = 0 := by
      rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
      simp
    rw [h1, norm_zero]
    positivity

/-- One term of the real series. -/
def term (L k : ℕ) (C : Freq → ℂ) (q : Freq) : Test dWin :=
  (C q).re • modeD L k q false - (C q).im • modeD L k q true

theorem term_apply (L k : ℕ) (C : Freq → ℂ) (q : Freq) (z : ℂ) :
    term L k C q z = amp L k z * (C q * Complex.exp (phase q (pos L k z) * Complex.I)).re := by
  change (C q).re * modeD L k q false z - (C q).im * modeD L k q true z = _
  rw [modeD_coe, modeD_coe, Complex.mul_re]
  simp only [modeF, partL, Bool.false_eq_true, ite_false, ite_true, Complex.reCLM_apply,
    Complex.imCLM_apply]
  ring

theorem term_growth (L k j : ℕ) : ∃ K : ℝ, ∀ (C : Freq → ℂ) (q : Freq) (z : ℂ),
    ‖iteratedFDeriv ℝ j (term L k C q) z‖ ≤ K * (wt q ^ j * ‖C q‖) := by
  obtain ⟨K, hK, h⟩ := mode_growth L k j
  refine ⟨2 * K, fun C q z => ?_⟩
  have hd (b : Bool) : ContDiffAt ℝ j (modeD L k q b) z :=
    (modeD L k q b).contDiff.contDiffAt.of_le (by exact_mod_cast le_top)
  have he : iteratedFDeriv ℝ j (term L k C q) z =
      (C q).re • iteratedFDeriv ℝ j (modeD L k q false) z -
        (C q).im • iteratedFDeriv ℝ j (modeD L k q true) z := by
    rw [← iteratedFDeriv_const_smul_apply (hd false), ← iteratedFDeriv_const_smul_apply (hd true)]
    exact iteratedFDeriv_sub_apply (contDiffAt_const.smul (hd false))
      (contDiffAt_const.smul (hd true))
  rw [he, modeD_coe, modeD_coe]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul (Complex.abs_re_le_norm (C q)) (h q false z) (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (Complex.abs_im_le_norm (C q)) (h q true z) (norm_nonneg _) (norm_nonneg _)
  linarith

theorem pos_box {L k : ℕ} {z : ℂ} (hz : z ∈ collar L k) : pos L k z ∈ box := by
  have hs := side_pos L
  have hn := (mem_ball_zero_iff.1 (collar_ball L k hz)).le
  have hq {x : ℝ} (hx : |x| ≤ 2 * ((L : ℝ) + 1)) : |x / side L| < 1 / 2 := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    refine hx.trans_lt ?_
    unfold side
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have h1 : (1 : ℝ) ≤ 2 * ((L : ℝ) + 1) := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  intro i
  fin_cases i
  · refine hq ?_
    rw [abs_of_nonneg (le_trans (by positivity) hz.1)]
    exact hz.2
  · exact hq ((Complex.abs_re_le_norm z).trans (hn.trans h1))
  · exact hq ((Complex.abs_im_le_norm z).trans (hn.trans h1))

/-- **All smooth profiles at once.** On the event, a profile `H` which lives at depth
between `1/(L+1)` and `L+1` has centred readings which tend to zero. -/
theorem collar_limit {c : ℝ} {g : Fld dWin} (hg : Event c g) {L : ℕ} {H : (Fin 3 → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (hs : tsupport H ⊆ box)
    (hL : ∀ x, H x ≠ 0 → side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1))
    {Φ : ℕ → Test dWin}
    (hΦ : ∀ᶠ k in atTop, ∀ z, Φ k z = (sleeveWidth k)⁻¹ * H (pos L k z)) :
    Tendsto (fun k => g (Φ k) - ∫ z, c * Φ k z) atTop (𝓝 0) := by
  obtain ⟨C, hC, hser⟩ := box_series (F := fun x => (H x : ℂ)) (Complex.ofRealCLM.contDiff.comp hH)
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    ((closure_mono (s := Function.support fun x => (H x : ℂ)) (t := Function.support H)
      fun x hx h => hx (by simp only [h, Complex.ofReal_zero])).trans hs)
  let T : Fld dWin := g - regular dWin (fun _ => c)
  have hT (φ : Test dWin) : T φ = g φ - ∫ z, c * φ z := by
    rw [← Lib.N25_2.regular_apply (W := dWin) (f := fun _ => c)
      ((locallyIntegrable_const c).locallyIntegrableOn _)]
    rfl
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hfield (k : ℕ) (hk : ∀ z, Φ k z = (sleeveWidth k)⁻¹ * H (pos L k z)) :
      HasSum (fun q => T (term L k C q)) (T (Φ k)) := by
    choose K hK using fun j => term_growth L k j
    refine hasSum_field T (term L k C) (Φ k) (collar_compact L k)
      ((collar_ball L k).trans (by rw [points_dWin]; exact subset_rfl)) (fun q z hz => ?_)
      (fun z => ?_) (fun j q => K j * (wt q ^ j * ‖C q‖)) (fun j => (hC j).mul_left _)
      (fun j q z => hK j C q z)
    · rw [term_apply, amp_off hz, zero_mul]
    · have hx0 : side L * pos L k z 0 = depth k z := mul_div_cancel₀ _ (side_pos L).ne'
      simp only [term_apply]
      by_cases hz : z ∈ collar L k
      · have h1 := (Complex.hasSum_re (hser _ (pos_box hz))).mul_left (amp L k z)
        rw [h1.tsum_eq, hk z, Complex.ofReal_re]
        by_cases h0 : H (pos L k z) = 0
        · rw [h0, mul_zero, mul_zero]
        · have h2 := hL _ h0
          rw [hx0] at h2
          rw [amp, chi_one h2, mul_one]
      · have h0 : H (pos L k z) = 0 := by
          by_contra h0
          have h2 := hL _ h0
          rw [hx0] at h2
          exact hz ⟨(inv_anti₀ hLp (by linarith)).trans h2.1, by linarith [h2.2]⟩
        simp only [hk z, h0, mul_zero, amp_off hz, zero_mul, tsum_zero]
  have hS := (hC 3).mul_left 2
  set S := ∑' q, 2 * (wt q ^ 3 * ‖C q‖) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun q => by have := wt_pos q; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (S / ε)
  obtain ⟨N, hN⟩ := hg L j
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hΦ
  refine ⟨max N N', fun k hk => ?_⟩
  rw [dist_zero_right, ← hT, ← (hfield k (hN' k ((le_max_right _ _).trans hk))).tsum_eq]
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine (tsum_of_norm_bounded (hS.mul_left (((j : ℝ) + 1)⁻¹)).hasSum fun q => ?_).trans_lt ?_
  · have h5 : T (term L k C q) = (C q).re * T (modeD L k q false) -
        (C q).im * T (modeD L k q true) := by
      unfold term
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hb (b : Bool) : |T (modeD L k q b)| ≤ ((j : ℝ) + 1)⁻¹ * wt q ^ 3 := by
      rw [hT]; exact hN k ((le_max_left _ _).trans hk) q b
    rw [h5, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul (Complex.abs_re_le_norm (C q)) (hb false) (abs_nonneg _) (norm_nonneg _)
    have h7 := mul_le_mul (Complex.abs_im_le_norm (C q)) (hb true) (abs_nonneg _) (norm_nonneg _)
    linarith
  · rw [tsum_mul_left, ← hSdef, inv_mul_lt_iff₀ hj0]
    have := (div_lt_iff₀ hε).1 hj
    linarith

end CriticalFK.P1194
