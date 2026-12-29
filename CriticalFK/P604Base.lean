import CriticalFK.P98FreeEdge
import CriticalFK.P98FreeArea
import CriticalFK.P97Whitney

/-! P604, moments of the pinned half-plane field near 0, uniform in `γ` near 2: the area close to the line, the length of an interval. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P604
open CriticalFK.P98 MoT.S03A9A

/-! ## Area close to the line -/

/-- The part of a half-disk below the height `θ`. -/
def low (θ : ℝ) : Set ℂ := {z | ‖z‖ < 1 / 8 ∧ z.im ≤ θ}

theorem measurableSet_low (θ : ℝ) : MeasurableSet (low θ) :=
  (measurableSet_lt measurable_norm measurable_const).inter (measurableSet_le Complex.measurable_im measurable_const)

def lowq (θ : ℝ) : Set ℂ := S03A6B.dil (1 / 4) ⁻¹' (low θ ∩ points hWin)

theorem lowq_bound {θ : ℝ} {z : ℂ} (hz : z ∈ lowq θ) : 0 < z.im ∧ ‖z‖ < 1 / 2 ∧ z.im ≤ 4 * θ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  rw [S03A6B.norm_dil (by norm_num)] at h1
  have e : (S03A6B.dil (1 / 4) z).im = 1 / 4 * z.im := by simp [S03A6B.dil]
  rw [e] at h2
  have h3 : 0 < (S03A6B.dil (1 / 4) z).im := h3
  rw [e] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem lowq_slab (θ : ℝ) : lowq θ ⊆ S04.slab (-1 / 2) (1 / 2) := fun z hz => by
  obtain ⟨h1, h2, -⟩ := lowq_bound hz
  have h3 := abs_le.1 (Complex.abs_re_le_norm z)
  have h4 := abs_le.1 (Complex.abs_im_le_norm z)
  exact ⟨by linarith [h3.1], by linarith [h3.2], h1.le, by linarith [h4.2, Real.pi_gt_three]⟩

theorem mem_layer {N : ℕ} {z : ℂ} (h1 : 0 < z.im) (h2 : ‖z‖ < 1 / 2) (h4 : z.im ≤ (2 : ℝ) ^ (-(N : ℤ))) : z ∈ S04.boundaryLayer N := by
  have h5 : z.im ≤ 1 := h4.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h1 h5 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have ep : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hnN : N ≤ n := by
    by_contra hc
    have h6 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [ep] at h4
    linarith
  have hr := abs_le.1 (Complex.abs_re_le_norm z)
  have hre : z.re < 1 / 2 := by linarith [hr.2]
  have hre' : -(1 / 2) ≤ z.re := by linarith [hr.1]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hy : 0 ≤ (z.re + 1 / 2) * 2 ^ n := mul_nonneg (by linarith) hp.le
  have hpi : (2 : ℝ) ^ (-(n : ℤ)) = (2 ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hnN, mem_iUnion.2 ⟨⌊(z.re + 1 / 2) * 2 ^ n⌋₊, mem_iUnion.2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩⟩
  · rw [Nat.floor_lt hy]; push_cast; nlinarith
  · have h7 := Nat.floor_le hy
    rw [hpi, ← sub_nonneg]
    have : (z.re + 1 / 2) - (⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) * (2 ^ n)⁻¹ =
      ((z.re + 1 / 2) * 2 ^ n - ⌊(z.re + 1 / 2) * 2 ^ n⌋₊) * (2 ^ n)⁻¹ := by field_simp
    have h8 : 0 ≤ ((z.re + 1 / 2) * 2 ^ n - ⌊(z.re + 1 / 2) * 2 ^ n⌋₊) * (2 ^ n)⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · have h7 := (Nat.lt_floor_add_one ((z.re + 1 / 2) * 2 ^ n)).le
    rw [hpi, ← sub_nonneg]
    have : ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1) * (2 ^ n)⁻¹ - (z.re + 1 / 2) =
      ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1 - (z.re + 1 / 2) * 2 ^ n) * (2 ^ n)⁻¹ := by field_simp
    have h8 : 0 ≤ ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1 - (z.re + 1 / 2) * 2 ^ n) * (2 ^ n)⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · rw [ep]; exact hn1.le
  · rw [ep]; exact hn2

theorem low_int_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {θ : ℝ} {S : Set ℂ} (hS : MeasurableSet S) (h : lowq θ ⊆ S)
    {G : ℝ≥0∞ → ℝ≥0∞} (hG : Monotone G) (hGm : Measurable G) :
    ∫⁻ Y, G (S01.normalizedChaos γ Y (low θ)) ∂freeLaw ≤ ∫⁻ k, G (S04.halfAreaBelow γ k S) ∂S04.pinnedLaw := by
  have hm : Measurable fun h : HField => G (S01.normalizedChaos γ h S) := hGm.comp (measurable_mass γ hS)
  have hc : Measurable (S03F1.comp hWin (S03A6B.dil (1 / 4)) : HField → HField) :=
    S03F1.measurable_comp (S03A6B.conf_half (by norm_num))
  have h1 : ∀ᵐ Y ∂freeLaw, S01.normalizedChaos γ Y (low θ) ≤ S01.normalizedChaos γ (S03F1.comp hWin (S03A6B.dil (1 / 4)) Y) S := by
    filter_upwards [free_area_good hγ] with Y hY
    refine mul_le_mul_right ?_ _
    show qArea γ Y _ ≤ qArea γ _ S
    rw [area_points]
    exact (comp_ge hγ (by norm_num) (by norm_num) hY ((measurableSet_low θ).inter hWin.isOpen.measurableSet)
      inter_subset_right).trans (measure_mono h)
  calc _ ≤ ∫⁻ Y, G (S01.normalizedChaos γ (S03F1.comp hWin (S03A6B.dil (1 / 4)) Y) S) ∂freeLaw :=
        lintegral_mono_ae (h1.mono fun Y hY => hG hY)
    _ = ∫⁻ k, G (S01.normalizedChaos γ k S) ∂S04.pinnedLaw.map (restrictField hWin) := by
        rw [pinned_quarter, lintegral_map hm hc]
    _ = _ := lintegral_map hm (Lib.N2_3R.measurable_restrictField le_top)

theorem low_prob_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {θ : ℝ} {S : Set ℂ} (hS : MeasurableSet S) (h : lowq θ ⊆ S)
    (ε : ℝ≥0∞) : freeLaw {Y | ε < S01.normalizedChaos γ Y (low θ)} ≤ S04.pinnedLaw {k | ε < S04.halfAreaBelow γ k S} := by
  have hm : Measurable fun k : PlaneField => S04.halfAreaBelow γ k S :=
    (measurable_mass γ hS).comp (Lib.N2_3R.measurable_restrictField le_top)
  have h1 := low_int_le hγ hS h (G := (Ioi ε).indicator 1)
    (fun a b hab => by
      by_cases ha : a ∈ Ioi ε
      · rw [indicator_of_mem ha, indicator_of_mem (show b ∈ Ioi ε from lt_of_lt_of_le ha hab)]; rfl
      · rw [indicator_of_notMem ha]; exact bot_le)
    (measurable_one.indicator measurableSet_Ioi)
  rwa [show (fun Y : HField => (Ioi ε).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (S01.normalizedChaos γ Y (low θ))) =
      {Y : HField | ε < S01.normalizedChaos γ Y (low θ)}.indicator 1 from rfl,
    show (fun k : PlaneField => (Ioi ε).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (S04.halfAreaBelow γ k S)) =
      {k : PlaneField | ε < S04.halfAreaBelow γ k S}.indicator 1 from rfl,
    lintegral_indicator_one (measurableSet_lt measurable_const (measurable_mass γ (measurableSet_low θ))),
    lintegral_indicator_one (measurableSet_lt measurable_const hm)] at h1

/-- The area close to the line has a small moment. -/
theorem base_area : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ S04.Subcritical γ₀ ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ γ ∈ Ioo γ₀ 2, ∫⁻ Y, S01.normalizedChaos γ Y (low θ) ^ q ∂freeLaw ≤ η := by
  obtain ⟨p, γ₀, -, hγ₀, -, -, hl, ⟨q₀, hq₀, C, hC, hm⟩, -⟩ := P97.U4_2_whitney_of
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨(sub_mem hγ₀).1.trans h.1, h.2⟩
  let q : ℝ := min q₀ 1 / 2
  have hq : 0 < q := half_pos (lt_min hq₀ one_pos)
  have hq2 : 2 * q ≤ q₀ := by have := min_le_left q₀ 1; show 2 * (min q₀ 1 / 2) ≤ q₀; linarith
  have hq1 : q ≤ 1 := by have := min_le_right q₀ 1; show min q₀ 1 / 2 ≤ 1; linarith
  have hmom : ∀ s : ℝ, 0 < s → s ≤ q₀ → ∀ γ ∈ Ioo γ₀ 2, ∀ θ,
      ∫⁻ Y, S01.normalizedChaos γ Y (low θ) ^ s ∂freeLaw ≤ 1 + C := fun s hs hsq γ hγ θ => by
    refine (low_int_le (hmem γ hγ) (measurableSet_slab _ _) (lowq_slab θ) (ENNReal.monotone_rpow_of_nonneg hs.le)
      (measurable_id.pow_const s)).trans ?_
    have hP : IsProbabilityMeasure S04.pinnedLaw := pinned_gauss.prob
    refine (lintegral_mono fun k => rpow_one_add hs.le hsq _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add_right (hm γ hγ) 1
  have hCt : 1 + C < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩
  refine ⟨q, γ₀, hq, hq1, hγ₀, fun η hη => ?_⟩
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ q + ENNReal.ofReal t ^ (1 / 2 : ℝ) * (1 + C) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    have h1 : ∀ s : ℝ, 0 < s → Tendsto (fun t : ℝ => ENNReal.ofReal t ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
      have := (ENNReal.continuous_rpow_const (y := s)).tendsto 0 |>.comp h0
      rwa [ENNReal.zero_rpow_of_pos hs] at this
    have h2 := (h1 q hq).add (ENNReal.Tendsto.mul_const (h1 (1 / 2) (by norm_num))
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCt.ne).ne))
    rwa [zero_mul, add_zero] at h2
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually (ge_mem_nhds hη)).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  obtain ⟨N, hN⟩ := hl t t ht0 ht0
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  refine ⟨(2 : ℝ) ^ (-(N : ℤ)) / 4, by positivity, fun γ hγ => ?_⟩
  have hsub : lowq ((2 : ℝ) ^ (-(N : ℤ)) / 4) ⊆ S04.boundaryLayer N := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := lowq_bound hz
    exact mem_layer h1 h2 (h3.trans (by linarith))
  refine (small_moment (measurable_mass γ (measurableSet_low _)) hq (hmom _ (by linarith) hq2 γ hγ _)
    ((low_prob_le (hmem γ hγ) (measurableSet_layer N) hsub (ENNReal.ofReal t)).trans (hN N le_rfl γ hγ))).trans ht1

/-! ## Length -/

theorem base_edge (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h : HField, S04.boundaryBelow γ univ h (Icc (-(1 / 2)) (1 / 2)) ^ q ∂freeLaw ≤ C := by
  have := W_probability
  have hI : Icc (-(1 / 2)) (1 / 2) ⊆ Ioo ((0 : ℝ) - 1) (0 + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨p, hp, γ₀, hγ₀, C, hCt, hb⟩ := P93.compact_pos (x := 0) (r := 1) hC one_pos isCompact_Icc hI
  let q : ℝ := min p 1 / 2
  have hq : 0 < q := half_pos (lt_min hp one_pos)
  have hq2 : 2 * q ≤ p := by have := min_le_left p 1; show 2 * (min p 1 / 2) ≤ p; linarith
  have hq1 : q ≤ 1 := by have := min_le_right p 1; show min p 1 / 2 ≤ 1; linarith
  obtain ⟨Z, X, hZ, hX, hs⟩ := disk_split (p := 2 * q * 2) (by linarith)
  have hZ0 : GFF P93.W Z fun _ => 0 := hZ
  refine ⟨q, γ₀, hq, hq1, hγ₀, ∫⁻ h, X h ^ (2 * q * 2) ∂P93.W + (1 + C),
    ENNReal.add_lt_top.2 ⟨hX, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCt⟩⟩, fun γ hγ => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  have hJ : MeasurableSet (Icc (-(1 / 2)) (1 / 2) : Set ℝ) := measurableSet_Icc
  have key : ∀ᵐ h ∂P93.W, S04.boundaryBelow γ univ (P93.refl h) (Icc (-(1 / 2)) (1 / 2)) ^ q ≤
      X h ^ (2 * q * 2) + (1 + P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) ^ p) := by
    filter_upwards [hs, P93.refl_good hγ', ae_edge hγ' hZ0] with h ⟨g, hg, he, hgX⟩ h1 h2
    have e : P93.line γ h (Icc (-(1 / 2)) (1 / 2)) = S04.boundaryBelow γ (Ioo ((0 : ℝ) - 1) (0 + 1))
        (S03F1.evenFld (halfBallW 0 1) (restrictField (ballW (0 : ℝ) 1) h)) (Icc (-(1 / 2)) (1 / 2)) :=
      line_disk hγ' h1 (x := 0) (r := 1) hJ hI
    rw [he, S03S2.even_add S03S2.ball_star (S03S2.half_le 0 1),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le 0 1) hg] at e
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall ((0 : ℝ) : ℂ) (1 / 2)).exists_isMaxOn
      ⟨_, Metric.mem_closedBall_self (by norm_num)⟩
      (hg.mono (Metric.closedBall_subset_ball (by norm_num))).abs
    have h3 := (P93.weyl_bounds (M := 2 * |g w₀|) hγ' (flat_half 0 1) h2
      ((S03S2.evenFn_cont S03S2.ball_star hg).mono (line_sub 0 1)) hJ
      fun t ht => (even_le g t).trans (mul_le_mul_of_nonneg_left (hmax (by
        rw [Complex.ofReal_zero, mem_closedBall_zero_iff, Complex.norm_real]
        exact abs_le.2 ht)) (by norm_num))).2
    have h4 : S04.boundaryBelow γ univ (P93.refl h) (Icc (-(1 / 2)) (1 / 2)) ≤ P93.line γ h (Icc (-(1 / 2)) (1 / 2)) := by
      rw [P93.line_eq]; exact le_rfl
    rw [e] at h4
    set m := P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) with hm
    have h5 : S04.boundaryBelow γ univ (P93.refl h) (Icc (-(1 / 2)) (1 / 2)) ≤ X h ^ (2 : ℝ) * m := by
      refine h4.trans (h3.trans (mul_le_mul' ?_ le_rfl))
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (hgX w₀ hw₀) two_pos.le)
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; ring
    have h6 : ∀ a b : ℝ≥0∞, a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := fun a b => by
      rw [ENNReal.rpow_two, ENNReal.rpow_two, sq, sq]
      rcases le_total a b with h | h
      · exact (mul_le_mul_left h b).trans le_add_self
      · exact (mul_le_mul_right h a).trans le_self_add
    calc _ ≤ (X h ^ (2 : ℝ) * m) ^ q := ENNReal.rpow_le_rpow h5 hq.le
      _ = X h ^ (2 * q) * m ^ q := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
      _ ≤ (X h ^ (2 * q)) ^ (2 : ℝ) + (m ^ q) ^ (2 : ℝ) := h6 _ _
      _ ≤ _ := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          gcongr
          rcases le_total m 1 with h | h
          · exact (ENNReal.rpow_le_one h (by linarith)).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_le h (by linarith)).trans le_add_self
  have hmeas : Measurable fun h : HField => S04.boundaryBelow γ univ h (Icc (-(1 / 2)) (1 / 2)) ^ q := by
    have h1 : Measurable (fun h : HField => edgeLen γ univ h) := ((S03A2M.choice_borel γ).2 _ _ (S08L.flat_open isOpen_univ)).1
    exact (((Measure.measurable_coe hJ).comp h1).const_mul _).pow_const q
  rw [free_plane0, lintegral_map hmeas P93.measurable_refl]
  refine (lintegral_mono_ae key).trans ?_
  have hmZ := (P93.measurable_massZ (x := 0) (r := 1) hZ0 γ (measurableSet_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).pow_const p
  rw [lintegral_add_right (fun h => X h ^ (2 * q * 2))
    (g := fun h => 1 + P93.mass γ 0 1 (Z h) (Icc (-(1 / 2)) (1 / 2)) ^ p) (measurable_const.add hmZ),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  gcongr
  rw [P93.mass_law (x := 0) (r := 1) hZ0 γ measurableSet_Icc]
  exact hb γ hγ

end CriticalFK.P604
