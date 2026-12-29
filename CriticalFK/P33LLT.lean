import CriticalFK.P33Limit
import CriticalFK.F10Definitions

/-! The local limit theorems and the density bounds. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

/-- Compactness in the duration turns a sequential limit into a uniform one. -/
lemma uniform_of_sequences {G : ℝ → ℕ → ℝ → ℝ}
    (hG : ∀ (P : ℕ → ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) (T : ℝ), 0 < T → Tendsto P atTop atTop →
      Tendsto (fun i => duration (P i) (n i)) atTop (𝓝 T) → Tendsto t atTop (𝓝 T) →
      Tendsto (fun i => G (P i) (n i) (t i)) atTop (𝓝 0))
    {a A : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ η : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, ∀ t ∈ Icc a A, |duration P n - t| ≤ η →
      G P n t < ε := by
  by_contra hcon
  push Not at hcon
  choose P hP _ n t ht hd hG' using fun k : ℕ => hcon k (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨T, hT, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have h1 : Tendsto P atTop atTop := tendsto_atTop_mono hP tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k => duration (P k) (n k) - t k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hd k)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := (h2.comp hφ.tendsto_atTop).add hlim
  rw [zero_add] at h3
  have h4 := hG (P ∘ φ) (n ∘ φ) (t ∘ φ) T (ha.trans_le hT.1) (h1.comp hφ.tendsto_atTop)
    (h3.congr fun k => by simp) hlim
  obtain ⟨k, hk⟩ := (h4.eventually (gt_mem_nhds hε)).exists
  exact absurd (hG' (φ k)) (not_le.2 hk)

theorem joint_local_limit (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a A → ∀ z : S12.IntegerEndpoint,
      |P ^ 2 * endMass w n z - S12.cauchyPairDensity (duration P n) (S12.scaledEndpoint P z)| < ε := by
  obtain ⟨P₀, η, hη, H⟩ := uniform_of_sequences (G := gap2 w) (A := A)
    (fun P n t T hT hP hn ht => h.gap2_tendsto hT hP hn ht) ha hε
  refine ⟨P₀, fun P hP h1 n hn z => ?_⟩
  exact (h.joint_le_gap h.continuous_symb (by linarith) (ha.trans_le hn.1) n z).trans_lt
    (H P hP h1 n _ hn (by simpa using hη.le))

theorem scalar_local_limit (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a A → ∀ k : ℤ,
      |P * signedMass w n k - F05.cauchyDensity (Real.pi * duration P n) ((k : ℝ) / P)| < ε := by
  obtain ⟨P₀, η, hη, H⟩ := uniform_of_sequences (G := gap1 w) (A := A)
    (fun P n t T hT hP hn ht => h.gap1_tendsto hT hP hn ht) ha hε
  refine ⟨P₀, fun P hP h1 n hn k => ?_⟩
  exact (h.scalar_le_gap h.continuous_symb (by linarith) (ha.trans_le hn.1) n k).trans_lt
    (H P hP h1 n _ hn (by simpa using hη.le))

lemma tendsto_peelingTime : Tendsto F05.peelingTime atTop atTop := by
  have h1 : Tendsto (fun P : ℝ => Real.sqrt P) atTop atTop := Real.tendsto_sqrt_atTop
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 1] with P hP
  have hP0 : 0 < P := by linarith
  have hl := Real.log_pos hP
  unfold F05.peelingTime
  rw [le_div_iff₀ hl]
  have h2 : Real.log P ≤ 2 * Real.sqrt P := by
    have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hP0)
    rw [Real.log_sqrt hP0.le] at h3; linarith
  calc Real.sqrt P * Real.log P ≤ Real.sqrt P * (2 * Real.sqrt P) := by gcongr
    _ = 2 * P := by linear_combination 2 * Real.mul_self_sqrt hP0.le
    _ ≤ Real.pi ^ 2 / 2 * P := by
        have : 2 ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.two_le_pi]
        gcongr

lemma duration_stepCount {P t : ℝ} (hP : 1 < P) (ht : 0 ≤ t) :
    |duration P (S12.stepCount P t) - t| ≤ 1 / F05.peelingTime P := by
  have hp := peelingTime_pos hP
  unfold duration S12.stepCount
  have h1 := Nat.floor_le (a := F05.peelingTime P * t) (by positivity)
  have h2 := Nat.lt_floor_add_one (F05.peelingTime P * t)
  have e : (⌊F05.peelingTime P * t⌋₊ : ℝ) / F05.peelingTime P - t =
      (⌊F05.peelingTime P * t⌋₊ - F05.peelingTime P * t) / F05.peelingTime P := by field_simp
  rw [e, abs_div, abs_of_pos hp]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma eventually_duration {η : ℝ} (hη : 0 < η) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ t : ℝ, 0 ≤ t → |duration P (S12.stepCount P t) - t| ≤ η := by
  obtain ⟨P₀, H⟩ := eventually_atTop.1 (tendsto_peelingTime.eventually (eventually_ge_atTop (1 / η)))
  refine ⟨P₀, fun P hP h1 t ht => (duration_stepCount h1 ht).trans ?_⟩
  rw [div_le_iff₀ (peelingTime_pos h1)]
  have := H P hP
  rw [div_le_iff₀ hη] at this; linarith

theorem joint_local_limit_time (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ t ∈ Icc a A, ∀ z : S12.IntegerEndpoint,
      |P ^ 2 * endMass w (S12.stepCount P t) z -
        S12.cauchyPairDensity t (S12.scaledEndpoint P z)| < ε := by
  obtain ⟨P₀, η, hη, H⟩ := uniform_of_sequences (G := gap2 w) (A := A)
    (fun P n t T hT hP hn ht => h.gap2_tendsto hT hP hn ht) ha hε
  obtain ⟨P₁, H1⟩ := eventually_duration hη
  refine ⟨max P₀ P₁, fun P hP h1 t ht z => ?_⟩
  exact (h.joint_le_gap h.continuous_symb (by linarith) (ha.trans_le ht.1) _ z).trans_lt
    (H P (le_of_max_le_left hP) h1 _ t ht (H1 P (le_of_max_le_right hP) h1 t (ha.le.trans ht.1)))

lemma endMass_nonneg (n : ℕ) (z : S12.IntegerEndpoint) : 0 ≤ endMass w n z := ENNReal.toReal_nonneg

lemma LogTail.joint_mass_le_all (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ n : ℕ, a ≤ duration P n →
      ∀ z : S12.IntegerEndpoint, endMass w n z ≤ C / P ^ 2 := by
  obtain ⟨c, hc, H⟩ := h.box2_bound ha
  have hI := (integrable_major hc).mul_prod (integrable_major hc)
  refine ⟨(∫ u : ℝ × ℝ, major c u.1 * major c u.2) + 1, by
    have : 0 ≤ ∫ u : ℝ × ℝ, major c u.1 * major c u.2 :=
      integral_nonneg fun u => mul_nonneg (major_nonneg _ _) (major_nonneg _ _)
    linarith, fun P hP n hn z => ?_⟩
  have hP0 : 0 < P := by linarith
  have h1 := transform_diff (c := (2 * Real.pi : ℂ)⁻¹ ^ 2) (b := 0) (g := fun _ => 0)
    (e := fun u : ℝ × ℝ => -(u.1 * (S12.scaledEndpoint P z).1 + u.2 * (S12.scaledEndpoint P z).2))
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) inv_two_pi_le)
    (by fun_prop) (h.integrable_box2 h.continuous_symb hP0 n) (integrable_zero _ _ _)
    (h.mass_transform hP0 n z) (by simp)
  simp only [sub_zero] at h1
  have h2 : ∫ u : ℝ × ℝ, ‖box2 w P n u‖ ≤ ∫ u : ℝ × ℝ, major c u.1 * major c u.2 :=
    integral_mono (h.integrable_box2 h.continuous_symb hP0 n).norm hI (H P hP n hn)
  rw [le_div_iff₀ (by positivity)]
  linarith [le_abs_self (P ^ 2 * endMass w n z)]

lemma LogTail.scalar_mass_le_all (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ n : ℕ, a ≤ duration P n →
      ∀ k : ℤ, signedMass w n k ≤ C / P := by
  obtain ⟨c, hc, H⟩ := h.box1_bound ha
  refine ⟨(∫ u : ℝ, major c u) + 1, by
    have : 0 ≤ ∫ u : ℝ, major c u := integral_nonneg fun u => major_nonneg _ _
    linarith, fun P hP n hn k => ?_⟩
  have hP0 : 0 < P := by linarith
  have h1 := transform_diff (b := 0) (g := fun _ => 0) (e := fun u : ℝ => -(u * ((k : ℝ) / P)))
    inv_two_pi_le (by fun_prop) (h.integrable_box1 h.continuous_symb hP0 n) (integrable_zero _ _ _)
    (h.signed_transform hP0 n k) (by simp)
  simp only [sub_zero] at h1
  have h2 : ∫ u : ℝ, ‖box1 w P n u‖ ≤ ∫ u : ℝ, major c u :=
    integral_mono (h.integrable_box1 h.continuous_symb hP0 n).norm (integrable_major hc) (H P hP n hn)
  rw [le_div_iff₀ hP0]
  linarith [le_abs_self (P * signedMass w n k)]

theorem joint_mass_le (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ C P₀ : ℝ, 0 < C ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, a ≤ duration P n →
      ∀ z : S12.IntegerEndpoint, endMass w n z ≤ C / P ^ 2 := by
  obtain ⟨C, hC, H⟩ := h.joint_mass_le_all ha
  exact ⟨C, 0, hC, fun P _ => H P⟩

theorem scalar_mass_le (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ C P₀ : ℝ, 0 < C ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, a ≤ duration P n →
      ∀ k : ℤ, signedMass w n k ≤ C / P := by
  obtain ⟨C, hC, H⟩ := h.scalar_mass_le_all ha
  exact ⟨C, 0, hC, fun P _ => H P⟩

/-- `P = (2/π²) r log r` inverts the clock up to a factor two. -/
lemma clock_inverse {r : ℝ} (hr : Real.exp 4 ≤ r) :
    1 < (2 / Real.pi ^ 2) * r * Real.log r ∧
      F05.peelingTime ((2 / Real.pi ^ 2) * r * Real.log r) ≤ 2 * r := by
  have hr0 : 0 < r := (Real.exp_pos 4).trans_le hr
  have hl : 4 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hs : 5 ≤ Real.sqrt r := by
    rw [Real.le_sqrt' (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; linarith
    rw [← h3] at h4
    norm_num at h4 ⊢; linarith
  have hsq := Real.mul_self_sqrt hr0.le
  set P := (2 / Real.pi ^ 2) * r * Real.log r with hP
  have h1 : Real.sqrt r ≤ P := by
    have : (2 : ℝ) / 16 ≤ 2 / Real.pi ^ 2 := by gcongr
    calc Real.sqrt r ≤ 2 / 16 * (Real.sqrt r * 5) * 4 := by nlinarith [Real.sqrt_nonneg r]
      _ ≤ 2 / Real.pi ^ 2 * (Real.sqrt r * Real.sqrt r) * Real.log r := by gcongr
      _ = P := by rw [hsq]
  have hP1 : 1 < P := by linarith
  refine ⟨hP1, ?_⟩
  have h2 : Real.log r / 2 ≤ Real.log P := by
    rw [← Real.log_sqrt hr0.le]; exact Real.log_le_log (by linarith) h1
  unfold F05.peelingTime
  rw [div_le_iff₀ (Real.log_pos hP1)]
  have h3 : Real.pi ^ 2 / 2 * P = r * Real.log r := by
    rw [hP]; have := Real.pi_pos; field_simp
  rw [h3]; nlinarith

lemma duration_clock {r α : ℝ} (hr : Real.exp 4 ≤ r) {n : ℕ} (hn : α * r ≤ n) :
    α / 2 ≤ duration ((2 / Real.pi ^ 2) * r * Real.log r) n := by
  obtain ⟨h1, h2⟩ := clock_inverse hr
  have hr0 : 0 < r := (Real.exp_pos 4).trans_le hr
  have hp := peelingTime_pos h1
  unfold duration
  have : (n : ℝ) / (2 * r) ≤ n / F05.peelingTime ((2 / Real.pi ^ 2) * r * Real.log r) := by gcongr
  refine le_trans ?_ this
  rw [le_div_iff₀ (by positivity)]; linarith

theorem joint_mass_le_clock (h : LogTail w) {α : ℝ} (hα : 0 < α) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 < r₀ ∧ ∀ r ≥ r₀, ∀ n : ℕ, α * r ≤ n → ∀ z : S12.IntegerEndpoint,
      endMass w n z ≤ C / ((2 / Real.pi ^ 2) * r * Real.log r) ^ 2 := by
  obtain ⟨C, hC, H⟩ := h.joint_mass_le_all (half_pos hα)
  exact ⟨C, Real.exp 4, hC, by rw [Real.one_lt_exp_iff]; norm_num, fun r hr n hn z =>
    H _ (clock_inverse hr).1 n (duration_clock hr hn) z⟩

theorem scalar_mass_le_chunk (h : LogTail w) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 8 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ n : ℕ, α * s ≤ n → ∀ k : ℤ,
      signedMass w n k ≤ C * (F10.chunkScale s)⁻¹ := by
  obtain ⟨C, hC, H⟩ := h.scalar_mass_le_all (half_pos hα)
  refine ⟨C, hC, max 8 ⌈Real.exp 4⌉₊, le_max_left _ _, fun s hs n hn k => ?_⟩
  have hr : Real.exp 4 ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hs)
  exact H _ (clock_inverse hr).1 n (duration_clock hr hn) k

end CriticalFK.P33
