import CriticalFK.P454Harmonic
import CriticalFK.P454Exponent

/-! P454, step 19: `Harmonic` for the density. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MoT
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open S42

variable {μ : Measure SidePath}

lemma hh_meas [SFinite μ] {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (t : ℝ≥0) : Measurable (hh n μ t) := by
  classical
  exact (hh_int_meas hn t).lintegral_prod_right'

lemma harm_int (hμ : IsCauchySide μ) {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M] {n : ℝ × ℝ → ℝ≥0∞} (hQ : OnQ M)
    (hac : M ≪ volume) (hL : ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹) (hn : Measurable n)
    (key : ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂M = ∫⁻ p, ew 0 1 p * n p * f p ∂qu) {t : ℝ≥0} (ht : 0 < t)
    (i j : ℕ) :
    ENNReal.ofReal (∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂M) =
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ p, ew (1 + i) (1 + j) p * (uw 0 1 p * n (p.1, p.2 + t)) ∂qu ∧
    ENNReal.ofReal (∫ p, Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) ∂M) =
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ p, ew (1 + i) (1 + j) p * (uw 0 1 p * hh n μ t p) ∂qu := by
  have := hμ.prob
  have hc : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hP := okAll_good hμ t
  have ex (s : ℝ) (hs : 0 < s) : gg j (Real.exp (-s)) = (1 - Real.exp (-s)) * Real.exp (-(j * s)) := by
    unfold gg
    rw [max_eq_right (by have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs); linarith), ← Real.exp_nat_mul]
    congr 2; ring
  have pw (p : ℝ × ℝ) (hp : 0 < p.2) : ENNReal.ofReal (Real.exp (-(((i : ℝ) + 1) * p.1))) *
      (ENNReal.ofReal (Real.exp (-p.2)) * ENNReal.ofReal (gg j (Real.exp (-p.2)))) = ew (1 + i) (1 + j) p * uw 0 1 p := by
    have h1 : 0 ≤ 1 - Real.exp (-p.2) := by have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp); linarith
    unfold ew uw
    rw [ex _ hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have e1 : -((1 + (i : ℝ)) * p.1 + (1 + (j : ℝ)) * p.2) = -(((i : ℝ) + 1) * p.1) + (-p.2 + -(j * p.2)) := by ring
    rw [e1, Real.exp_add, Real.exp_add, zero_mul, zero_add, one_mul]; ring
  constructor
  · have mf : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2))) :=
      (Measurable.mul (by fun_prop) ((gg_cont j).measurable.comp (by fun_prop))).ennreal_ofReal
    have nn : ∀ p : ℝ × ℝ, 0 ≤ Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2)) := fun p =>
      mul_nonneg (by positivity) (gg_nn j (by positivity))
    have hf : Continuous fun p : ℝ × ℝ => gg j (Real.exp t * Real.exp (-p.2)) := (gg_cont j).comp (by fun_prop)
    have bd : ∀ y : ℝ, 0 ≤ y → gg j y ≤ 1 := fun y hy => by
      rcases le_total y 1 with h | h
      · exact gg_le j hy h
      · rw [gg_zero j h]; exact zero_le_one
    have int : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1) ^ (i + 1) * gg j (Real.exp t * Real.exp (-p.2))) M := by
      refine Integrable.of_bound (C := 1) (Continuous.mul (by fun_prop) hf).aestronglyMeasurable (hQ.mono fun p hp => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (nn p)]
      exact (mul_le_mul (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith [hp.1])))
        (bd _ (by positivity)) (gg_nn j (by positivity)) zero_le_one).trans_eq (one_mul 1)
    have m1 : Measurable fun p : ℝ × ℝ => ew 0 1 p * n p := (ew_meas _ _).mul hn
    have ms : Measurable fun p : ℝ × ℝ => ew (1 + i) (1 + j) p * (uw 0 1 p * n (p.1, p.2 + t)) :=
      (ew_meas _ _).mul ((uw_meas _ _).mul (hn.comp (by fun_prop)))
    rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ nn), key _ mf,
      shift_time (t := t) t.2 (H := fun p => ew 0 1 p * n p * _) (m1.mul mf), ← lintegral_const_mul _ ms]
    · refine lintegral_congr_ae (qu_pos.mono fun p hp => ?_)
      beta_reduce
      have e1 : Real.exp t * Real.exp (-(p.2 + t)) = Real.exp (-p.2) := by rw [← Real.exp_add]; congr 1; ring
      have e2 : ew 0 1 (p.1, p.2 + t) = ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp (-p.2)) := by
        rw [ew, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      have e3 : Real.exp (-p.1) ^ (i + 1) = Real.exp (-(((i : ℝ) + 1) * p.1)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e1, e2, e3, ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc (ew _ _ p), ← pw p hp.2]
      ring
    · intro a b hb
      dsimp only
      rw [gg_zero j (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))]; simp
  · have hg0 : Measurable fun s : ℝ => ENNReal.ofReal (gg j (Real.exp (-s))) :=
      ((gg_cont j).measurable.comp (by fun_prop)).ennreal_ofReal
    have hg : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (gg j (Real.exp (-s))) :=
      Measurable.mul (by fun_prop) hg0
    have mv : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (vv (okAll t) μ t ((i : ℝ) + 1) p.1 * gg j (Real.exp (-p.2))) :=
      (((vv_meas hμ hP t _).comp measurable_fst).mul ((gg_cont j).measurable.comp (by fun_prop))).ennreal_ofReal
    rw [limit_identity hμ hQ hL hac ht i j, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal (vg_int hμ hP t hc j hQ)
        (ae_of_all _ fun p => mul_nonneg (vv_mem hP t hc _).1 (gg_nn j (Real.exp_pos _).le)), key _ mv]
    congr 1
    refine Eq.trans ?_ ((start_side hμ hn t i hg).trans ?_)
    · refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_mul (vv_mem hP t hc _).1, ew, zero_mul, zero_add, one_mul]; ring
    · refine lintegral_congr_ae (qu_pos.mono fun p hp => ?_)
      beta_reduce
      rw [pw p hp.2, mul_assoc]

theorem harm_dyadic (hμ : IsCauchySide μ) {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M] {n : ℝ × ℝ → ℝ≥0∞} (hQ : OnQ M)
    (hac : M ≪ volume) (hL : ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹) (hn : Measurable n)
    (key : ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂M = ∫⁻ p, ew 0 1 p * n p * f p ∂qu) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂qu, n (p.1, p.2 + t) = hh n μ t p := by
  have := hμ.prob
  have e0 : ENNReal.ofReal (Real.exp (-t)) ≠ 0 := by simp [Real.exp_pos]
  have H := harm_int hμ hQ hac hL hn key ht
  have h := dens_uniq (f := fun p => uw 0 1 p * n (p.1, p.2 + t)) (g := fun p => uw 0 1 p * hh n μ t p)
    ((uw_meas _ _).mul (hn.comp (by fun_prop))) ((uw_meas _ _).mul (hh_meas hn t)) 1 1 (fun h => by
      have h1 := (H 0 0).1
      simp only [Nat.cast_zero, add_zero] at h1
      rw [h, ENNReal.mul_top e0] at h1
      exact ENNReal.ofReal_ne_top h1) (fun i j => (ENNReal.mul_right_inj e0 ENNReal.ofReal_ne_top).1 ((H i j).1.symm.trans (H i j).2))
  filter_upwards [h, qu_pos] with p h hp
  refine (ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 h
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp.2)
  have : 0 < 1 - Real.exp (-(0 * p.1 + 1 * p.2)) := by rw [zero_mul, zero_add, one_mul]; linarith
  simpa using this

/-- Right continuity: the dyadic times decide for all times. -/
lemma ok_all_times {t : ℝ≥0} (ht : 0 < t) {w : SidePath} {a : ℝ} (h : okAll t w a) : ∀ s ≤ t, 0 ≤ a + w.val s := by
  intro s hs
  rcases hs.eq_or_lt with rfl | hs
  · have := h 0 1 (by simp)
    simpa using this
  by_contra hn
  have hc : Tendsto w.val (𝓝[>] s) (𝓝 (w.val s)) := w.2.1 s
  have ev : ∀ᶠ r in 𝓝[>] s, w.val r < -a := hc.eventually (gt_mem_nhds (by linarith))
  obtain ⟨u, hu, hu2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs).1 ev
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t / 2 ^ k < min u t - s := by
    have hp : 0 < (min u t - s) / t := div_pos (tsub_pos_of_lt (lt_min hu hs)) ht
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 / 2 : ℝ≥0) < 1)
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ ht] at hk
    calc t / 2 ^ k = (1 / 2) ^ k * t := by rw [one_div, inv_pow]; field_simp
      _ < _ := hk
  have hd : 0 < t / 2 ^ k := by positivity
  have h1 : s < ((⌊s / (t / 2 ^ k)⌋₊ + 1 : ℕ) : ℝ≥0) * (t / 2 ^ k) := by
    rw [← div_lt_iff₀ hd]; push_cast; exact Nat.lt_floor_add_one _
  have h2 : ((⌊s / (t / 2 ^ k)⌋₊ + 1 : ℕ) : ℝ≥0) * (t / 2 ^ k) < min u t := by
    have : (⌊s / (t / 2 ^ k)⌋₊ : ℝ≥0) * (t / 2 ^ k) ≤ s := (le_div_iff₀ hd).1 (Nat.floor_le zero_le)
    calc ((⌊s / (t / 2 ^ k)⌋₊ + 1 : ℕ) : ℝ≥0) * (t / 2 ^ k) = ⌊s / (t / 2 ^ k)⌋₊ * (t / 2 ^ k) + t / 2 ^ k := by push_cast; ring
      _ ≤ s + t / 2 ^ k := by gcongr
      _ < s + (min u t - s) := by gcongr
      _ = min u t := add_tsub_cancel_of_le (le_min hu.le hs.le)
  have h3 := h k (⌊s / (t / 2 ^ k)⌋₊ + 1) (by
    have h4 : ((⌊s / (t / 2 ^ k)⌋₊ + 1 : ℕ) : ℝ≥0) * (t / 2 ^ k) < ((2 ^ k : ℕ) : ℝ≥0) * (t / 2 ^ k) := by
      rw [dy]; exact h2.trans_le (min_le_right _ _)
    exact Nat.cast_le.1 (lt_of_mul_lt_mul_right h4 hd.le).le)
  have h5 : w.val (((⌊s / (t / 2 ^ k)⌋₊ + 1 : ℕ) : ℝ≥0) * (t / 2 ^ k)) < -a := hu2 ⟨h1, h2.trans_le (min_le_left _ _)⟩
  linarith

lemma ok_strict (hμ : IsCauchySide μ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a : ℝ, ∀ᵐ w ∂μ, okAll t w a ↔ ∀ s ≤ t, 0 < a + w.val s := by
  have := hμ.prob
  let B : Set (ℝ × SidePath) := {p | okAll t p.2 p.1} ∩ ⋂ m : ℕ, {p | okAll t p.2 (p.1 - 1 / ((m : ℝ) + 1))}ᶜ
  have hB : MeasurableSet B := (okAll_meas t).inter (.iInter fun m =>
    ((by fun_prop : Measurable fun p : ℝ × SidePath => (p.1 - 1 / ((m : ℝ) + 1), p.2)) (okAll_meas t)).compl)
  have mono := (okAll_good hμ t).mono
  have sub (w : SidePath) : {a | (a, w) ∈ B}.Subsingleton := by
    have key : ∀ a a', (a, w) ∈ B → (a', w) ∈ B → a' ≤ a := by
      intro a a' h h'
      by_contra hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
      exact mem_iInter.1 h'.2 m (mono w a _ (by linarith) h.1)
    exact fun a h a' h' => le_antisymm (key _ _ h' h) (key _ _ h h')
  have h1 : ∀ᵐ w ∂μ, ∀ᵐ a : ℝ, (a, w) ∉ B := ae_of_all _ fun w => by
    rw [ae_iff]; simpa using (sub w).measure_zero volume
  have h2 : ∀ᵐ a : ℝ, ∀ᵐ w ∂μ, (a, w) ∉ B :=
    (Measure.ae_ae_comm (p := fun (a : ℝ) (w : SidePath) => (a, w) ∉ B) hB.compl).2 h1
  refine h2.mono fun a ha => ha.mono fun w hw => ⟨fun h s hs => ?_, fun h k j hj => (h _ ?_).le⟩
  · refine lt_of_le_of_ne (ok_all_times ht h s hs) fun h0 => hw ⟨h, mem_iInter.2 fun m h' => ?_⟩
    have := ok_all_times ht h' s hs
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · calc (j : ℝ≥0) * (t / 2 ^ k) ≤ ((2 ^ k : ℕ) : ℝ≥0) * (t / 2 ^ k) := by gcongr
      _ = t := dy t k

theorem harmonic (hμ : IsCauchySide μ) {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M] {n : ℝ × ℝ → ℝ≥0∞} (hQ : OnQ M)
    (hac : M ≪ volume) (hL : ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M a b = (F a (1 + b))⁻¹) (hn : Measurable n)
    (key : ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂M = ∫⁻ p, ew 0 1 p * n p * f p ∂qu) :
    Harmonic (fun a b => n (a, b)) μ := by
  classical
  have := hμ.prob
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp _ => ?_
    have e : ∀ᵐ w ∂μ, (if ∀ s ≤ (0 : ℝ≥0), 0 < p.1 + w.val s then n (p.1 + w.val 0, p.2 - (0 : ℝ≥0)) else 0) = n (p.1, p.2) :=
      hμ.levy.zero.mono fun w hw => by
        have hw : w.val 0 = 0 := hw
        rw [ite_eq_left fun s hs => ?_]
        · simp [hw]
        · rw [nonpos_iff_eq_zero.1 hs, hw, add_zero]; exact hp.1
    rw [lintegral_congr_ae e]; simp
  have h1 := harm_dyadic hμ hQ hac hL hn key ht
  rw [qu_eq, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)] at h1
  have h2 : ∀ᵐ p : ℝ × ℝ, ∀ᵐ w ∂μ, okAll t w p.1 ↔ ∀ s ≤ t, 0 < p.1 + w.val s :=
    Measure.quasiMeasurePreserving_fst.ae (ok_strict hμ ht)
  have h3 := (measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) ((0 : ℝ), (t : ℝ))).quasiMeasurePreserving.ae h1
  rw [S41.quadrant, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
  filter_upwards [h2, h3] with p h2 h3 hp hlt
  have h4 := h3 ⟨by simpa using hp.1, by simpa using hlt⟩
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_add_cancel, hh] at h4
  refine h4.trans (lintegral_congr_ae (h2.mono fun w hw => ?_))
  simp only [hw]

end CriticalFK.P454
