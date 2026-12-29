import CriticalFK.P432Beta

/-! P432, part 22: the two factors at `t = 1` are finite; the first one is positive if `M` is large. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

theorem root_fin (K : ℝ) : ∫⁻ T in Ioo 0 K, ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) < ⊤ := by
  rcases le_or_gt K 0 with h | h
  · rw [Ioo_eq_empty (not_lt.2 h)]; simp
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := K) (r := (-(1 / 2) : ℝ)) (by norm_num)).1
  exact (h1.mono_set Ioo_subset_Ioc_self).lintegral_lt_top

theorem short_fin (hG : Ok3 G) (K : ℝ) : ∫⁻ r, (if tl hG .right (plainBeads 2 r) < K then 1 else 0) ∂D1 < ⊤ := by
  have mg : Measurable fun T : ℝ => if T < K then (1 : ℝ≥0∞) else 0 := mite measurableSet_Iio measurable_const
  rw [len_law hG .right mg]
  refine ENNReal.mul_lt_top (ka_fin _) (lt_of_le_of_lt ?_ (root_fin K))
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun T => ?_
  by_cases h : 0 < T
  · by_cases h' : T < K
    · rw [indicator_of_mem (show T ∈ Ioi (0 : ℝ) from h), indicator_of_mem (show T ∈ Ioo 0 K from ⟨h, h'⟩), ite_eq_left h', mul_one]
    · rw [indicator_of_mem (show T ∈ Ioi (0 : ℝ) from h), ite_eq_right h', mul_zero]; exact zero_le
  · rw [indicator_of_notMem (show T ∉ Ioi (0 : ℝ) from h)]; exact zero_le

theorem Ax_fin (hG : Ok3 G) (M : ℝ) : Ax hG M 1 < ⊤ := by
  rw [Ax_eq hG M one_pos]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ka_fin _)) be_fin) (lt_of_le_of_lt (lintegral_mono fun r => ?_) (short_fin hG (M * 1)))
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd h1.2 h2, zero_le, le_rfl]

theorem Ax_pos (hG : Ok3 G) : ∃ M : ℝ, 0 < M ∧ 0 < Ax hG M 1 := by
  by_contra! H
  have mL := (measurable_tl hG .left).comp (measurable_plainBeads 2)
  have mR := (measurable_tl hG .right).comp (measurable_plainBeads 2)
  have h1 : ∀ n : ℕ, ∀ᵐ r ∂D1, ¬(1 < tl hG .left (plainBeads 2 r) ∧ tl hG .right (plainBeads 2 r) < n + 1) := fun n => by
    have h := le_antisymm (H (n + 1) (by positivity)) zero_le
    rw [Ax_eq hG _ one_pos, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ (ka_pos _).ne') be_pos.ne')] at h
    have m : Measurable fun r : RawChain HField => if 1 < tl hG .left (plainBeads 2 r) ∧ tl hG .right (plainBeads 2 r) < (n + 1 : ℝ) * 1 then (1 : ℝ≥0∞) else 0 :=
      mite (mand (measurableSet_lt measurable_const mL) (measurableSet_lt mR measurable_const)) measurable_const
    filter_upwards [(lintegral_eq_zero_iff m).1 h] with r hr k
    rw [mul_one] at hr
    exact one_ne_zero ((ite_eq_left k).symm.trans hr)
  have h2 : ∀ᵐ r ∂D1, ¬(1 < tl hG .left (plainBeads 2 r)) := (ae_all_iff.2 h1).mono fun r hr k => by
    obtain ⟨n, hn⟩ := exists_nat_gt (tl hG .right (plainBeads 2 r))
    exact hr n ⟨k, by linarith⟩
  have mg : Measurable fun T : ℝ => if 1 < T then (1 : ℝ≥0∞) else 0 := mite measurableSet_Ioi measurable_const
  have h3 := len_law hG .left mg
  have h4 : ∫⁻ r, (if 1 < tl hG .left (plainBeads 2 r) then (1 : ℝ≥0∞) else 0) ∂D1 = 0 :=
    (lintegral_congr_ae (h2.mono fun r hr => ite_eq_right hr)).trans lintegral_zero
  rw [h4] at h3
  have h5 := (mul_eq_zero.1 h3.symm).resolve_left (ka_pos _).ne'
  have m5 : Measurable fun T : ℝ => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * if 1 < T then (1 : ℝ≥0∞) else 0 :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul mg
  have h6 := (lintegral_eq_zero_iff m5).1 h5
  have h7 : ∀ᵐ T ∂(volume : Measure ℝ), T ∈ Ioi (0 : ℝ) → ¬ 1 < T := ((ae_restrict_iff' measurableSet_Ioi).1 h6).mono fun T hT h0 k => by
    have : ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * (if 1 < T then (1 : ℝ≥0∞) else 0) = 0 := hT h0
    rw [ite_eq_left k, mul_one] at this
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h0 _)).ne' this
  have h8 : volume (Ioi (1 : ℝ)) = 0 := measure_mono_null (fun T (hT : 1 < T) => fun h => h (show (0 : ℝ) < T from lt_trans one_pos hT) hT) h7
  rw [Real.volume_Ioi] at h8
  exact ENNReal.top_ne_zero h8

/-! ## The second factor -/

theorem tail_fin {K : ℝ} (hK : 0 < K) : ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal (min l K) < ⊤ := by
  have h1 : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal (min l K) ≤
      (Ioo 0 (K + 1)).indicator (fun l => ENNReal.ofReal (l ^ (-(1 / 2) : ℝ))) l + ENNReal.ofReal K * (Ioi K).indicator (fun l => ENNReal.ofReal (l ^ (-(3 / 2) : ℝ))) l := by
    intro l hl
    have hl : 0 < l := hl
    rcases le_or_gt l K with h | h
    · rw [indicator_of_mem (show l ∈ Ioo 0 (K + 1) from ⟨hl, by linarith⟩), min_eq_left h, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
      refine le_trans (le_of_eq ?_) le_self_add
      congr 1
      nth_rewrite 2 [← Real.rpow_one l]
      rw [← Real.rpow_add hl]; norm_num
    · rw [indicator_of_mem (show l ∈ Ioi K from h), min_eq_right h.le, mul_comm]
      exact le_add_self
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi h1) (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_)
  have m1 : Measurable fun l : ℝ => (Ioo 0 (K + 1)).indicator (fun l => ENNReal.ofReal (l ^ (-(1 / 2) : ℝ))) l :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioo
  have m2 : Measurable fun l : ℝ => (Ioi K).indicator (fun l => ENNReal.ofReal (l ^ (-(3 / 2) : ℝ))) l :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi
  rw [lintegral_add_left m1, lintegral_const_mul _ m2, lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioi]
  exact ENNReal.add_lt_top.2 ⟨root_fin _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrableOn_Ioi_rpow_of_lt (by norm_num) hK).lintegral_lt_top⟩

theorem min_fin {K : ℝ} (hK : 0 < K) : ∫⁻ h, ENNReal.ofReal (min (rl .right h) K) ∂D3 < ⊤ := by
  have w : S41.beadWeight 2 = 3 := by norm_num [S41.beadWeight]
  have mF : Measurable fun h : HField => ENNReal.ofReal (min (rl .right h) K) := ((measurable_rl .right).min measurable_const).ennreal_ofReal
  have h1 := P280.lint_bead (W := S41.beadWeight) (Or.inr rfl) P291.near_two .right mF
  have h2 := P280.len_moment (W := S41.beadWeight) (Or.inr rfl) P291.near_two .right
  have h3 := (P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two .right).1
  rw [w] at h1 h2 h3
  rw [h1]
  rw [S41.rate_two_three] at h2 ⊢
  have e : ∀ᵐ ω ∂S41.noise, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (len 2 .right (S41.beadShape 2 3 ω) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (min (rl .right (S41.setLen 2 .right l (S41.beadShape 2 3 ω))) K)) =
      len 2 .right (S41.beadShape 2 3 ω) ^ (1 / 2 : ℝ) * ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal (min l K) := by
    filter_upwards [h3] with ω hω
    have m : Measurable fun l : ℝ => ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal (min l K) :=
      ((measurable_id.pow_const _).ennreal_ofReal).mul (measurable_id.min measurable_const).ennreal_ofReal
    rw [← lintegral_const_mul _ m]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    have hl : 0 < l := hl
    have e1 : rl .right (S41.setLen 2 .right l (S41.beadShape 2 3 ω)) = l := by
      unfold rl; rw [P280.len_setLen_self two_pos hω.1 hω.2 hl, ENNReal.toReal_ofReal hl.le]
    simp only [e1]
    rw [show (-1 - 1 / 2 : ℝ) = -(3 / 2) by norm_num, div_self two_ne_zero, one_mul]
    exact mul_left_comm _ _ _
  rw [lintegral_congr_ae e, lintegral_mul_const' _ _ (tail_fin hK).ne]
  exact ENNReal.mul_lt_top h2 (tail_fin hK)

theorem ww_int (u : ℝ) : ∫⁻ t in Ioo (1 : ℝ) 2, ww (u - t) ≤ (∫⁻ T in Ioo (0 : ℝ) 1, ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) + 1 := by
  have h1 : ∀ v : ℝ, ww v ≤ (Ioo (0 : ℝ) 1).indicator (fun T => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) v + 1 := fun v => by
    unfold ww
    by_cases h : 0 < v
    · rw [ite_eq_left h]
      by_cases h' : v < 1
      · rw [indicator_of_mem (show v ∈ Ioo (0 : ℝ) 1 from ⟨h, h'⟩)]; exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [ENNReal.ofReal_le_one]
        exact Real.rpow_le_one_of_one_le_of_nonpos (not_lt.1 h') (by norm_num)
    · rw [ite_eq_right h]; exact zero_le
  have m1 : Measurable ((Ioo (0 : ℝ) 1).indicator fun T => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioo
  refine (lintegral_mono fun t => h1 (u - t)).trans ?_
  have m2 : Measurable fun t : ℝ => (Ioo (0 : ℝ) 1).indicator (fun T => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) (u - t) := m1.comp (measurable_const.sub measurable_id)
  rw [lintegral_add_left m2]
  refine add_le_add ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
  · rw [lintegral_sub_left_eq_self (μ := volume) ((Ioo (0 : ℝ) 1).indicator fun T => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) u, lintegral_indicator measurableSet_Ioo]
  · rw [setLIntegral_const, Real.volume_Ioo]; norm_num

theorem ll_le {M a b t : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (ht : t < 2) :
    ll M (a, b, t) ≤ (if a < M * 2 then 1 else 0) * ENNReal.ofReal (min b (M * 2)) := by
  unfold ll
  have h1 : M * t ≤ M * 2 := mul_le_mul_of_nonneg_left ht.le hM.le
  by_cases h : a < M * 2
  · rw [ite_eq_left h, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    show min (a + b) (M * t) - a ≤ _
    rcases min_cases (a + b) (M * t) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> refine le_min ?_ ?_ <;> linarith
  · rw [ite_eq_right h, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    show min (a + b) (M * t) - a ≤ 0
    have := min_le_right (a + b) (M * t)
    linarith [not_lt.1 h]

theorem Ac_fin (hG : Ok3 G) {M : ℝ} (hM : 0 < M) : Ac hG M 1 < ⊤ := by
  set C := (∫⁻ T in Ioo (0 : ℝ) 1, ENNReal.ofReal (T ^ (-(1 / 2) : ℝ))) + 1 with hC
  have fC : C < ⊤ := ENNReal.add_lt_top.2 ⟨root_fin 1, ENNReal.one_lt_top⟩
  have mB := measurable_ac_body hG M
  have h1 : Ac hG M 1 ≤ ∫⁻ t in Ioo (1 : ℝ) 2, Ac hG M t := by
    have e : Ac hG M 1 = ∫⁻ _ in Ioo (1 : ℝ) 2, Ac hG M 1 := by rw [setLIntegral_const, Real.volume_Ioo]; norm_num
    rw [e]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [Ac_scale hG M (lt_trans one_pos ht.1)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow ht.1.le (by norm_num)
  refine lt_of_le_of_lt h1 ?_
  let B : RawChain HField → ℝ≥0∞ := fun r => if tl hG .right (plainBeads 2 r) < M * 2 then 1 else 0
  let D : HField → ℝ≥0∞ := fun h => ENNReal.ofReal (min (rl .right h) (M * 2))
  have mD : Measurable D := ((measurable_rl .right).min measurable_const).ennreal_ofReal
  have mBB : Measurable B := mite (measurableSet_lt ((measurable_tl hG .right).comp (measurable_plainBeads 2)) measurable_const) measurable_const
  have mb : Measurable fun q : ℝ × RawChain HField × HField => ww (tl hG .left (plainBeads 2 q.2.1) + rl .left q.2.2 - q.1) *
      ll M (tl hG .right (plainBeads 2 q.2.1), rl .right q.2.2, q.1) :=
    Measurable.comp (g := fun q : (ℝ × RawChain HField) × HField => ww (tl hG .left (plainBeads 2 q.1.2) + rl .left q.2 - q.1.1) *
        ll M (tl hG .right (plainBeads 2 q.1.2), rl .right q.2, q.1.1)) (f := fun q : ℝ × RawChain HField × HField => ((q.1, q.2.1), q.2.2)) mB
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have h2 : ∫⁻ t in Ioo (1 : ℝ) 2, Ac hG M t ≤ ∫⁻ r, ∫⁻ h, C * (B r * D h) ∂D3 ∂D1 := by
    refine le_trans (le_of_eq (swap₃ (volume.restrict (Ioo (1 : ℝ) 2)) D1 D3 mb)) (lintegral_mono fun r => lintegral_mono fun h => ?_)
    have mt : Measurable fun t : ℝ => ww (tl hG .left (plainBeads 2 r) + rl .left h - t) := measurable_ww.comp (measurable_const.sub measurable_id)
    calc _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, ww (tl hG .left (plainBeads 2 r) + rl .left h - t) * (B r * D h) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_right (ll_le hM ENNReal.toReal_nonneg ht.2) _
      _ = (∫⁻ t in Ioo (1 : ℝ) 2, ww (tl hG .left (plainBeads 2 r) + rl .left h - t)) * (B r * D h) := lintegral_mul_const _ mt
      _ ≤ C * (B r * D h) := mul_le_mul_left (ww_int _) _
  refine lt_of_le_of_lt h2 ?_
  have h3 : ∀ r, ∫⁻ h, C * (B r * D h) ∂D3 = C * (∫⁻ h, D h ∂D3) * B r := fun r => by
    rw [lintegral_const_mul _ (mD.const_mul _), lintegral_const_mul _ mD]; ring
  simp only [h3]
  rw [lintegral_const_mul _ mBB]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top fC (min_fin (by positivity))) (short_fin hG _)

end CriticalFK.P432
