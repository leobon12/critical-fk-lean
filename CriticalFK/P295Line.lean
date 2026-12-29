import CriticalFK.S45Statements

/-! # P295: the identity on one line (Step D of U1) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace CriticalFK.P295

/-- Increments over a grid. -/
lemma grid_sum {G : ℝ → ℂ} {m : ℝ → ℝ≥0∞} {p h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (H : ∀ k < N, ‖G (p + (k + 1 : ℕ) * h) - G (p + k * h)‖ₑ ≤
      ∫⁻ t in Ioc (p + k * h) (p + (k + 1 : ℕ) * h), m t) :
    ‖G (p + N * h) - G p‖ₑ ≤ ∫⁻ t in Ioc p (p + N * h), m t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih fun k hk => H k (by omega)
    have h2 := H N (by omega)
    have hle : p + N * h ≤ p + (N + 1 : ℕ) * h := by push_cast; nlinarith
    have hle0 : p ≤ p + N * h := by have : 0 ≤ N * h := by positivity
                                    linarith
    have hu : Ioc p (p + (N + 1 : ℕ) * h) = Ioc p (p + N * h) ∪ Ioc (p + N * h) (p + (N + 1 : ℕ) * h) :=
      (Ioc_union_Ioc_eq_Ioc hle0 hle).symm
    rw [hu, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    calc ‖G (p + (N + 1 : ℕ) * h) - G p‖ₑ
        = ‖(G (p + N * h) - G p) + (G (p + (N + 1 : ℕ) * h) - G (p + N * h))‖ₑ := by congr 1; ring
      _ ≤ _ := (enorm_add_le _ _).trans (add_le_add h1 h2)

/-- One cell of the grid. -/
lemma cell {f ψ : ℝ → ℂ} {E : Set ℝ} {p q ε a b : ℝ} (hψ : Integrable ψ)
    (hd : ∀ t ∈ Icc p q, t ∉ E → HasDerivAt f (ψ t) t) {W : ℝ → ℝ≥0∞}
    (hW : ∀ t ∈ Icc p q, (E ∩ ball t ε).Nonempty → ∀ x ∈ ball t ε, ∀ y ∈ ball t ε, edist (f x) (f y) ≤ W t)
    (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q) (h1 : b - a < ε) (h2 : ε ≤ 3 * (b - a)) :
    ‖(f b - ∫ t in p..b, ψ t) - (f a - ∫ t in p..a, ψ t)‖ₑ ≤
      ∫⁻ t in Ioc a b, (3 * (ENNReal.ofReal ε)⁻¹ * W t + (thickening ε E).indicator (fun t => ‖ψ t‖ₑ) t) := by
  have hε : 0 < ε := by linarith
  have hI : (f b - ∫ t in p..b, ψ t) - (f a - ∫ t in p..a, ψ t) = (f b - f a) - ∫ t in a..b, ψ t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := p) (b := a) (c := b)
      hψ.intervalIntegrable hψ.intervalIntegrable]
    ring
  rw [hI]
  by_cases hE : (E ∩ Icc a b).Nonempty
  · obtain ⟨e, heE, hea⟩ := hE
    have hnear : ∀ t ∈ Ioc a b, e ∈ ball t ε := fun t ht => by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hea.1, hea.2, ht.1, ht.2]
    have hth : ∀ t ∈ Ioc a b, t ∈ thickening ε E := fun t ht =>
      mem_thickening_iff.2 ⟨e, heE, mem_ball'.1 (hnear t ht)⟩
    have hc1 : (1 : ℝ≥0∞) ≤ 3 * (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (b - a) := by
      have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [e3, ← ENNReal.ofReal_inv_of_pos hε, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 3 * ε⁻¹ * (b - a) = (3 * (b - a)) / ε by ring, le_div_iff₀ hε]
      linarith
    have hA : ‖f b - f a‖ₑ ≤ ∫⁻ t in Ioc a b, 3 * (ENNReal.ofReal ε)⁻¹ * W t := by
      calc ‖f b - f a‖ₑ ≤ (3 * (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (b - a)) * ‖f b - f a‖ₑ :=
            le_mul_of_one_le_left zero_le hc1
        _ = ∫⁻ _ in Ioc a b, 3 * (ENNReal.ofReal ε)⁻¹ * ‖f b - f a‖ₑ := by
            rw [setLIntegral_const, Real.volume_Ioc]; ring
        _ ≤ _ := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul_right ?_ _
            rw [← edist_eq_enorm_sub]
            refine hW t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨e, heE, hnear t ht⟩ b ?_ a ?_ <;>
            · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hB : ‖∫ t in a..b, ψ t‖ₑ ≤ ∫⁻ t in Ioc a b, (thickening ε E).indicator (fun t => ‖ψ t‖ₑ) t := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      rw [indicator_of_mem (hth t ht)]
    rw [lintegral_add_right' _ ((hψ.aestronglyMeasurable.enorm.indicator
      isOpen_thickening.measurableSet).restrict)]
    exact enorm_sub_le.trans (add_le_add hA hB)
  · have hz : ∫ t in a..b, ψ t = f b - f a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hψ.intervalIntegrable
      rw [uIcc_of_le hab.le] at ht
      exact hd t ⟨hpa.trans ht.1, ht.2.trans hbq⟩ fun htE => hE ⟨t, htE, ht⟩
    rw [hz, sub_self, enorm_zero]
    exact zero_le

/-- **The identity on one line.** `f` has the derivative `ψ` off the closed set `E`, `ψ` is integrable and zero on `E`,
and the oscillations of `f` near `E` have small means along a sequence of scales. -/
theorem line_id {f ψ : ℝ → ℂ} {E : Set ℝ} (hE : IsClosed E) {p q : ℝ} (hpq : p < q) (hψ : Integrable ψ)
    (hψE : ∀ t ∈ E, ψ t = 0) (hd : ∀ t ∈ Icc p q, t ∉ E → HasDerivAt f (ψ t) t) {W : ℕ → ℝ → ℝ≥0∞}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hW : ∀ n, ∀ t ∈ Icc p q, (E ∩ ball t (ε n)).Nonempty →
      ∀ x ∈ ball t (ε n), ∀ y ∈ ball t (ε n), edist (f x) (f y) ≤ W n t)
    (hs : ∀ η > (0 : ℝ≥0∞), ∃ᶠ n in atTop, (ENNReal.ofReal (ε n))⁻¹ * ∫⁻ t in Icc p q, W n t ≤ η) :
    f q - f p = ∫ t in p..q, ψ t := by
  set G : ℝ → ℂ := fun x => f x - ∫ t in p..x, ψ t with hG
  suffices h : ‖G q - G p‖ₑ = 0 by
    rw [enorm_eq_zero, hG] at h
    simp only [intervalIntegral.integral_same, sub_zero] at h
    linear_combination h
  -- the second error term
  have hdom : Tendsto (fun n => ∫⁻ t in Ioc p q, (thickening (ε n) E).indicator (fun t => ‖ψ t‖ₑ) t) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ t in Ioc p q, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun t => ‖ψ t‖ₑ) (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (hψ.aestronglyMeasurable.enorm.indicator isOpen_thickening.measurableSet).restrict
    · exact Eventually.of_forall fun t => indicator_le_self _ _ t
    · exact ((setLIntegral_le_lintegral _ _).trans_lt hψ.hasFiniteIntegral).ne
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ E
      · refine tendsto_const_nhds.congr fun n => ?_
        by_cases hc : t ∈ thickening (ε n) E
        · rw [indicator_of_mem hc, hψE t ht, enorm_zero]
        · rw [indicator_of_notMem hc]
      · obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hE.isOpen_compl t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hε0.eventually (gt_mem_nhds hr)] with n hn
        rw [indicator_of_notMem]
        intro hc
        obtain ⟨e, he, hte⟩ := mem_thickening_iff.1 hc
        exact hrE (mem_ball'.2 (hte.trans hn)) he
  -- the estimate at one scale
  have hmain : ∀ n, ε n < q - p → ‖G q - G p‖ₑ ≤ 3 * ((ENNReal.ofReal (ε n))⁻¹ * ∫⁻ t in Icc p q, W n t) +
      ∫⁻ t in Ioc p q, (thickening (ε n) E).indicator (fun t => ‖ψ t‖ₑ) t := by
    intro n hn
    have h0 := hε n
    have hl : 0 < q - p := sub_pos.2 hpq
    set N : ℕ := ⌈2 * (q - p) / ε n⌉₊ with hN
    have hN1 : 2 * (q - p) / ε n ≤ N := Nat.le_ceil _
    have hN2 : (N : ℝ) < 2 * (q - p) / ε n + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ h0] at hN1
    have hN2' : (N : ℝ) * ε n < 3 * (q - p) := by
      have := mul_lt_mul_of_pos_right hN2 h0
      rw [add_mul, div_mul_cancel₀ _ h0.ne'] at this
      linarith
    have hNpos : (0 : ℝ) < N := by
      by_contra hc
      have : (N : ℝ) * ε n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h0.le
      linarith
    set h : ℝ := (q - p) / N with hh
    have hNh : (N : ℝ) * h = q - p := by rw [hh]; field_simp
    have hhpos : 0 < h := by positivity
    have hh1 : h < ε n := by rw [hh, div_lt_iff₀ hNpos]; linarith
    have hh2 : ε n ≤ 3 * h := by
      rw [hh, ← mul_div_assoc, le_div_iff₀ hNpos]; linarith
    have hq : p + N * h = q := by rw [hNh]; ring
    have key := grid_sum (G := G) (p := p)
      (m := fun t => 3 * (ENNReal.ofReal (ε n))⁻¹ * W n t +
        (thickening (ε n) E).indicator (fun t => ‖ψ t‖ₑ) t) hhpos.le N (fun k hk => by
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have hbq : p + (k + 1 : ℕ) * h ≤ q := by
        rw [← hq]; have := mul_le_mul_of_nonneg_right hk' hhpos.le; linarith
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have hdiff : (p + (k + 1 : ℕ) * h) - (p + k * h) = h := by push_cast; ring
      exact cell hψ hd (hW n) (by linarith) (by linarith) hbq (by rw [hdiff]; exact hh1)
        (by rw [hdiff]; exact hh2))
    rw [hq, lintegral_add_right' _ ((hψ.aestronglyMeasurable.enorm.indicator
      isOpen_thickening.measurableSet).restrict)] at key
    refine key.trans (add_le_add_left ?_ _)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h0).ne')), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set Ioc_subset_Icc_self) _) _
  -- conclusion
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
  have hη' : (0 : ℝ≥0∞) < η / 6 := ENNReal.div_pos (by exact_mod_cast hη.ne') (by norm_num)
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos (by exact_mod_cast hη.ne') (by norm_num)
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hs _ hη').and_eventually ((hdom.eventually (ge_mem_nhds hη2)).and
    (hε0.eventually (gt_mem_nhds (sub_pos.2 hpq))))).exists
  refine (hmain n hn3).trans ((add_le_add (mul_le_mul_right hn1 3) hn2).trans ?_)
  rw [zero_add]
  have h36 : 3 * ((η : ℝ≥0∞) / 6) = η / 2 := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  rw [h36, ENNReal.add_halves]

end CriticalFK.P295
