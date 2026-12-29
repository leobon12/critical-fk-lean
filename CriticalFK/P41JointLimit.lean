import CriticalFK.P41Tail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma measurable_brownQInf (a : ℝ) : Measurable (brownQInf a) :=
  Measurable.iInf fun n : ℕ => measurable_brownQ 0 a (a + n)

lemma brownQInf_nonneg {a : ℝ} (ha : 0 ≤ a) (R : ℝ) : 0 ≤ brownQInf a R := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact brownQ_nonneg le_rfl ha (le_add_of_nonneg_right (Nat.cast_nonneg n))

lemma brownQInf_le {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (n : ℕ) :
    brownQInf a R ≤ brownQ 0 a (a + n) R := by
  apply csInf_le ?_ (mem_range_self n)
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact brownQ_nonneg le_rfl ha (le_add_of_nonneg_right (Nat.cast_nonneg m))

lemma brownQInf_eq_zero {a R : ℝ} (ha : 0 < a) (hR : R ≤ 0) : brownQInf a R = 0 := by
  apply le_antisymm _ (brownQInf_nonneg ha.le R)
  exact (brownQInf_le ha.le R 0).trans (le_of_eq (brownQ_eq_zero ha (by simp) hR))

lemma brownQInf_bound {a : ℝ} (ha : 0 < a) (R : ℝ) :
    brownQInf a R ≤ 2 * max 0 R := by
  rcases le_or_gt R 0 with hR | hR
  · rw [brownQInf_eq_zero ha hR, max_eq_left hR]
    norm_num
  · rw [max_eq_right hR.le]
    exact (brownQInf_le ha.le R 0).trans (brownQ_le ⟨le_rfl, by norm_num⟩ ha (by simp) hR.le)

lemma tendsto_brownQ_nat {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Tendsto (fun n : ℕ => brownQ 0 a (a + n) R) atTop (𝓝 (brownQInf a R)) := by
  apply tendsto_atTop_ciInf
  · intro n m hnm
    apply brownQ_antitone (δ := 0) (a := a) (R := R) le_rfl ha
    · change a ≤ a + (n : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · change a ≤ a + (m : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]
  · refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact brownQ_nonneg le_rfl ha.le (le_add_of_nonneg_right (Nat.cast_nonneg m))

lemma brownQInf_tail (h : S31.B3_UniformTail) {a R C v : ℝ} (ha : 1 ≤ a) (hR : 0 ≤ R)
    (hv : 2 * a + 2 ≤ v)
    (hC : ∀ T ≥ v, |brownQ 0 a T R - brownQ 0 a v R| ≤ C) :
    |brownQInf a R - brownQ 0 a v R| ≤ C := by
  have ht := (tendsto_brownQ_nat (a := a) (by linarith) R).sub_const (brownQ 0 a v R)
  apply le_of_tendsto ht.abs
  have hnat : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop v)] with n hn
  exact hC _ hn

/-- B3: the two parameters approach their limits independently. -/
theorem jointLimit_of_uniformTail (h : S31.B3_UniformTail) : S31.B3_JointLimit := by
  intro a ha
  refine ⟨measurable_brownQInf a, ?_⟩
  intro R
  refine ⟨brownQInf_nonneg (by linarith) R, brownQInf_bound (by linarith) R, ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [brownQInf_eq_zero (by linarith) hR]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_ge_atTop a).prod_inr (𝓝[Icc 0 1] (0 : ℝ))] with p hp
    exact (brownQ_eq_zero (by linarith) hp hR).symm
  obtain ⟨C, hC, htail⟩ := h.2.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdec : Tendsto (fun v : ℝ => C * (1 + R) * v ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
    have hd := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (C * (1 + R))
    simpa only [neg_div, mul_zero] using hd
  have hsmall := hdec.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))
  obtain ⟨v, hv, hvsmall⟩ := ((eventually_ge_atTop (2 * a + 2)).and hsmall).exists
  have hav : a < v := by linarith
  have hinf : |brownQInf a R - brownQ 0 a v R| ≤ C * (1 + R) * v ^ (-1 / 8 : ℝ) :=
    brownQInf_tail h ha hR.le hv (fun T hT => htail a ha v hv T hT 0 ⟨le_rfl, by norm_num⟩ R hR.le)
  have hfin := (Metric.tendsto_nhds.mp (h.2.1 a ha v hav R hR.le)) (ε / 3) (by linarith)
  have he := (hfin.and self_mem_nhdsWithin).prod_mk (eventually_ge_atTop v)
  filter_upwards [he] with p hp
  have ht := htail a ha v hv p.2 hp.2 p.1 hp.1.2 R hR.le
  rw [Real.dist_eq] at hp ⊢
  have habs := abs_add_three (brownQ p.1 a p.2 R - brownQ p.1 a v R)
    (brownQ p.1 a v R - brownQ 0 a v R) (brownQ 0 a v R - brownQInf a R)
  have hid : brownQ p.1 a p.2 R - brownQ p.1 a v R +
      (brownQ p.1 a v R - brownQ 0 a v R) + (brownQ 0 a v R - brownQInf a R) =
      brownQ p.1 a p.2 R - brownQInf a R := by ring
  rw [hid, abs_sub_comm (brownQ 0 a v R) (brownQInf a R)] at habs
  linarith [hp.1.1]

end CriticalFK.P41
