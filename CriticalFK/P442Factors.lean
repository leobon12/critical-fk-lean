import CriticalFK.P442Ring
import CriticalFK.P393

/-! U7.7a, smooth factors, and L7.8, end points. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P442
open S08 P161

/-- L7.8, end point part. -/
theorem L7_8_endpoints_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S12.L7_8_endpoints :=
  P33.L7_8_endpoints_of (P393.logTail_of h1)

lemma smooth_of (h1 : S03.E3_3) : S03.U3_smooth := by
  have hd := P75.U3_criticalDisk_of h1
  exact P82.U3_smooth_of (P77.U3_endpoint_of (P76.U3_hilbertSetup_of
    (P76.U3_resolvent_of hd h1)) hd) hd

/-- The normalizer of the tilted ring is half the gasket weight. -/
lemma normalizer_eq (h1 : S03.E3_3) {k : ℕ} (hk : 1 ≤ k) :
    (∑' runs : List ℕ, ringMass S03.f k runs).toReal = S03.gTilde k / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : ENNReal.ofReal (S03.gTilde (m + 1)) = 2 * ringTotal S03.f (m + 1) := gTilde_eq h1 m
  have h0 : 0 ≤ S03.gTilde (m + 1) := by
    unfold S03.gTilde S03.g
    exact mul_nonneg (pow_nonneg P33.cStar_nonneg _) ENNReal.toReal_nonneg
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
  change (ringTotal S03.f (m + 1)).toReal = _
  linarith

lemma normalizer_limit (h1 : S03.E3_3) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ k ≥ N,
    |(∑' runs : List ℕ, ringMass S03.f k runs).toReal / S03.f k - 1| < ε := by
  obtain ⟨C, P, hC, hP, H⟩ := (smooth_of h1).1
  have h2 : Tendsto (fun k : ℕ => C / 2 / √(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_lt_const hε)
  refine ⟨max N P, fun k hk => ?_⟩
  have hkP : P ≤ k := (le_max_right _ _).trans hk
  have hf := f_pos h1 k
  rw [normalizer_eq h1 (hP.trans hkP)]
  refine lt_of_le_of_lt ?_ (hN k ((le_max_left _ _).trans hk))
  have e : S03.gTilde k / 2 / S03.f k - 1 = (S03.gTilde k - 2 * S03.f k) / (2 * S03.f k) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * S03.f k), div_le_iff₀ (by positivity)]
  refine (H k hkP).2.trans (le_of_eq ?_)
  ring

/-- Ratio limit along pairs of comparable perimeters. -/
lemma ratio_limit (h1 : S03.E3_3) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun p : ℕ × ℕ => S03.f p.2 / S03.f p.1 - ((p.1 : ℝ) / p.2) ^ 2)
      ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | q⁻¹ ≤ (p.1 : ℝ) / p.2 ∧ (p.1 : ℝ) / p.2 ≤ q}) (𝓝 0) := by
  set F := (atTop ×ˢ atTop : Filter (ℕ × ℕ)) ⊓
    𝓟 {p : ℕ × ℕ | q⁻¹ ≤ (p.1 : ℝ) / p.2 ∧ (p.1 : ℝ) / p.2 ≤ q} with hF
  have hq0 : 0 < q := by linarith
  have t1 : Tendsto (fun p : ℕ × ℕ => p.1) F atTop := tendsto_fst.mono_left inf_le_left
  have t2 : Tendsto (fun p : ℕ × ℕ => p.2) F atTop := tendsto_snd.mono_left inf_le_left
  have hw : ∀ᶠ p : ℕ × ℕ in F, q⁻¹ ≤ (p.1 : ℝ) / p.2 ∧ (p.1 : ℝ) / p.2 ≤ q :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  have hc := (P75.U3_criticalDisk_of h1).2.1
  set A : ℕ → ℝ := fun p => Real.pi ^ 2 * (p : ℝ) ^ 2 * S03.f p / (8 * Real.log p) with hA
  have tl : Tendsto (fun p : ℕ × ℕ => Real.log p.1) F atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp t1)
  have b1 : Tendsto (fun p : ℕ × ℕ => Real.log p.2 / Real.log p.1) F (𝓝 1) := by
    have h0 : Tendsto (fun p : ℕ × ℕ => Real.log q / Real.log p.1) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop tl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hw, tl.eventually_gt_atTop 0, t1.eventually_ge_atTop 1,
      t2.eventually_ge_atTop 1] with p hp h3 h4 h5
    have h4' : (0 : ℝ) < p.1 := by exact_mod_cast h4
    have h5' : (0 : ℝ) < p.2 := by exact_mod_cast h5
    have e : Real.log p.2 / Real.log p.1 - 1 = -Real.log ((p.1 : ℝ) / p.2) / Real.log p.1 := by
      rw [Real.log_div h4'.ne' h5'.ne']; field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos h3]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) h3.le
    · rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hp.1
    · exact Real.log_le_log (by positivity) hp.2
  have b2 : Tendsto (fun p : ℕ × ℕ => A p.2 / A p.1 * (Real.log p.2 / Real.log p.1) - 1) F
      (𝓝 0) := by
    have := (((hc.comp t2).div (hc.comp t1) one_ne_zero).mul b1).sub_const 1
    simpa using this
  have b3 : Tendsto (fun p : ℕ × ℕ => q ^ 2 *
      |A p.2 / A p.1 * (Real.log p.2 / Real.log p.1) - 1|) F (𝓝 0) := by
    simpa using b2.abs.const_mul (q ^ 2)
  refine squeeze_zero_norm' ?_ b3
  filter_upwards [hw, tl.eventually_gt_atTop 0, t1.eventually_ge_atTop 1,
    t2.eventually_ge_atTop 2] with p hp h3 h4 h5
  have h4' : (0 : ℝ) < p.1 := by exact_mod_cast h4
  have h5' : (0 : ℝ) < p.2 := by exact_mod_cast (by omega : 0 < p.2)
  have h6 : 0 < Real.log p.2 := Real.log_pos (by exact_mod_cast h5)
  have f1 := f_pos h1 p.1
  have f2 := f_pos h1 p.2
  have hpi := Real.pi_pos
  have e : S03.f p.2 / S03.f p.1 - ((p.1 : ℝ) / p.2) ^ 2 = ((p.1 : ℝ) / p.2) ^ 2 *
      (A p.2 / A p.1 * (Real.log p.2 / Real.log p.1) - 1) := by
    simp only [hA]; field_simp
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact hp.2

/-- U7.7a, smooth factors. -/
theorem U7_7a_factors_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S12.U7_7a_factors := by
  intro a A ε ha hA hε
  have hA0 : 0 < A := ha.trans hA
  have hq : 1 ≤ A / a := (one_le_div ha).2 hA.le
  obtain ⟨N, hN⟩ := normalizer_limit h1 hε
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 (ratio_limit h1 hq)).eventually_lt_const hε
  rw [eventually_inf_principal, prod_atTop_atTop_eq, eventually_atTop] at h
  obtain ⟨⟨N1, N2⟩, H⟩ := h
  refine ⟨(max N (max N1 N2) : ℕ) / a, fun P hP hP1 k l hk hl => ?_⟩
  have hP0 : 0 < P := by linarith
  have big : ∀ m : ℕ, (m : ℝ) / P ∈ Icc a A → max N (max N1 N2) ≤ m := by
    intro m hm
    have h2 := (le_div_iff₀ hP0).1 hm.1
    have h3 := (div_le_iff₀ ha).1 hP
    exact_mod_cast (by linarith : ((max N (max N1 N2) : ℕ) : ℝ) ≤ m)
  have hk' := big k hk
  have hl' := big l hl
  refine ⟨f_pos h1 k, f_pos h1 l, ?_, hN k ((le_max_left _ _).trans hk')⟩
  have hl0 : 0 < (l : ℝ) / P := ha.trans_le hl.1
  have e : (k : ℝ) / l = ((k : ℝ) / P) / ((l : ℝ) / P) := by field_simp
  have := H (k, l) ⟨by simp only [max_le_iff] at hk'; omega, by simp only [max_le_iff] at hl'; omega⟩ (by
    simp only [mem_ofPred_eq, inv_div]
    rw [e]
    exact ⟨div_le_div₀ (ha.le.trans hk.1) hk.1 hl0 hl.2, div_le_div₀ hA0.le hk.2 ha hl.1⟩)
  simpa using this

end CriticalFK.P442
