import CriticalFK.P583Frame
import CriticalFK.P583Limit
import CriticalFK.P510

/-! P583, final theorems: `PlansValid_actual` (pp.200--202, 206--208) and
`PaymentSum_actual` ((11.18), pp.200, 209), both without hypotheses. -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P583
open CriticalFK.I01

/-- The sizes of one sequence, uniformly in the levels. -/
theorem scale_facts {ξ : ℝ} {e : S19.Exponents} {B Cb aPlus bMinus : ℝ} {d R : ℕ}
    (hR : 64 ≤ R) {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence (failureScales ξ e B Cb aPlus bMinus d R) s) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ j ≤ (S20.shellScales (failureScales ξ e B Cb aPlus bMinus d R) (s n)).J + 1,
      let S := S20.shellScales (failureScales ξ e B Cb aPlus bMinus d R) (s n)
      0 < S.r j ∧ M ≤ S.r j ∧ 1 ≤ S.r j ∧ 1 ≤ S.P j ∧ 0 ≤ Real.log (S.r 0) ∧
      e.delta / 2 * Real.log (S.r 0) ≤ Real.log (S.r j) := by
  have ha := P510.AddressScaleAdmissible_of _ s hs
  have hδ : 0 < e.delta := hs.1.1.2.2.2.2.2.1
  filter_upwards [P666.sequence_logs ha (by omega : 2 ≤ R) 1,
    P666.sequence_logs_large ha (by omega : 2 ≤ R) 1 (max M 7)] with n h1 h2 j hj
  obtain ⟨a1, a2, -⟩ := h1 j hj
  obtain ⟨-, b2⟩ := h2 j hj
  obtain ⟨-, -, a3⟩ := h1 0 (Nat.zero_le _)
  obtain ⟨-, b3⟩ := h2 0 (Nat.zero_le _)
  obtain ⟨c1, c2⟩ := large a1 (le_max_right _ _) b2
  have h7 : (7:ℝ) ≤ max M 7 := le_max_right _ _
  refine ⟨a1, (le_max_left _ _).trans c1, (by norm_num : (1:ℝ) ≤ 7).trans (h7.trans c1), c2,
    (by norm_num : (0:ℝ) ≤ 7).trans (h7.trans b3), ?_⟩
  exact (mul_le_mul_of_nonneg_left a3 (by positivity)).trans a2

theorem PlansValid_actual_of : CriticalFK.I01.PlansValid_actual := by
  intro ξ e B Cb aPlus bMinus _
  refine ⟨if 0 < e.delta then min 1 (e.delta/2) else 1, ?_, ?_, ?_⟩
  · split_ifs with h
    · exact lt_min one_pos (by linarith)
    · exact one_pos
  · split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  intro d R hR tolerance base slope r₀ _ h s K η hs hK _
  have hδ : 0 < e.delta := hs.1.1.2.2.2.2.2.1
  have hb : 0 < e.b := by
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hs.1.1
    change 1 < e.a at h8; change e.a < e.b at h9; linarith
  have hg : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  refine ⟨_, labelErr_uniform d hb hg hs.2.2.2.1 hK.2.1, ?_⟩
  filter_upwards [scale_facts hR hs r₀, hs.2.2.2.1.eventually_gt_atTop 0]
    with n hn hN interval φ hφ U hU
  intro f w hw δ c hc i
  have hT : 0 < f.scales.T := by
    have h0 := (hn 0 (Nat.zero_le _)).1
    rw [S21.r_zero] at h0
    exact h0
  obtain ⟨q, hq, hv, h1, h2, h3⟩ := family_facts hR hT δ c i
  have hlab : (d : ℝ) + 2 * (f.probes.card * d) ≤
      labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N :=
    labels_le hb hg hN (hK.1 n) rfl probes_card
  have hm := Finset.mem_filter.1 ((f.admissible w δ c).equivFin.symm i).2
  refine ⟨rfl, ?_, h1, h2, ?_, ?_⟩
  · refine planOf_valid hR (fun j hj => ⟨(hn j hj).2.1, ?_⟩)
      (fun j hj => (hn j (Nat.le_succ_of_le hj)).2.2.2.1) _ (Finset.mem_filter.1 hm.1).2 hm.2.1
    rw [ite_eq_left hδ]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hn j hj).2.2.2.2.1).trans
      (hn j hj).2.2.2.2.2
  · refine le_trans ?_ hlab
    have h4 : ((w.auxiliaries : ℕ) : ℝ) ≤ f.probes.card * d := by exact_mod_cast auxiliaries_le hw
    change ((w.auxiliaries : ℕ) : ℝ) ≤ _
    have h5 : (0:ℝ) ≤ f.probes.card * d := by positivity
    have h6 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · refine le_trans ?_ hlab
    have h4 : ((w.links : ℕ) : ℝ) ≤ f.probes.card * d := by exact_mod_cast links_le hw
    have h5 : (δ.1 : ℝ) + δ.2.2 ≤ d + 2 * w.links := by exact_mod_cast h3
    change (δ.1 : ℝ) + δ.2.2 ≤ _
    linarith

theorem PaymentSum_actual_of : CriticalFK.I01.PaymentSum_actual := by
  intro ξ e B Cb aPlus bMinus θ c₂ C₀ _ hθ hθ1 hc₂ hC₀ d R hR tolerance base slope ht h
    s K η hs hK _
  have hd : 0 < d := hs.1.2.2.2.2.2.2.1
  have hb : 0 < e.b := by
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hs.1.1
    change 1 < e.a at h8; change e.a < e.b at h9; linarith
  have hR1 : (1:ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hg1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : (64:ℝ) ≤ R := by exact_mod_cast hR
    linarith [Real.exp_one_lt_d9]
  have hg : 0 < Real.log R := by linarith
  have hx := labelErr_uniform d hb hg hs.2.2.2.1 hK.2.1
  have hρ : 0 ≤ (1 - (R:ℝ)^(-(1-θ)))⁻¹ := inv_nonneg.2
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg hR1 (by linarith : -(1-θ) < 0)])
  refine ⟨_, payErr_uniform (C₀ + 2^(d+1) * (2 + d * (1 - (R:ℝ)^(-(1-θ)))⁻¹ * (R + 9)) +
    tolerance) hx.2, ?_⟩
  have hexp : ∀ᶠ n in atTop, Real.exp (-(c₂ * Real.log R * K n)) ≤ (1/2:ℝ)^(2*d+1) := by
    have h1 : Tendsto (fun n => c₂ * Real.log R * (K n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hK.2.1).const_mul_atTop (mul_pos hc₂ hg)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [scale_facts hR hs 1, hs.2.2.2.1.eventually_gt_atTop 0, hexp,
    hx.2.eventually (ge_mem_nhds one_pos)] with n hn hN hq hx1 interval φ hφ U hU
  intro f w hw δ c hc
  have hT : 0 < f.scales.T := by
    have h0 := (hn 0 (Nat.zero_le _)).1
    rw [S21.r_zero] at h0
    exact h0
  have hN' : (0:ℝ) < (s n).N := by exact_mod_cast hN
  have hx0 : 0 < labelErr d e.b (Real.log R) (s n).N (K n) := by
    have h1 : (0:ℝ) < d := by exact_mod_cast hd
    unfold labelErr
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hlab : (d : ℝ) + 2 * (f.probes.card * d) ≤
      labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N :=
    labels_le hb hg hN (hK.1 n) rfl probes_card
  have hl : ((w.links : ℕ) : ℝ) ≤ f.probes.card * d := by exact_mod_cast links_le hw
  have hlab' : (d : ℝ) + 2 * ((w.links : ℕ) : ℝ) ≤
      labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N := by linarith
  refine (frame_payment hw hR hT (fun j hj => (hn j hj).2.2.1) (hK.1 n) hθ hθ1 hc₂ hC₀ hx0 hx1 hq
    δ c).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  refine exponent_le (g := Real.log R) hC₀.le hx0 hx1 (mul_nonneg (Nat.cast_nonneg d) hρ)
    (by positivity) (by positivity) hN'.le hg1 (Nat.cast_nonneg _) rfl
    (Nat.cast_nonneg _) (Nat.cast_nonneg d) hlab' ?_
  refine Nat.floor_le (mul_nonneg ht.le (add_nonneg hN'.le (mul_nonneg hg.le (Nat.cast_nonneg _))))

#print axioms PlansValid_actual_of
#print axioms PaymentSum_actual_of
end CriticalFK.P583
