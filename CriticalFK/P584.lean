import CriticalFK.P584Gain
import CriticalFK.P584Limit
import CriticalFK.P582
import CriticalFK.P583
import CriticalFK.I01TopActual11Gain

/-! P584, final theorems: `CodeGain_actual` (deterministic part of (11.20), p.210) and
`E11_20_actual` ((11.20) for the actual codes), both without hypotheses. -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P584
open CriticalFK.I01

theorem CodeGain_actual_of : CriticalFK.I01.CodeGain_actual := by
  intro ξ e B Cb aPlus bMinus lambda θ β _ hsh
  obtain ⟨hl, hl2, hθ, -, -⟩ := hsh
  refine ⟨1, one_pos, fun d => ⟨2, two_pos, 64, le_rfl, fun R hR => ?_⟩⟩
  intro tolerance base slope ht h s K η hs hK _
  have hR1 : (1:ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hg1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : (64:ℝ) ≤ R := by exact_mod_cast hR
    linarith [Real.exp_one_lt_d9]
  have hg : 0 < Real.log R := by linarith
  obtain ⟨hb, hb1⟩ : 0 < e.b ∧ e.b ≤ 4/3 := by
    obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10⟩ := hs.1.1
    change e.delta < _ at h7
    change 1 < e.a at h8
    change e.a < e.b at h9
    change e.b - 1 < _ at h10
    have h11 := h7.trans_le (min_le_left _ _)
    have h12 : e.b - 1 < e.delta / 8 := h10.trans_le (min_le_left _ _)
    constructor <;> linarith
  refine ⟨_, gainErr_uniform d hb hg hs.2.2.2.1 hK.2.1 hK.2.2, ?_⟩
  filter_upwards [P583.scale_facts hR hs 4, hs.2.2.2.1.eventually_gt_atTop 0]
    with n hn hN interval φ hφ U hU
  intro f w hw δ c _ i
  have hT : 0 < f.scales.T := by
    have h0 := (hn 0 (Nat.zero_le _)).1
    rw [S21.r_zero] at h0
    exact h0
  have hN' : (0:ℝ) < (s n).N := by exact_mod_cast hN
  let q := (f.admissible w δ c).equivFin.symm i
  have hdim : AddressFrame.dims q.1 = δ := (Finset.mem_filter.1 q.2).2.1
  have hV : 0 ≤ (f.family w δ).V 0 c := I01.I03Gain.V_nonneg _ _ _
  -- the cost is at most its value for this choice
  have hcost : (f.family w δ).cost lambda 0 c ≤
      f.scales.g * ∑ j ∈ Finset.range (f.scales.J+1),
        (((AddressFrame.graphOf q.1).v (f.scales.r j) j : ℝ) -
          (AddressFrame.graphOf q.1).c (f.scales.r j) j +
          lambda * (AddressFrame.graphOf q.1).v (f.scales.r j) j +
          (3/2:ℝ) * lambda * (covered f w (AddressFrame.graphOf q.1) j).card) := by
    unfold S22.AddressFamily.cost
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp i.pos)]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hL : 0 ≤ f.L := mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hR2 : 2 ≤ f.scales.R := le_trans (by norm_num) hR
  have hgain := choice_gain hw hR2 hT (fun j hj => (hn j hj).2.1)
    (fun j hj => one_pos.trans_le (hn j (Nat.le_succ_of_le hj)).2.2.2.1) hL hl hl2 hθ q.2 hdim
  have hloss : (w.links : ℝ) * (2 * (Real.sqrt f.L + Real.log 4 + 2 * f.scales.g)) +
      f.scales.g * (995 * ((d + w.links : ℕ) : ℝ)) + 3/2 * (f.scales.g * (f.scales.J+1)) ≤
      2 * (s n).N + gainErr d e.b (Real.log R) (s n).N (K n) * (s n).N :=
    losses_le hb hb1 hg1 hN (hK.1 n) rfl P583.probes_card (P583.links_le hw)
  have hbud : (f.budget w c : ℝ) ≤ tolerance * ((s n).N + (f.family w δ).V 0 c) :=
    Nat.floor_le (mul_nonneg ht.le (add_nonneg hN'.le hV))
  have herr : 0 ≤ gainErr d e.b (Real.log R) (s n).N (K n) := (gainErr_uniform d hb hg hs.2.2.2.1 hK.2.1 hK.2.2).1 n
  change _ ≤ (f.planOf w q.1 hdim).profit + (f.planOf w q.1 hdim).shellProfit lambda θ +
    lambda * Real.log R / 2 *
      (AddressFrame.chargesOf (f := f) (AddressFrame.graphOf q.1)).length + 2 * ((s n).N : ℝ) +
    2 * (tolerance + (R:ℝ)⁻¹) * ((s n).N + (f.family w δ).V 0 c) +
    1 * (f.family w δ).V 0 c / Real.log R +
    gainErr d e.b (Real.log R) (s n).N (K n) * ((s n).N + (f.family w δ).V 0 c)
  have e1 : 0 ≤ (R:ℝ)⁻¹ * ((s n).N + (f.family w δ).V 0 c) := by positivity
  have e2 : 0 ≤ 1 * (f.family w δ).V 0 c / Real.log R := by positivity
  have e3 := mul_nonneg herr hV
  have e4 : f.scales.g = Real.log R := rfl
  have e5 : (((failureScales ξ e B Cb aPlus bMinus d R).moment + w.links : ℕ) : ℝ) =
      ((d + w.links : ℕ) : ℝ) := rfl
  rw [e4] at hgain hcost hloss
  rw [e5] at hgain
  linarith

/-- (11.20), p.210, for the actual codes with the auxiliary tests. -/
theorem E11_20_actual_of : CriticalFK.I01.E11_20_actual :=
  I01.E11_20_actual_of P582.JointLaminarBound_shifted_of P583.PlansValid_actual_of
    P583.PaymentSum_actual_of CodeGain_actual_of

#print axioms CodeGain_actual_of
#print axioms E11_20_actual_of
end CriticalFK.P584
