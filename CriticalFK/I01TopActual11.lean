import CriticalFK.I01StatementsActual11
import CriticalFK.I01StatementsAddressScales
import CriticalFK.S22

/-! Glue for Section 11 (task I03): the closed statements give Proposition 11.13. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- L11.1, pp.197--198, from the tests at a typical level and the general sparse choice. -/
theorem L11_1_actual_of (ht : FiniteTests_actual) (hs : SparseWitnessExtraction)
    (ha : AddressScaleAdmissible) (hp : HelperLiftProbability) : L11_1_actual := by
  obtain ⟨C, c₀, hC, hc, h⟩ := ht
  refine ⟨C, c₀, hC, hc, fun c buffers s interval hb hadm hf hξ => ?_⟩
  obtain ⟨k, hk⟩ := h c buffers s interval hb hadm hf hξ
  obtain ⟨_, hcut1, hcut2, hcut3, _, _, hd, hR⟩ := hadm.1
  obtain ⟨K, η, α, h1, h2, h3, h4, h5⟩ := hs (HelperSample × (Fin c.moment → ℤ)) c.moment hd
    (S20.liftedLaw c (helperExperiment c buffers s interval)) (fun n => actualWitness c (s n))
    (addressScales c s) c.shellRatio k c.aPlus c.bMinus C c₀ (ha c s hadm) hR hcut1 hcut2 hcut3
    hC hc (hp c buffers s interval hb hadm hf) hk
  exact ⟨k, K, η, α, h1, h2, h3, h4, h5⟩

/-- The statements without offset are the case `ρ = 0`. -/
theorem JointLaminarBound_of_shifted (h : JointLaminarBound_shifted) :
    S22.JointLaminarBound := by
  intro lambda θ β A a κ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨Cs, c, hCs, hc, R₀, hR₀, h⟩ := h lambda θ β A a κ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨Cs, c, hCs, hc, R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨C₀, r₀, hC₀, hr₀, h⟩ := h R hR
  refine ⟨C₀, r₀, hC₀, hr₀, fun n e k w f H p hp hv => ?_⟩
  simpa only [shiftedMass_zero] using h n e k w f H p 0 hp hv

/-- L11.12, pp.208--209: the sum over exact choices with a deterministic total gain. -/
theorem SummedLaminarBound_shifted_of (h : JointLaminarBound_shifted) :
    SummedLaminarBound_shifted := by
  intro lambda θ β A a κ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨Cs, c, hCs, hc, R₀, hR₀, h⟩ := h lambda θ β A a κ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨Cs, c, hCs, hc, R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨C₀, r₀, hC₀, hr₀, h⟩ := h R hR
  refine ⟨C₀, r₀, hC₀, hr₀, fun I _ n e k w f H p ρ G V _ hp => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hpR, hv, hG, hw⟩ := hp i
  refine (h _ _ _ _ _ _ (p i) ρ hpR hv).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hw' : Cs * w i ≤ Cs * V / Real.log R := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hw hCs.le
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) le_rfl

/-- The arithmetic of p.210: the cuts leave room below `τ - 1/4`, `d` is large against the
exponent of the failure probability and the absolute constant. -/
theorem NoPersistentFailure_of (hA : AddressCount_actual) (hE : E11_19_helpers) :
    NoPersistentFailure := by
  intro ξ e buffers B C he hξ ha hb hB hC s interval hN
  obtain ⟨aPlus, bMinus, h1, h2, h3, h4⟩ :=
    exists_cuts e ha he.2.2.2.2.2.2.2.2.1
  obtain ⟨Cabs, _, hA⟩ := hA ξ e buffers B C aPlus bMinus he hξ hb hB hC h1 h2 h3
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧
      (aPlus - 1) + (e.b - bMinus) + m = (e.tau - 1/4) * (e.b - 1) :=
    ⟨(e.tau - 1/4) * (e.b - 1) - ((aPlus - 1) + (e.b - bMinus)), by linarith, by ring⟩
  obtain ⟨d, hd⟩ := exists_nat_gt ((B + Cabs + 2) / m)
  have hdm : B + Cabs + 2 < d * m := (div_lt_iff₀ hm0).mp hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso; subst h; norm_num at hdm; linarith
    · exact h
  obtain ⟨R, hR, hA⟩ := hA d hd0 1 one_pos
  refine ⟨aPlus, bMinus, d, R, h1, h2, h3, hd0, hR, fun hbad => ?_⟩
  obtain ⟨n, E, hhalf, hup⟩ := (hA s interval hbad.1 hbad.2).exists
  have hlow := hE _ buffers s interval hbad.1 hbad.2 n (hN n) (1/2) (by norm_num) E
    (by simpa [ENNReal.ofReal_div_of_pos] using hhalf)
  have hle := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp (hlow.trans hup)
  have hN1 : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN n
  have hexp : (Cabs + d * ((aPlus - 1) + (e.b - bMinus)) + 1/4 * d * (e.b - 1) + 1) * (s n).N ≤
      ((d : ℝ) * e.tau * (e.b - 1) - B) * (s n).N - 1 := by
    have h5 : (d:ℝ) * ((aPlus - 1) + (e.b - bMinus)) + 1/4 * d * (e.b - 1) =
        d * e.tau * (e.b - 1) - d * m := by
      linear_combination (d:ℝ) * hm
    nlinarith
  have h6 : (1/2 : ℝ) * Real.exp (((d : ℝ) * e.tau * (e.b - 1) - B) * (s n).N) ≤
      Real.exp (((d : ℝ) * e.tau * (e.b - 1) - B) * (s n).N - 1) :=
    hle.trans (Real.exp_le_exp.mpr hexp)
  rw [Real.exp_sub] at h6
  have h7 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0); linarith
  have h8 := Real.exp_pos (((d : ℝ) * e.tau * (e.b - 1) - B) * (s n).N)
  rw [le_div_iff₀ (by linarith)] at h6
  nlinarith

/-- P11.13 for exponents with `StartClose`, from closed statements only. -/
theorem BadTimeBound_close_of_actual (hf : PersistentFailureExtraction)
    (hA : AddressCount_actual) (hE : E11_19_helpers) : BadTimeBound_close :=
  BadTimeBound_close_of hf (NoPersistentFailure_of hA hE)

end CriticalFK.I01
