import CriticalFK.P438Total
import CriticalFK.P438Dil

/-! P438, part I: the chains of weight 1 with one bank of length `T`: the total length of this bank, read by `total`, is finite. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P438
open CriticalFK.S41

theorem three_eq : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num

instance sigma3 : SigmaFinite (beadLaw 2 ((2 : ℝ) ^ 2 - 1)) := by
  have hc : 0 < wedgeDrift 2 ((2 : ℝ) ^ 2 - 1) := by norm_num [wedgeDrift]
  have h := SRO3.sigmaFinite_bead 2 hc
  have e : beadLaw 2 ((2 : ℝ) ^ 2 - 1) = (ENNReal.ofReal (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)))⁻¹ • beadMeasure 2 (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)) := by
    have h1 := diskField_eq (γ := 2) hc.le
    have h2 : diskField 2 ((2 : ℝ) ^ 2 - 1) = beadMeasure 2 (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)) := rfl
    rw [← h2, h1, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [e]
  rw [← ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')]
  change SigmaFinite ((ENNReal.ofReal (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)))⁻¹.toNNReal • beadMeasure 2 (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)))
  infer_instance

/-- All beads of the infinite chain have the same lengths in all dilated charts. -/
theorem ae_chain : ∀ᵐ r ∂chainLaw 2 1, ∀ n q, r n = some q → SameLen q.2 := by
  unfold chainLaw
  exact S04J0.ae_points _ (Measure.quasiMeasurePreserving_snd.ae (ae_bead _))

theorem measurable_lab {X : Type} [MeasurableSpace X] (n : ℕ) : Measurable fun r : RawChain X => lab r n := by
  have e : (fun r : RawChain X => lab r n) = (fun o : Option (ℝ × X) => o.elim 0 Prod.fst) ∘ fun r => r n := by
    funext r; simp only [lab, Function.comp]; cases r n <;> rfl
  rw [e]
  exact (S04J0.measurable_elim (0 : ℝ) measurable_fst).comp (measurable_pi_apply n)

theorem measurable_up : Measurable fun r : RawChain HField => upTo 1 r :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le (measurable_lab n) measurable_const) (measurable_pi_apply n) measurable_const

theorem measurable_chainLen (s : Side) : Measurable (chainLen 2 s) :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 ((measurable_len s).comp measurable_snd)).comp (measurable_pi_apply n)

theorem measurable_setLen (s : Side) (T : ℝ) : Measurable (setChainLen 2 s T) := by
  refine measurable_pi_iff.2 fun n => ?_
  have hc : Measurable fun r : RawChain HField => 2 / 2 * Real.log (T / (chainLen 2 s r).toReal) :=
    (Real.measurable_log.comp (measurable_const.div (measurable_chainLen s).ennreal_toReal)).const_mul _
  have h0 : MeasurableSet ({none} : Set (Option (ℝ × HField))) := MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have hS : MeasurableSet {r : RawChain HField | r n = none} := measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) n h0
  have hv : Measurable fun r : RawChain HField => (r n).elim ((0 : ℝ), (0 : HField)) id :=
    (S04J0.measurable_elim _ measurable_id).comp (measurable_pi_apply n)
  have hm : Measurable fun r : RawChain HField => (some (((r n).elim ((0 : ℝ), (0 : HField)) id).1,
      shift ((r n).elim ((0 : ℝ), (0 : HField)) id).2 (2 / 2 * Real.log (T / (chainLen 2 s r).toReal))) : Option (ℝ × HField)) :=
    Lib.N36_3.measurable_some.comp ((measurable_fst.comp hv).prodMk (S04C3.meas_shift (measurable_snd.comp hv) hc))
  have e : (fun r : RawChain HField => setChainLen 2 s T r n) = fun r => if r n = none then none else
      some (((r n).elim ((0 : ℝ), (0 : HField)) id).1, shift ((r n).elim ((0 : ℝ), (0 : HField)) id).2 (2 / 2 * Real.log (T / (chainLen 2 s r).toReal))) := by
    funext r
    show (r n).map _ = _
    rcases r n with _ | q
    · rfl
    · rw [ite_eq_right (Option.some_ne_none q)]; rfl
  rw [e]
  exact Measurable.ite hS measurable_const hm

/-- On beads of this kind `total` is the length of the chain. -/
theorem total_same {s : Side} {F : Bead 2 → ℝ≥0∞} (hF : ∀ h, F (Bead.of 2 h) = ess (len 2 s) h) {r : RawChain HField}
    (H : ∀ n q, r n = some q → SameLen q.2) : total F (plainBeads 2 r) = chainLen 2 s r := by
  rw [total_plain]
  refine tsum_congr fun n => ?_
  rcases h : r n with _ | q
  · rfl
  · show F (Bead.of 2 q.2) = len 2 s q.2
    rw [hF]; exact ess_eq fun a ha => H n q h a ha s

theorem chainLen_shift (s : Side) (c : ℝ) (r : RawChain HField) :
    chainLen 2 s (r.map fun h => shift h c) = ENNReal.ofReal (Real.exp c) * chainLen 2 s r := by
  unfold chainLen
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  show ((r n).map _).elim 0 _ = _
  rcases r n with _ | q
  · simp
  · exact len_shift s q.2 c

/-- **The bank with prescribed length of a chain of weight 1 has finite total length.** -/
theorem chainBy_finite {s : Side} {F : Bead 2 → ℝ≥0∞} (hF : ∀ h, F (Bead.of 2 h) = ess (len 2 s) h) (T : ℝ) :
    ∀ᵐ r ∂chainBy 2 1 s T, total F (plainBeads 2 r) < ⊤ := by
  unfold chainBy
  refine Measure.ae_smul_measure ?_ _
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  have hr : 0 < rate 2 ((2 : ℝ) ^ 2 - 1) := by norm_num [rate, wedgeDrift]
  have hm : Measurable fun r : RawChain HField => chainLen 2 s (upTo 1 r) ^ (-rate 2 ((2 : ℝ) ^ 2 - 1)) :=
    ((measurable_chainLen s).comp measurable_up).pow_const _
  have key : ∀ᵐ r ∂(chainLaw 2 1).withDensity fun r => chainLen 2 s (upTo 1 r) ^ (-rate 2 ((2 : ℝ) ^ 2 - 1)),
      total F (plainBeads 2 (setChainLen 2 s T (upTo 1 r))) < ⊤ := by
    rw [ae_withDensity_iff hm]
    filter_upwards [ae_chain] with r H h0
    have hfin : chainLen 2 s (upTo 1 r) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun e => h0 ?_
      rw [e, ENNReal.top_rpow_of_neg (neg_lt_zero.2 hr)]
    have H1 : ∀ n q, upTo 1 r n = some q → SameLen q.2 := fun n q hq => by
      unfold upTo at hq
      split_ifs at hq
      exact H n q hq
    unfold setChainLen
    rw [total_same hF, chainLen_shift]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    · intro n q hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 hq
      exact (H1 n q' hq').shift _
  exact S15O3.ae_map_law ((measurable_setLen s T).comp measurable_up).aemeasurable key

end CriticalFK.P438
