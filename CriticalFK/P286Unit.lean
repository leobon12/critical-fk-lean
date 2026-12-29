import CriticalFK.P286Law
import CriticalFK.P91Field

/-! P286, 15: the length of a bead as a function of the bead: shift, unit, tail. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw disksLaw trunkLaw chainLen setChainLen len lenM)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ}

theorem bankTotal_shift' (γ : ℝ) (h : HField) (b : ℝ) (s : Side) :
    bankTotal γ (IGBlueprint.shift h b) s = ENNReal.ofReal (Real.exp (γ / 2 * b)) * bankTotal γ h s := by
  rw [MoT.bankTotal_eq, MoT.bankTotal_eq, qLen_shift]

/-- A constant scales the length of a bead. -/
theorem fl_shift (c : ℝ≥0∞) (γ : ℝ) (s : Side) (h : HField) (b : ℝ) :
    fl c γ s (Bead.of γ (IGBlueprint.shift h b)) = ENNReal.ofReal (Real.exp (γ / 2 * b)) * fl c γ s (Bead.of γ h) := by
  unfold fl
  rw [beadLen_of, beadLen_of]
  have e : essLen γ s (IGBlueprint.shift h b) = ENNReal.ofReal (Real.exp (γ / 2 * b)) * essLen γ s h := by
    unfold essLen
    rw [← ENNReal.essSup_const_mul]
    refine essSup_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha => ?_))
    beta_reduce
    rw [MoT.S11C1.chg_shift (conf_mul_half ha), bankTotal_shift']
  rw [e, mul_left_comm]

/-- The unit: `lenM = cu • qLen` below 2. -/
def cu (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (S04.boundaryScale γ) * (ENNReal.ofReal (S04.gap γ))⁻¹

theorem cu_pos (h : NearBelow γ) : 0 < cu γ ∧ cu γ ≠ ⊤ := by
  have hg : 0 < S04.gap γ := P90.gap_pos (near h).1
  refine ⟨ENNReal.mul_pos ?_ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hg).ne')⟩
  rw [P91.scale_eq h.2.ne]
  exact (ENNReal.ofReal_pos.2 (P91.scale_pos γ)).ne'

theorem lenM_eq (h : NearBelow γ) (g : HField) : lenM γ g = cu γ • qLen γ g := P91.halfLength_eq h.2.ne g

theorem len_eq (h : NearBelow γ) (s : Side) (g : HField) : len γ s g = cu γ * bankTotal γ g s := by
  unfold len; rw [lenM_eq h, MoT.bankTotal_eq]; rfl

/-- The length of the bead `h`. -/
def fb (γ : ℝ) (s : Side) (h : HField) : ℝ≥0∞ := fl (cu γ) γ s (Bead.of γ h)

theorem meas_fb (γ : ℝ) (s : Side) : Measurable (fb γ s) := (meas_fl _ γ s).comp (Bead.measurable_of γ)
theorem fb_shift (γ : ℝ) (s : Side) (h : HField) (b : ℝ) :
    fb γ s (IGBlueprint.shift h b) = ENNReal.ofReal (Real.exp (γ / 2 * b)) * fb γ s h := fl_shift _ γ s h b

theorem fb_eq (h : NearBelow γ) (s : Side) {g : HField} (hg : LengthReadings γ g) : fb γ s g = len γ s g := by
  rw [len_eq h]
  exact congrArg _ (beadLen_eq fun a ha => S13R3.bank_dil hg ha s)

theorem bead_meas {W : ℝ} (hc : 0 < wedgeDrift γ W) : beadMeasure γ (wedgeDrift γ W) = ENNReal.ofReal (wedgeDrift γ W) • beadLaw γ W :=
  S41.diskField_eq hc.le

theorem ae_fb (h : NearBelow γ) {W : ℝ} (hc : 0 < wedgeDrift γ W) : ∀ᵐ g ∂beadLaw γ W, ∀ s, fb γ s g = len γ s g := by
  obtain ⟨hγ, -⟩ := near h
  obtain ⟨-, -, -, -, -, -, B, -⟩ := S03S2.fields hγ
  have h1 : ∀ᵐ g ∂beadMeasure γ (wedgeDrift γ W), LengthReadings γ g :=
    (GEN.edge_rule hγ MoT.Sk04.flatEdge_zero (B _ hc).2).mono fun g hg => MoT.Sk04.lengthReadings hg
  rw [bead_meas hc, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hc).ne'] at h1
  exact h1.mono fun g hg s => fb_eq h s hg

theorem drift_bead (h : NearBelow γ) : -wedgeDrift γ (chainWeight γ) = wedgeDrift γ (beadWeight γ) ∧ 0 < wedgeDrift γ (beadWeight γ) := by
  obtain ⟨hγ, hw, hw', -⟩ := near h
  have e : -wedgeDrift γ (chainWeight γ) = wedgeDrift γ (beadWeight γ) := by
    unfold wedgeDrift chainWeight beadWeight; ring
  refine ⟨e, ?_⟩
  rw [← e]; exact MoT.S04C2B.drift_pos hγ hw'

/-- The tail of the length of a bead is positive and finite. -/
theorem tail_fb (h : NearBelow γ) (s : Side) {y : ℝ≥0∞} (h0 : 0 < y) (h1 : y ≠ ⊤) :
    0 < beadLaw γ (beadWeight γ) {g | y < fb γ s g} ∧ beadLaw γ (beadWeight γ) {g | y < fb γ s g} ≠ ⊤ := by
  obtain ⟨hγ, hw, hw', -⟩ := near h
  obtain ⟨hd, hc⟩ := drift_bead h
  obtain ⟨c0, c1⟩ := cu_pos h
  obtain ⟨K, β, k0, k1, -, -, hK⟩ := MoT.S04J0.tail_of @MoT.S04C1.tails hγ hw hw' (.len s)
  rw [hd] at hK
  have hz : 0 < (y / cu γ).toReal := ENNReal.toReal_pos (ENNReal.div_pos h0.ne' c1).ne' (ENNReal.div_ne_top h1 c0.ne')
  have e1 : beadLaw γ (beadWeight γ) {g | y < fb γ s g} = beadLaw γ (beadWeight γ) {g | ENNReal.ofReal (y / cu γ).toReal < bankTotal γ g s} := by
    refine measure_congr ((ae_fb h hc).mono fun g hg => propext ?_)
    show y < fb γ s g ↔ ENNReal.ofReal (y / cu γ).toReal < bankTotal γ g s
    rw [hg s, len_eq h, ENNReal.ofReal_toReal (ENNReal.div_ne_top h1 c0.ne'), ENNReal.div_lt_iff (Or.inl c0.ne') (Or.inl c1), mul_comm]
  have e2 := hK _ hz
  rw [bead_meas hc, Measure.smul_apply, smul_eq_mul] at e2
  have e3 : beadLaw γ (beadWeight γ) {g | y < fb γ s g} = (ENNReal.ofReal (wedgeDrift γ (beadWeight γ)))⁻¹ *
      (K * ENNReal.ofReal ((y / cu γ).toReal ^ (-β))) := by
    rw [e1, ← e2]
    have p := (ENNReal.ofReal_pos.2 hc).ne'
    rw [← mul_assoc, ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, one_mul]; rfl
  rw [e3]
  exact ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.mul_pos k0.ne' (ENNReal.ofReal_pos.2 (by positivity)).ne').ne',
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') (ENNReal.mul_ne_top k1.ne ENNReal.ofReal_ne_top)⟩

/-! ## Chains -/

theorem plain_fine {r : RawChain HField} (n : ℕ) (s : Side) : entry (fl (cu γ) γ s) (r.map (Bead.of γ)) n = entry (fb γ s) r n := by
  simp only [entry, RawChain.map]; cases r n <;> rfl

theorem pre_plain {r : RawChain HField} (n : ℕ) (s : Side) : rawPre (fl (cu γ) γ s) (r.map (Bead.of γ)) n = rawPre (fb γ s) r n := by
  unfold rawPre
  refine tsum_congr fun j => ?_
  rw [plain_fine, S15A4.lab_map, S15A4.lab_map]
  simp only [S15A4.map_isSome]

theorem keep_plain (r : RawChain HField) (s : Side) (q : ℝ≥0∞) :
    Chain.keep (fl (cu γ) γ s) q (plainBeads γ r) = plainBeads γ (rawKeep (fb γ s) q r) := by
  refine congrArg Chain.mk (funext fun n => ?_)
  unfold rawKeep rawEnd
  rw [pre_plain, plain_fine]
  by_cases h : rawPre (fb γ s) r n + entry (fb γ s) r n ≤ q
  · simp only [RawChain.map, h, ite_true]
  · simp only [RawChain.map, h, ite_false, Option.map_none]

theorem tot_plain (r : RawChain HField) (s : Side) : S13V.sumOf (fl (cu γ) γ s) (plainBeads γ r) = rawTot (fb γ s) r :=
  tsum_congr fun n => plain_fine n s

theorem strad_plain (r : RawChain HField) (s : Side) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ≥0∞) :
    rawStrad (fl (cu γ) γ s) a T (r.map (Bead.of γ)) = rawStrad (fb γ s) a T r := by
  unfold rawStrad rawEnd
  refine tsum_congr fun n => ?_
  rw [pre_plain, plain_fine]
  simp only [S15A4.map_isSome]

/-- The total length, if the lengths of the beads are read from the beads. -/
theorem tot_len {r : RawChain HField} {s : Side} (h : ∀ n p, r n = some p → fb γ s p.2 = len γ s p.2) : rawTot (fb γ s) r = chainLen γ s r := by
  refine tsum_congr fun n => ?_
  cases hn : r n with
  | none => simp [entry, hn]
  | some p => simp [entry, hn, h n p hn]

end CriticalFK.P286
