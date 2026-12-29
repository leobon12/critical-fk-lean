import CriticalFK.P1302Steps

/-! P1302: the first stage of a block with prescribed endpoints and outer counts, from above. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

theorem step_total (a : S08.RawMove) :
    ∑' d, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) * stepDecorationMass a d =
      ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) := by
  rw [ENNReal.tsum_mul_left]
  by_cases hz : 0 < S08.moveWeight S03.cStar S03.f S03.gTilde a
  · rw [P529.ReferenceDecorationNormalization_of a hz, mul_one]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz), zero_mul]

/-- Decorated words with a prescribed endpoint. -/
theorem words_endpoint (n : ℕ) (z : S12.IntegerEndpoint) :
    (∑' w : Fin n → S08.RawMove × StepDecoration,
      if S12.integerEndpoint (fun i => (w i).1) = z then
        ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w k).1) *
          stepDecorationMass (w k).1 (w k).2 else 0) = S12.endpointLaw n {z} := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => S08.RawMove)
    (fun _ => StepDecoration)).symm.tsum_eq, ENNReal.tsum_prod']
  have := P1297.rawMove_probability raw_law
  have h1 : ∀ m : Fin n → S08.RawMove, (∑' d : Fin n → StepDecoration,
      if S12.integerEndpoint m = z then
        ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (m k)) *
          stepDecorationMass (m k) (d k) else 0) =
      {m | S12.integerEndpoint m = z}.indicator
        (fun m => S08.rawWordLaw S03.cStar S03.f S03.gTilde n {m}) m := by
    intro m
    by_cases hm : S12.integerEndpoint m = z
    · simp only [hm, ite_true]
      rw [Set.indicator_of_mem (show m ∈ {m | S12.integerEndpoint m = z} from hm),
        P309.tsum_fin_prod n fun k d => ENNReal.ofReal
          (S08.moveWeight S03.cStar S03.f S03.gTilde (m k)) * stepDecorationMass (m k) d,
        S08.rawWordLaw, Measure.pi_singleton]
      exact Finset.prod_congr rfl fun k _ => by rw [step_total, P1297.rawMove_singleton]
    · simp [hm]
  refine (tsum_congr h1).trans ?_
  rw [Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, S12.endpointLaw,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  rfl

/-- The raw stage has the endpoints z and the outer counts n. -/
def Meets {s t : ℕ} (a : ReferenceRaw s t) (z : Fin s → S12.IntegerEndpoint) (n : Fin t → ℤ) :
    Prop := (∀ i, rawEndpoint a i = z i) ∧ ∀ j, (a.2.1 j : ℤ) = n j

theorem prod_ite_all {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [Decidable (∀ i, p i)] (f : ι → ℝ≥0∞) :
    (if ∀ i, p i then ∏ i, f i else 0) = ∏ i, if p i then f i else 0 := by
  by_cases h : ∀ i, p i
  · rw [ite_eq_left h]; exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem raw_meets {s t : ℕ} (P : ℝ) (z : Fin s → S12.IntegerEndpoint) (n : Fin t → ℤ) :
    (∑' a : ReferenceRaw s t, if Meets a z n then
      S13.rawReferenceMass stepDecorationMass P a else 0) ≤ ∏ i, greenMass P (z i) := by
  let fw (a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, if S12.integerEndpoint (fun k => (a.2 i k).1) = z i then
      S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2 else 0
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, if (a.1 j : ℤ) = n j then
      S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j) else 0
  have h1 : ∀ a : ReferenceRaw s t, (if Meets a z n then
      S13.rawReferenceMass stepDecorationMass P a else 0) = fw a.1 * cw a.2 := by
    intro a
    simp only [fw, cw]
    rw [← prod_ite_all, ← prod_ite_all]
    by_cases h : Meets a z n
    · rw [ite_eq_left h]
      rw [ite_eq_left (show ∀ i, S12.integerEndpoint (fun k => (a.1.2 i k).1) = z i from h.1),
        ite_eq_left h.2]
      rfl
    · rw [ite_eq_right h]
      rcases not_and_or.1 h with h | h
      · rw [ite_eq_right (show ¬ ∀ i, S12.integerEndpoint (fun k => (a.1.2 i k).1) = z i from h),
          zero_mul]
      · rw [ite_eq_right h, mul_zero]
  have hf : ∑' a, fw a = ∏ i, greenMass P (z i) := by
    rw [ENNReal.tsum_sigma']
    unfold greenMass
    rw [← P309.tsum_fin_prod s fun i n =>
      S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n {z i}]
    refine tsum_congr fun l => ?_
    refine (P562.tsum_fin_dependent_prod
      (fun i (w : Fin (l i) → S08.RawMove × StepDecoration) =>
        if S12.integerEndpoint (fun k => (w k).1) = z i then
          S13.positiveCountMass (F05.peelingTime P) (l i) *
          ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w k).1) *
            stepDecorationMass (w k).1 (w k).2 else 0)).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← words_endpoint, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun w => by split_ifs <;> simp
  have hg : ∑' a, cw a ≤ 1 := by
    rw [ENNReal.tsum_sigma']
    have : ∀ l : Fin t → ℕ, (∑' r : Fin t → List ℕ, cw ⟨l,r⟩) ≤
        ∏ j, if (l j : ℤ) = n j then 1 else 0 := by
      intro l
      refine (P309.tsum_fin_prod t (fun j r => if (l j : ℤ) = n j then
        S13.positiveCountMass P (l j) * S13.chunkMass (l j) r else 0)).trans_le ?_
      refine Finset.prod_le_prod fun j _ => ?_
      split_ifs
      · rw [ENNReal.tsum_mul_left, P309.D7_14_raw_of.1, mul_one]; exact count_le_one _ _
      · simp
    refine (ENNReal.tsum_le_tsum this).trans ?_
    rw [P309.tsum_fin_prod t (fun j (l : ℕ) => if (l : ℤ) = n j then (1:ℝ≥0∞) else 0)]
    refine Finset.prod_le_one fun j _ => ?_
    by_cases hj : ∃ l : ℕ, (l : ℤ) = n j
    · obtain ⟨l, hl⟩ := hj
      rw [tsum_eq_single l fun l' hne => ite_eq_right fun h => hne (by exact_mod_cast h.trans hl.symm),
        ite_eq_left hl]
    · rw [ENNReal.tsum_eq_zero.2 fun l => ite_eq_right fun h => hj ⟨l,h⟩]; exact zero_le
  simp_rw [h1]
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [hf]
  exact mul_le_of_le_one_right' hg

/-- The lengths of one item have at least a constant times their unit as total weight. -/
theorem count_sum_ge {S : ℝ} (hS : 1 ≤ S) :
    ENNReal.ofReal (Real.exp (-2) * S) ≤ ∑' n, S13.positiveCountMass S n := by
  have hS0 : 0 < S := by linarith
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Icc 1 ⌈S⌉₊))
  calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌈S⌉₊, ENNReal.ofReal (Real.exp (-2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
        gcongr
        exact Nat.le_ceil S
    _ ≤ _ := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
        rw [S13.positiveCountMass, ite_eq_right (by omega)]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h3 : (n : ℝ) ≤ 2 * S := by
          have := Nat.ceil_lt_add_one hS0.le
          have : (n : ℝ) ≤ ⌈S⌉₊ := by exact_mod_cast h2
          linarith
        have h4 : (n : ℝ) / S ≤ 2 := (div_le_iff₀ hS0).2 h3
        have h5 : 0 ≤ (n : ℝ) / S := by positivity
        nlinarith

theorem raw_total_ge (s t : ℕ) {P : ℝ} (hP : 1 < P) :
    ENNReal.ofReal (Real.exp (-2) * F05.peelingTime P) ^ s * ENNReal.ofReal (Real.exp (-2) * P) ^ t ≤
      S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ := by
  rw [P309.atomicLaw_univ]
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  change _ ≤ (∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2)
  rw [ENNReal.tsum_prod']
  change _ ≤ (∑' a, ∑' b, fw a * cw b)
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change _ ≤ (∑' a, fw a) * (∑' a, cw a)
  rw [show (∑' a, fw a) = _ from P562.decorated_words_sum raw_law s P,
    show (∑' a, cw a) = _ from P562.chunks_sum t P, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  exact mul_le_mul' (pow_le_pow_left' (count_sum_ge (one_le_peelingTime hP)) s)
    (pow_le_pow_left' (count_sum_ge hP.le) t)

/-- First stage of the sampler: probability of prescribed endpoints and outer counts. -/
theorem first_meets {k : ℕ} (l : ReferenceLayout k) {P : ℝ} (hP : 1 < P)
    (cem : ReferenceRaw l.sweeps.length l.chunks.length)
    (z : Fin l.sweeps.length → S12.IntegerEndpoint) (n : Fin l.chunks.length → ℤ) :
    (∑' a : ReferenceRaw l.sweeps.length l.chunks.length, if Meets a z n then S13.normalizeOr cem
      (S13.atomicLaw (P1402.blockMass l P)) {a} else 0) ≤
      (ENNReal.ofReal (Real.exp (-2) * F05.peelingTime P) ^ l.sweeps.length *
        ENNReal.ofReal (Real.exp (-2) * P) ^ l.chunks.length)⁻¹ * ∏ i, greenMass P (z i) := by
  have hT := peelingTime_pos hP
  have h0 := raw_total_ge l.sweeps.length l.chunks.length hP
  set A := ENNReal.ofReal (Real.exp (-2) * F05.peelingTime P) ^ l.sweeps.length *
        ENNReal.ofReal (Real.exp (-2) * P) ^ l.chunks.length
  set Z := S13.atomicLaw (P1402.blockMass l P) univ with hZ
  rw [← P1402.block_total l P, ← hZ] at h0
  have hA : A ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have hZ0 : Z ≠ 0 := fun h => hA (le_antisymm (h ▸ h0) zero_le)
  have hZt : Z ≠ ∞ := (P562.block_total_lt_top raw_law l P hP).ne
  have h1 : ∀ a : ReferenceRaw l.sweeps.length l.chunks.length, S13.normalizeOr cem
      (S13.atomicLaw (P1402.blockMass l P)) {a} = Z⁻¹ * P1402.blockMass l P a := by
    intro a
    have he : S13.atomicLaw (P1402.blockMass l P) {a} = P1402.blockMass l P a := Measure.sum_smul_dirac_singleton
    rw [S13.normalizeOr, ite_eq_right (not_or.mpr ⟨hZ0, hZt⟩), Measure.smul_apply, smul_eq_mul, he]
  have hb := P1402.biased_sum l P fun w m => if Meets (w, ⟨m, fun _ => []⟩) z n then 1 else 0
  have hb' : (∑' a : ReferenceRaw l.sweeps.length l.chunks.length,
        if Meets a z n then P1402.blockMass l P a else 0) =
      ∑' a : ReferenceRaw l.sweeps.length l.chunks.length, if Meets a z n then
        S13.rawReferenceMass stepDecorationMass P a else 0 := by
    refine Eq.trans (tsum_congr fun a => ?_) (hb.trans (tsum_congr fun a => ?_))
    · have : Meets (a.1, ⟨a.2.1, fun _ => []⟩) z n ↔ Meets a z n := Iff.rfl
      simp only [this, mul_ite, mul_one, mul_zero]
    · have : Meets (a.1, ⟨a.2.1, fun _ => []⟩) z n ↔ Meets a z n := Iff.rfl
      simp only [this, mul_ite, mul_one, mul_zero]
  calc _ = ∑' a : ReferenceRaw l.sweeps.length l.chunks.length,
        (if Meets a z n then Z⁻¹ * P1402.blockMass l P a else 0) :=
        tsum_congr fun a => by
          split_ifs
          · exact h1 a
          · rfl
    _ = Z⁻¹ * ∑' a : ReferenceRaw l.sweeps.length l.chunks.length, (if Meets a z n then
        S13.rawReferenceMass stepDecorationMass P a else 0) := by
        rw [← hb', ← ENNReal.tsum_mul_left]
        exact tsum_congr fun a => by split_ifs <;> simp
    _ ≤ _ := mul_le_mul' (ENNReal.inv_le_inv.2 h0) (raw_meets P z n)

end CriticalFK.P1302
