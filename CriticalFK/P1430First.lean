import CriticalFK.P1298Plan
import CriticalFK.P1297Endpoints

/-! The first stage: words with prescribed endpoints and a long duration, runs with prescribed
counts and discrepancies. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1430
open I01

/-- Weight of one decorated step. -/
def stepW (z : S08.RawMove × StepDecoration) : ℝ≥0∞ :=
  ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) * stepDecorationMass z.1 z.2

theorem stepW_sum (u : S08.RawMove) : ∑' e, stepW (u, e) =
    ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde u) := by
  simp only [stepW, ENNReal.tsum_mul_left]
  by_cases hz : 0 < S08.moveWeight S03.cStar S03.f S03.gTilde u
  · rw [P529.ReferenceDecorationNormalization_of u hz, mul_one]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz), zero_mul]

/-- Decorated words with a prescribed endpoint. -/
theorem words_endpoint (h : S08.E5_1) (m : ℕ) (z : ℤ × ℤ) :
    (∑' w : Fin m → S08.RawMove × StepDecoration,
      if S12.integerEndpoint (fun k => (w k).1) = z then ∏ k, stepW (w k) else 0) =
      S12.endpointLaw m {z} := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => S08.RawMove)
    (fun _ => StepDecoration)).symm.tsum_eq, ENNReal.tsum_prod']
  have h1 : ∀ u : Fin m → S08.RawMove, (∑' e : Fin m → StepDecoration,
      if S12.integerEndpoint u = z then ∏ k, stepW (u k, e k) else 0) =
      if S12.integerEndpoint u = z then
        S08.rawWordLaw S03.cStar S03.f S03.gTilde m {u} else 0 := by
    intro u
    split_ifs
    · rw [P309.tsum_fin_prod m (fun k e => stepW (u k, e)), P1297.rawWord_singleton h,
        P1297.rawWordWeight, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun k _ => stepW_sum _
    · simp
  refine (tsum_congr h1).trans ?_
  rw [S12.endpointLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  rw [show (S12.integerEndpoint ⁻¹' {z} : Set (Fin m → S08.RawMove)) =
    {w | S12.integerEndpoint w = z} by ext w; simp]
  simpa [Set.indicator_apply] using
    Measure.tsum_indicator_apply_singleton
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde m)
      {w | S12.integerEndpoint w = z} MeasurableSet.of_discrete

/-- Long retained sweeps with prescribed endpoints. -/
theorem sweeps_bound (h : S08.E5_1) (s : ℕ) (T ℓ : ℝ) (K : ℝ≥0∞)
    (hK : ∀ m : ℕ, ℓ ≤ m → ∀ z : ℤ × ℤ, S12.endpointLaw m {z} ≤ K) (z : Fin s → ℤ × ℤ) :
    (∑' a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      if ∀ i, ℓ ≤ (a.1 i : ℝ) ∧ S12.integerEndpoint (fun k => (a.2 i k).1) = z i then
        ∏ i, S13.positiveCountMass T (a.1 i) * ∏ k, stepW (a.2 i k) else 0) ≤
      ∏ _i : Fin s, (∑' n, S13.positiveCountMass T n) * K := by
  rw [ENNReal.tsum_sigma']
  have h1 : ∀ l : Fin s → ℕ, (∑' w : ∀ i, Fin (l i) → S08.RawMove × StepDecoration,
      if ∀ i, ℓ ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i then
        ∏ i, S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0) ≤
      ∏ i, S13.positiveCountMass T (l i) * K := by
    intro l
    have e : ∀ w : ∀ i, Fin (l i) → S08.RawMove × StepDecoration,
        (if ∀ i, ℓ ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i then
          ∏ i, S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0) =
        ∏ i, if ℓ ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i then
          S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0 := by
      intro w
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
    simp_rw [e]
    rw [P562.tsum_fin_dependent_prod
      (fun i (w : Fin (l i) → S08.RawMove × StepDecoration) =>
        if ℓ ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w k).1) = z i then
          S13.positiveCountMass T (l i) * ∏ k, stepW (w k) else 0)]
    refine Finset.prod_le_prod fun i _ => ?_
    by_cases hl : ℓ ≤ (l i : ℝ)
    · simp only [hl, true_and]
      rw [tsum_congr fun w => (mul_ite_zero _ _ _).symm, ENNReal.tsum_mul_left, words_endpoint h]
      exact mul_le_mul_right (hK _ hl _) _
    · simp [hl]
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [P309.tsum_fin_prod s (fun _ n => S13.positiveCountMass T n * K)]
  simp only [ENNReal.tsum_mul_right]

theorem count_le_one (P : ℝ) (n : ℕ) : S13.positiveCountMass P n ≤ 1 := by
  unfold S13.positiveCountMass
  split_ifs
  · exact zero_le_one
  · refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    have := sq_nonneg ((n : ℝ) / P - 1); linarith

/-- Prescribed counts and discrepancies of the retained chunks. -/
theorem chunks_bound (t : ℕ) (P : ℝ) (n : Fin t → ℕ) (d : Fin t → ℤ) :
    (∑' a : Σ _ : Fin t → ℕ, Fin t → List ℕ,
      if a.1 = n ∧ (fun j => ((a.2 j).sum : ℤ) - (a.1 j : ℤ)) = d then
        (∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)) *
          ∏ j, P1402.mixFactor (a.2 j) else 0) ≤
      ∏ j, P1298.runLaw (n j) (d j) := by
  rw [ENNReal.tsum_sigma', tsum_eq_single n (by intro l hl; simp [hl])]
  have e : ∀ r : Fin t → List ℕ,
      (if n = n ∧ (fun j => ((r j).sum : ℤ) - (n j : ℤ)) = d then
        (∏ j, S13.positiveCountMass P (n j) * S13.chunkMass (n j) (r j)) *
          ∏ j, P1402.mixFactor (r j) else 0) ≤
      ∏ j, if ((r j).sum : ℤ) - n j = d j then
        S13.chunkMass (n j) (r j) * P1402.mixFactor (r j) else 0 := by
    intro r
    by_cases hr : (fun j => ((r j).sum : ℤ) - (n j : ℤ)) = d
    · have hr' : ∀ j, ((r j).sum : ℤ) - (n j : ℤ) = d j := fun j => congrFun hr j
      rw [ite_eq_left ⟨rfl, hr⟩]
      simp only [hr', ite_true]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun j _ =>
        mul_le_mul' (mul_le_of_le_one_left' (count_le_one P _)) le_rfl
    · rw [ite_eq_right fun h => hr h.2]; exact zero_le
  refine (ENNReal.tsum_le_tsum e).trans (le_of_eq ?_)
  exact P309.tsum_fin_prod t (fun j r => if (r.sum : ℤ) - n j = d j then
    S13.chunkMass (n j) r * P1402.mixFactor r else 0)

theorem count_lower (P : ℝ) (hP : 1 < P) :
    ENNReal.ofReal (P / 2 * Real.exp (-1)) ≤ ∑' n : ℕ, S13.positiveCountMass P n := by
  have hP0 : 0 < P := by linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊P⌋₊,
      ENNReal.ofReal (Real.exp (-1)) ≤ S13.positiveCountMass P n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have h3 : (n : ℝ) / P ≤ 1 := (div_le_one hP0).2 ((Nat.le_floor_iff hP0.le).1 h2)
    have h4 : 0 ≤ (n : ℝ) / P := by positivity
    rw [S13.positiveCountMass, ite_eq_right (by omega)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Icc 1 ⌊P⌋₊))
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (1 : ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hP.le)
  have h6 := Nat.lt_floor_add_one P
  have h7 : P / 2 ≤ ⌊P⌋₊ := by linarith
  gcongr

/-- First stages with long sweeps, prescribed endpoints, counts and discrepancies. -/
def goodFirst {s t : ℕ} (ℓ : ℝ) (z : Fin s → ℤ × ℤ) (n : Fin t → ℕ) (d : Fin t → ℤ) :
    Set (ReferenceRaw s t) :=
  {a | (∀ i, ℓ ≤ (a.1.1 i : ℝ) ∧ rawEndpoint a i = z i) ∧ a.2.1 = n ∧ rawDiscrepancy a = d}

theorem normalizer (h : S08.E5_1) (s t : ℕ) (P : ℝ) :
    S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ =
      (∑' n, S13.positiveCountMass (F05.peelingTime P) n) ^ s *
        (∑' n, S13.positiveCountMass P n) ^ t := by
  rw [P309.atomicLaw_univ]
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  change (∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2) = _
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [show (∑' a, fw a) = _ from P562.decorated_words_sum h s P,
    show (∑' a, cw a) = _ from P562.chunks_sum t P]
  simp

/-- Law of the first stage on such a set; the normalizers of the sweeps cancel. -/
theorem first_bound (h : S08.E5_1) {k : ℕ} (l : ReferenceLayout k) (P : ℝ) (hP : 1 < P) (ℓ : ℝ)
    (K : ℝ≥0∞) (hK : ∀ m : ℕ, ℓ ≤ m → ∀ z : ℤ × ℤ, S12.endpointLaw m {z} ≤ K)
    (cem : ReferenceRaw l.sweeps.length l.chunks.length) (z : Fin l.sweeps.length → ℤ × ℤ)
    (n : Fin l.chunks.length → ℕ) (d : Fin l.chunks.length → ℤ) :
    S13.normalizeOr cem (S13.atomicLaw (P1402.blockMass l P)) (goodFirst ℓ z n d) ≤
      2 ^ l.chunks.length * (K ^ l.sweeps.length *
        ENNReal.ofReal ((P / 2 * Real.exp (-1))⁻¹) ^ l.chunks.length *
          ∏ j, P1298.runLaw (n j) (d j)) := by
  have hT : 0 < F05.peelingTime P := by
    have := Real.log_pos hP
    have : 0 < P := by linarith
    unfold F05.peelingTime; positivity
  have hA := P308.D7_14_counts_of _ hT
  have hB := P308.D7_14_counts_of P (by linarith)
  set A := ∑' n, S13.positiveCountMass (F05.peelingTime P) n
  set B := ∑' n, S13.positiveCountMass P n
  have hN := (P1402.block_total l P).trans (normalizer h l.sweeps.length l.chunks.length P)
  have hp : 0 < P / 2 * Real.exp (-1) := by have := Real.exp_pos (-1); nlinarith
  have hAs0 : A ^ l.sweeps.length ≠ 0 := pow_ne_zero _ hA.1.ne'
  have hAst : A ^ l.sweeps.length ≠ ∞ := ENNReal.pow_ne_top hA.2.ne
  have hBt0 : B ^ l.chunks.length ≠ 0 := pow_ne_zero _ hB.1.ne'
  have hBtt : B ^ l.chunks.length ≠ ∞ := ENNReal.pow_ne_top hB.2.ne
  rw [S13.normalizeOr, ite_eq_right (by
    rw [hN]; exact not_or.2 ⟨mul_ne_zero hAs0 hBt0, ENNReal.mul_ne_top hAst hBtt⟩),
    Measure.smul_apply, hN, smul_eq_mul]
  have h0 : S13.atomicLaw (P1402.blockMass l P) (goodFirst ℓ z n d) ≤
      2 ^ l.chunks.length * S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
        ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst ℓ z n d) := by
    rw [P1402.atomic_apply, P1402.atomic_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs
    · exact P1402.block_le_mix l P a
    · exact zero_le
  have h1 : S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
      ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst ℓ z n d) ≤
      (A ^ l.sweeps.length * K ^ l.sweeps.length) * ∏ j, P1298.runLaw (n j) (d j) := by
    let fw (a : Σ lengths : Fin l.sweeps.length → ℕ,
        ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
      if ∀ i, ℓ ≤ (a.1 i : ℝ) ∧ S12.integerEndpoint (fun k => (a.2 i k).1) = z i then
        ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) * ∏ k, stepW (a.2 i k) else 0
    let cw (a : Σ _ : Fin l.chunks.length → ℕ, Fin l.chunks.length → List ℕ) : ℝ≥0∞ :=
      if a.1 = n ∧ (fun j => ((a.2 j).sum : ℤ) - (a.1 j : ℤ)) = d then
        (∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)) *
          ∏ j, P1402.mixFactor (a.2 j) else 0
    have e : S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
        ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst ℓ z n d) =
        ∑' a : S13.RawReferenceStage StepDecoration l.sweeps.length l.chunks.length, fw a.1 * cw a.2 := by
      rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
      refine tsum_congr fun a => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable _).measurableSet,
        smul_eq_mul]
      by_cases ha1 : ∀ i, ℓ ≤ (a.1.1 i : ℝ) ∧
          S12.integerEndpoint (fun k => (a.1.2 i k).1) = z i
      · by_cases ha2 : a.2.1 = n ∧ (fun j => ((a.2.2 j).sum : ℤ) - (a.2.1 j : ℤ)) = d
        · have hm : a ∈ goodFirst ℓ z n d := ⟨ha1, ha2⟩
          rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
          simp only [fw, cw]
          rw [ite_eq_left ha1, ite_eq_left ha2]
          exact mul_assoc _ _ _
        · have hm : a ∉ goodFirst ℓ z n d := fun hm => ha2 hm.2
          rw [Set.indicator_of_notMem hm, mul_zero]
          simp only [cw]
          rw [ite_eq_right ha2, mul_zero]
      · have hm : a ∉ goodFirst ℓ z n d := fun hm => ha1 hm.1
        rw [Set.indicator_of_notMem hm, mul_zero]
        simp only [fw]
        rw [ite_eq_right ha1, zero_mul]
    rw [e, ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    refine mul_le_mul' ((sweeps_bound h l.sweeps.length _ ℓ K hK z).trans (le_of_eq ?_))
      (chunks_bound l.chunks.length P n d)
    simp [A, mul_pow]
  have h2 : (B ^ l.chunks.length)⁻¹ ≤ ENNReal.ofReal ((P / 2 * Real.exp (-1))⁻¹) ^ l.chunks.length := by
    rw [ENNReal.inv_pow, ENNReal.ofReal_inv_of_pos hp]
    exact pow_le_pow_left' (ENNReal.inv_le_inv.2 (count_lower P hP)) l.chunks.length
  rw [ENNReal.mul_inv (Or.inl hAs0) (Or.inl hAst)]
  calc _ ≤ (A ^ l.sweeps.length)⁻¹ * (B ^ l.chunks.length)⁻¹ * (2 ^ l.chunks.length *
          ((A ^ l.sweeps.length * K ^ l.sweeps.length) * ∏ j, P1298.runLaw (n j) (d j))) :=
        mul_le_mul_right (h0.trans (mul_le_mul_right h1 _)) _
    _ = ((A ^ l.sweeps.length)⁻¹ * A ^ l.sweeps.length) * (2 ^ l.chunks.length *
          (K ^ l.sweeps.length * (B ^ l.chunks.length)⁻¹ * ∏ j, P1298.runLaw (n j) (d j))) := by ring
    _ = 2 ^ l.chunks.length *
          (K ^ l.sweeps.length * (B ^ l.chunks.length)⁻¹ * ∏ j, P1298.runLaw (n j) (d j)) := by
        rw [ENNReal.inv_mul_cancel hAs0 hAst, one_mul]
    _ ≤ _ := by gcongr

end CriticalFK.P1430
