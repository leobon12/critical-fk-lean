import CriticalFK.P1956Word
import CriticalFK.P1430Density
import CriticalFK.P1431Fibre

/-! P1956: row density of the independent blocks (as P1430, P1431Fibre), with a property of every retained word whose layers are known. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1956
open I01 P1298 P1430

/-- The word of a retained sweep. -/
def rawWord {s t : ℕ} (a : ReferenceRaw s t) (i : Fin s) : List S08.RawMove := List.ofFn fun q => (a.1.2 i q).1

/-- Decorated words with an event. -/
theorem words_event (m : ℕ) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ) :
    (∑' w : Fin m → S08.RawMove × StepDecoration,
      if S12.integerEndpoint (fun k => (w k).1) = z ∧ Q (List.ofFn fun k => (w k).1) then ∏ k, stepW (w k) else 0) = event m Q z := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => S08.RawMove) (fun _ => StepDecoration)).symm.tsum_eq, ENNReal.tsum_prod']
  have h1 : ∀ u : Fin m → S08.RawMove, (∑' e : Fin m → StepDecoration,
      if S12.integerEndpoint u = z ∧ Q (List.ofFn u) then ∏ k, stepW (u k, e k) else 0) =
      if S12.integerEndpoint u = z ∧ Q (List.ofFn u) then words m {u} else 0 := by
    intro u
    split_ifs
    · rw [P309.tsum_fin_prod m (fun k e => stepW (u k, e)), P1297.rawWord_singleton raw_law,
        P1297.rawWordWeight, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun k _ => stepW_sum _
    · simp
  refine (tsum_congr h1).trans ?_
  simpa [Set.indicator_apply, event] using
    Measure.tsum_indicator_apply_singleton (words m) {w | S12.integerEndpoint w = z ∧ Q (List.ofFn w)} MeasurableSet.of_discrete

/-- Long retained sweeps with prescribed end points and properties. -/
theorem sweeps_event (s : ℕ) (P δ : ℝ) (Q : Fin s → List S08.RawMove → Prop) (z : Fin s → ℤ × ℤ) :
    (∑' a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      if ∀ i, δ * F05.peelingTime P ≤ (a.1 i : ℝ) ∧ S12.integerEndpoint (fun k => (a.2 i k).1) = z i ∧ Q i (List.ofFn fun k => (a.2 i k).1) then
        ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) * ∏ k, stepW (a.2 i k) else 0) = ∏ i, layer P δ (Q i) (z i) := by
  set T := F05.peelingTime P
  rw [ENNReal.tsum_sigma']
  have h1 : ∀ l : Fin s → ℕ, (∑' w : ∀ i, Fin (l i) → S08.RawMove × StepDecoration,
      if ∀ i, δ * T ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i ∧ Q i (List.ofFn fun k => (w i k).1) then
        ∏ i, S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0) =
      ∏ i, if δ * T ≤ (l i : ℝ) then S13.positiveCountMass T (l i) * event (l i) (Q i) (z i) else 0 := by
    intro l
    have e : ∀ w : ∀ i, Fin (l i) → S08.RawMove × StepDecoration,
        (if ∀ i, δ * T ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i ∧ Q i (List.ofFn fun k => (w i k).1) then
          ∏ i, S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0) =
        ∏ i, if δ * T ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w i k).1) = z i ∧ Q i (List.ofFn fun k => (w i k).1) then
          S13.positiveCountMass T (l i) * ∏ k, stepW (w i k) else 0 := by
      intro w
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
    simp_rw [e]
    rw [P562.tsum_fin_dependent_prod
      (fun i (w : Fin (l i) → S08.RawMove × StepDecoration) =>
        if δ * T ≤ (l i : ℝ) ∧ S12.integerEndpoint (fun k => (w k).1) = z i ∧ Q i (List.ofFn fun k => (w k).1) then
          S13.positiveCountMass T (l i) * ∏ k, stepW (w k) else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hl : δ * T ≤ (l i : ℝ)
    · simp only [hl, true_and, ite_true]
      rw [tsum_congr fun w => (mul_ite_zero _ _ _).symm, ENNReal.tsum_mul_left, words_event]
    · simp [hl]
  rw [tsum_congr h1, P309.tsum_fin_prod s (fun i (n : ℕ) => if δ * T ≤ (n : ℝ) then S13.positiveCountMass T n * event n (Q i) (z i) else 0)]
  rfl

/-- First stages with long sweeps, prescribed end points, properties, counts and discrepancies. -/
def goodFirst {s t : ℕ} (ℓ : ℝ) (Q : Fin s → List S08.RawMove → Prop) (z : Fin s → ℤ × ℤ) (n : Fin t → ℕ) (d : Fin t → ℤ) :
    Set (ReferenceRaw s t) :=
  {a | (∀ i, ℓ ≤ (a.1.1 i : ℝ) ∧ rawEndpoint a i = z i ∧ Q i (rawWord a i)) ∧ a.2.1 = n ∧ rawDiscrepancy a = d}

/-- Law of the first stage on such a set; the normalizers of the sweeps cancel. -/
theorem first_event {k : ℕ} (l : ReferenceLayout k) (P δ : ℝ) (hP : 1 < P)
    (Q : Fin l.sweeps.length → List S08.RawMove → Prop) (K : ℝ≥0∞)
    (hK : ∀ z : Fin l.sweeps.length → ℤ × ℤ, ∏ i, layer P δ (Q i) (z i) ≤ (∑' n, S13.positiveCountMass (F05.peelingTime P) n) ^ l.sweeps.length * K)
    (cem : ReferenceRaw l.sweeps.length l.chunks.length) (z : Fin l.sweeps.length → ℤ × ℤ)
    (n : Fin l.chunks.length → ℕ) (d : Fin l.chunks.length → ℤ) :
    S13.normalizeOr cem (S13.atomicLaw (P1402.blockMass l P)) (goodFirst (δ * F05.peelingTime P) Q z n d) ≤
      2 ^ l.chunks.length * (K *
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
  have hN := (P1402.block_total l P).trans (normalizer raw_law l.sweeps.length l.chunks.length P)
  have hp : 0 < P / 2 * Real.exp (-1) := by have := Real.exp_pos (-1); nlinarith
  have hAs0 : A ^ l.sweeps.length ≠ 0 := pow_ne_zero _ hA.1.ne'
  have hAst : A ^ l.sweeps.length ≠ ∞ := ENNReal.pow_ne_top hA.2.ne
  have hBt0 : B ^ l.chunks.length ≠ 0 := pow_ne_zero _ hB.1.ne'
  have hBtt : B ^ l.chunks.length ≠ ∞ := ENNReal.pow_ne_top hB.2.ne
  rw [S13.normalizeOr, ite_eq_right (by
    rw [hN]; exact not_or.2 ⟨mul_ne_zero hAs0 hBt0, ENNReal.mul_ne_top hAst hBtt⟩),
    Measure.smul_apply, hN, smul_eq_mul]
  have h0 : S13.atomicLaw (P1402.blockMass l P) (goodFirst (δ * F05.peelingTime P) Q z n d) ≤
      2 ^ l.chunks.length * S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
        ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst (δ * F05.peelingTime P) Q z n d) := by
    rw [P1402.atomic_apply, P1402.atomic_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs
    · exact P1402.block_le_mix l P a
    · exact zero_le
  have h1 : S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
      ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst (δ * F05.peelingTime P) Q z n d) ≤
      (A ^ l.sweeps.length * K) * ∏ j, P1298.runLaw (n j) (d j) := by
    let fw (a : Σ lengths : Fin l.sweeps.length → ℕ,
        ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
      if ∀ i, δ * F05.peelingTime P ≤ (a.1 i : ℝ) ∧ S12.integerEndpoint (fun k => (a.2 i k).1) = z i ∧ Q i (List.ofFn fun k => (a.2 i k).1) then
        ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) * ∏ k, stepW (a.2 i k) else 0
    let cw (a : Σ _ : Fin l.chunks.length → ℕ, Fin l.chunks.length → List ℕ) : ℝ≥0∞ :=
      if a.1 = n ∧ (fun j => ((a.2 j).sum : ℤ) - (a.1 j : ℤ)) = d then
        (∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)) *
          ∏ j, P1402.mixFactor (a.2 j) else 0
    have e : S13.atomicLaw (fun a : ReferenceRaw l.sweeps.length l.chunks.length => S13.rawReferenceMass stepDecorationMass P a *
        ∏ j, P1402.mixFactor (a.2.2 j)) (goodFirst (δ * F05.peelingTime P) Q z n d) =
        ∑' a : S13.RawReferenceStage StepDecoration l.sweeps.length l.chunks.length, fw a.1 * cw a.2 := by
      rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
      refine tsum_congr fun a => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable _).measurableSet,
        smul_eq_mul]
      by_cases ha1 : ∀ i, δ * F05.peelingTime P ≤ (a.1.1 i : ℝ) ∧
          S12.integerEndpoint (fun k => (a.1.2 i k).1) = z i ∧ Q i (List.ofFn fun k => (a.1.2 i k).1)
      · by_cases ha2 : a.2.1 = n ∧ (fun j => ((a.2.2 j).sum : ℤ) - (a.2.1 j : ℤ)) = d
        · have hm : a ∈ goodFirst (δ * F05.peelingTime P) Q z n d := ⟨ha1, ha2⟩
          rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
          simp only [fw, cw]
          rw [ite_eq_left ha1, ite_eq_left ha2]
          exact mul_assoc _ _ _
        · have hm : a ∉ goodFirst (δ * F05.peelingTime P) Q z n d := fun hm => ha2 hm.2
          rw [Set.indicator_of_notMem hm, mul_zero]
          simp only [cw]
          rw [ite_eq_right ha2, mul_zero]
      · have hm : a ∉ goodFirst (δ * F05.peelingTime P) Q z n d := fun hm => ha1 hm.1
        rw [Set.indicator_of_notMem hm, mul_zero]
        simp only [fw]
        rw [ite_eq_right ha1, zero_mul]
    rw [e, ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact mul_le_mul' ((le_of_eq (sweeps_event l.sweeps.length P δ Q z)).trans (hK z)) (chunks_bound l.chunks.length P n d)
  have h2 : (B ^ l.chunks.length)⁻¹ ≤ ENNReal.ofReal ((P / 2 * Real.exp (-1))⁻¹) ^ l.chunks.length := by
    rw [ENNReal.inv_pow, ENNReal.ofReal_inv_of_pos hp]
    exact pow_le_pow_left' (ENNReal.inv_le_inv.2 (count_lower P hP)) l.chunks.length
  rw [ENNReal.mul_inv (Or.inl hAs0) (Or.inl hAst)]
  calc _ ≤ (A ^ l.sweeps.length)⁻¹ * (B ^ l.chunks.length)⁻¹ * (2 ^ l.chunks.length *
          ((A ^ l.sweeps.length * K) * ∏ j, P1298.runLaw (n j) (d j))) :=
        mul_le_mul_right (h0.trans (mul_le_mul_right h1 _)) _
    _ = ((A ^ l.sweeps.length)⁻¹ * A ^ l.sweeps.length) * (2 ^ l.chunks.length *
          (K * (B ^ l.chunks.length)⁻¹ * ∏ j, P1298.runLaw (n j) (d j))) := by ring
    _ = 2 ^ l.chunks.length *
          (K * (B ^ l.chunks.length)⁻¹ * ∏ j, P1298.runLaw (n j) (d j)) := by
        rw [ENNReal.inv_mul_cancel hAs0 hAst, one_mul]
    _ ≤ _ := by gcongr

end CriticalFK.P1956
