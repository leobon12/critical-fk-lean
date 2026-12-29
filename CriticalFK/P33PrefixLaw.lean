import CriticalFK.P33Words

/-! The exact likelihood of a prefix of the conditioned word, and reversal. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma word_singleton (h : LogTail w) {n : ℕ} (v : Fin n → S08.RawMove) :
    wordLaw w n {v} = ∏ i, moveLaw w {v i} := by
  have := h.isProbabilityMeasure_move
  exact Measure.pi_singleton _ _

lemma endpoint_append {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove) :
    S12.integerEndpoint (Fin.append u v) = S12.integerEndpoint u + S12.integerEndpoint v := by
  unfold S12.integerEndpoint
  rw [Fin.sum_univ_add]; simp

/-- The word law of a concatenation is the product law. -/
lemma word_append (h : LogTail w) (m r : ℕ) :
    ((wordLaw w m).prod (wordLaw w r)).map (fun p => Fin.append p.1 p.2) = wordLaw w (m + r) := by
  have := h.isProbabilityMeasure_word m
  have := h.isProbabilityMeasure_word r
  refine Measure.ext_of_singleton fun v => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton v)]
  have e : (fun p : (Fin m → S08.RawMove) × (Fin r → S08.RawMove) => Fin.append p.1 p.2) ⁻¹' {v} =
      {fun i => v (Fin.castAdd r i)} ×ˢ {fun i => v (Fin.natAdd m i)} := by
    ext ⟨u, u'⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · rintro rfl; constructor <;> funext i <;> simp
    · rintro ⟨rfl, rfl⟩; exact Fin.append_castAdd_natAdd
  rw [e, Measure.prod_prod, word_singleton h, word_singleton h, word_singleton h, Fin.prod_univ_add]

lemma ofReal_endMass (h : LogTail w) (n : ℕ) (z : S12.IntegerEndpoint) :
    ENNReal.ofReal (endMass w n z) = wordLaw w n {v | S12.integerEndpoint v = z} := by
  have := h.isProbabilityMeasure_word n
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma prefix_joint (h : LogTail w) {m r : ℕ} (z : S12.IntegerEndpoint) (u : Fin m → S08.RawMove) :
    wordLaw w (m + r) {v | (fun i => v (Fin.castAdd r i)) = u ∧ S12.integerEndpoint v = z} =
      wordLaw w m {u} * ENNReal.ofReal (endMass w r (z - S12.integerEndpoint u)) := by
  have := h.isProbabilityMeasure_word m
  have := h.isProbabilityMeasure_word r
  rw [← word_append h, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
    ofReal_endMass h, ← Measure.prod_prod]
  congr 1
  ext ⟨u', v⟩
  simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff, Fin.append_left, endpoint_append]
  constructor
  · rintro ⟨rfl, h2⟩; exact ⟨rfl, by rw [← h2]; abel⟩
  · rintro ⟨rfl, h2⟩; exact ⟨rfl, by rw [h2]; abel⟩

lemma wordBridge_eq (h : LogTail w) {n : ℕ} {z : S12.IntegerEndpoint} (hz : 0 < endMass w n z) :
    wordBridge w n z = (wordLaw w n {v | S12.integerEndpoint v = z})⁻¹ •
      (wordLaw w n).restrict {v | S12.integerEndpoint v = z} := by
  have := h.isProbabilityMeasure_word n
  unfold wordBridge S12.normalizeRestriction
  rw [ite_eq_left ⟨(ENNReal.toReal_pos_iff.1 hz).1, measure_lt_top _ _⟩]

theorem prefix_law (h : LogTail w) {m n : ℕ} (hmn : m ≤ n)
    {z : S12.IntegerEndpoint} (hz : 0 < endMass w n z) :
    IsProbabilityMeasure (wordBridge w n z) ∧
    (wordBridge w n z).map (takePrefix hmn) = (wordLaw w m).withDensity
      (fun u => ENNReal.ofReal (prefixLikelihood w m n z (S12.integerEndpoint u))) := by
  have := h.isProbabilityMeasure_word n
  have hz' := (ENNReal.toReal_pos_iff.1 hz).1
  rw [wordBridge_eq h hz]
  constructor
  · refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz'.ne' (measure_ne_top _ _)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine Measure.ext_of_singleton fun u => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u),
      Measure.smul_apply, Measure.restrict_apply (Set.to_countable _).measurableSet,
      withDensity_apply _ (measurableSet_singleton u), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac]
    have e : takePrefix hmn ⁻¹' {u} ∩ {v | S12.integerEndpoint v = z} =
        {v | (fun i => v (Fin.castAdd r i)) = u ∧ S12.integerEndpoint v = z} := by
      ext v; rfl
    rw [e, prefix_joint h, prefixLikelihood, Nat.add_sub_cancel_left,
      ENNReal.ofReal_div_of_pos hz, ofReal_endMass h (m + r) z, smul_eq_mul, smul_eq_mul,
      ENNReal.div_eq_inv_mul]
    ring

/-- Reversal of the word preserves its law and its displacement. -/
lemma word_rev (h : LogTail w) (n : ℕ) :
    (wordLaw w n).map (fun v => v ∘ Fin.rev) = wordLaw w n := by
  refine Measure.ext_of_singleton fun v => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton v)]
  have e : (fun v : Fin n → S08.RawMove => v ∘ Fin.rev) ⁻¹' {v} = {v ∘ Fin.rev} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  rw [e, word_singleton h, word_singleton h]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i => rfl

lemma endpoint_rev {n : ℕ} (v : Fin n → S08.RawMove) :
    S12.integerEndpoint (v ∘ Fin.rev) = S12.integerEndpoint v := by
  unfold S12.integerEndpoint
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl

lemma bridge_rev (h : LogTail w) {n : ℕ} {z : S12.IntegerEndpoint} (hz : 0 < endMass w n z) :
    (wordBridge w n z).map (fun v => v ∘ Fin.rev) = wordBridge w n z := by
  rw [wordBridge_eq h hz, Measure.map_smul]
  · congr 1
    conv_rhs => rw [← word_rev h n]
    rw [Measure.restrict_map (measurable_of_countable _) (Set.to_countable _).measurableSet]
    congr 2
    ext v; simp [endpoint_rev]
  · exact (measurable_of_countable _).aemeasurable

end CriticalFK.P33
