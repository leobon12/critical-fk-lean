import CriticalFK.P884First
import CriticalFK.P966Reference

/-! P884: the first stage of a block with the size-biased run of the central ring (K32, `headBias`). The bias does not see the size, and the
normalizer is the same, so the two lemmas on the first stage carry over: small sets by `P966.bias_small`, atoms by the factor `headBias`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P884
open I01 P966

theorem bias_counts {k : ℕ} (l : ReferenceLayout k) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 2 ≤ P →
    2 ≤ F05.peelingTime P → biasLaw l P (counts l.sweeps.length l.chunks.length K P)ᶜ ≤ ENNReal.ofReal δ := by
  obtain ⟨d, hd, hb⟩ := bias_small l (ENNReal.ofReal_pos.2 hδ)
  have hm : min d 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h0 : 0 < (min d 1).toReal := ENNReal.toReal_pos (lt_min hd one_pos).ne' hm
  obtain ⟨K, hK, h⟩ := counts_law l.sweeps.length l.chunks.length h0
  refine ⟨K, hK, fun P hP hT => hb P (by linarith) _ ((h P hP hT).trans ?_)⟩
  rw [ENNReal.ofReal_toReal hm]
  exact min_le_left _ _

theorem bias_atom {k : ℕ} (l : ReferenceLayout k) {P : ℝ} (hP : 1 < P) (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    biasLaw l P {a} = headBias l a * stageLaw l.sweeps.length l.chunks.length P {a} := by
  obtain ⟨-, h0, h1⟩ := stage_atom hP a
  have hu : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := l.sweeps.length) (chunks := l.chunks.length)) univ =
      (∏ _i : Fin l.sweeps.length, countTotal (F05.peelingTime P)) * ∏ _j : Fin l.chunks.length, countTotal P := by
    rw [P309.atomicLaw_univ, stage_total]
  have e : S13.atomicLaw (P1402.blockMass l P) {a} = P1402.blockMass l P a := Measure.sum_smul_dirac_singleton
  have e' : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := l.sweeps.length) (chunks := l.chunks.length)) {a} =
    S13.rawReferenceMass stepDecorationMass P a := Measure.sum_smul_dirac_singleton
  rw [biasLaw, stageLaw, S13.normalizeOr, S13.normalizeOr, P1402.block_total, hu, ite_eq_right (not_or.2 ⟨h0, h1⟩),
    ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, e, e', P1402.blockMass]
  ring

theorem bias_top {k : ℕ} (l : ReferenceLayout k) (a : ReferenceRaw l.sweeps.length l.chunks.length) : headBias l a ≠ ∞ := by
  refine ENNReal.prod_ne_top fun i _ => ?_
  split_ifs
  · exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩) two_ne_zero
  · exact ENNReal.one_ne_top

theorem bias_compare {k : ℕ} (l : ReferenceLayout k) {K M : ℝ} (hK : 0 < K) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ P P' : ℝ, 2 ≤ P → 2 ≤ P' → 2 ≤ F05.peelingTime P → 2 ≤ F05.peelingTime P' →
      P ≤ M * P' → P' ≤ M * P → F05.peelingTime P ≤ M * F05.peelingTime P' →
      F05.peelingTime P' ≤ M * F05.peelingTime P → ∀ a ∈ counts l.sweeps.length l.chunks.length K P',
      biasLaw l P' {a} ≤ ENNReal.ofReal C * biasLaw l P {a} := by
  obtain ⟨C, hC, h⟩ := stage_compare l.sweeps.length l.chunks.length hK hM
  refine ⟨C, hC, fun P P' hP hP' hT hT' h1 h2 h3 h4 a ha => ?_⟩
  rw [bias_atom l (by linarith), bias_atom l (by linarith), mul_left_comm]
  exact mul_le_mul_right (h P P' hP hP' hT hT' h1 h2 h3 h4 a ha) _
end CriticalFK.P884
