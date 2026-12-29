import CriticalFK.P1844Tree
import CriticalFK.P1844Marks
import CriticalFK.P1823Plan

/-! P1844: `P1823.Gap3`: neutral marks, and rational fractions between two different cuts, are no jump times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1844
open I01 P1153 P1159

theorem jumpAt_node {t : S12.PrimaryInput} {a : S12.Address} {v : S12.PrimaryNode} (h : t a = .inr v) (τ : ℝ≥0) :
    jumpAt a (t, τ) = G (path v) τ := by simp [jumpAt, h]

/-- **Gap3 of P1823.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1823.Gap3 := by
  intro Ω _ p hp
  obtain ⟨pP, mt, -⟩ := hp.basic
  have := P599.Cut.markLaw_sfinite
  -- a mark with weight w > 0, plus a multiple of a start or jump
  have A1 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (a : S12.Address) (e : {e : ℚ × ℚ × ℚ // e.1 < e.2.1 ∧ 0 < e.2.2}) (k : ℕ) (r : ℚ),
      ∀ θ σ : ℝ≥0, (θ = 0 ∨ jumpAt a ((p.limit z.1).tree, θ) ≠ 0) →
        (σ : ℝ) = e.1.2.2 * mosaicTime z.2 (.mark e.1.1 e.1.2.1 k) + r * θ → jumpAt a ((p.limit z.1).tree, σ) = 0 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun e => ae_all_iff.2 fun k => ae_all_iff.2 fun r => ?_
    refine mix_ae mt a (C := fun m => e.1.2.2 * mosaicTime m (.mark e.1.1 e.1.2.1 k)) ((P532.mosaicTime_measurable _).const_mul _) (fun S hS => ?_) r
    have hb : (0 : ℝ) < e.1.2.2 * ((e.1.2.1 : ℝ) - e.1.1) :=
      mul_pos (by exact_mod_cast e.2.2) (sub_pos.2 (by exact_mod_cast e.2.1))
    filter_upwards [seeds_avoid hS k k (e.1.2.2 * e.1.1) hb le_rfl] with m hm
    convert hm using 1
    simp only [mosaicTime]; ring_nf
  -- two marks
  have A2 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (a : S12.Address) (e e' : {e : ℚ × ℚ // e.1 < e.2}) (k k' : ℕ) (r : {r : ℚ // 0 < r ∧ r < 1}),
      ∀ θ σ : ℝ≥0, (θ = 0 ∨ jumpAt a ((p.limit z.1).tree, θ) ≠ 0) →
        (σ : ℝ) = ((1 - r.1) * mosaicTime z.2 (.mark e.1.1 e.1.2 k) + r.1 * mosaicTime z.2 (.mark e'.1.1 e'.1.2 k')) + 0 * θ →
          jumpAt a ((p.limit z.1).tree, σ) = 0 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun e => ae_all_iff.2 fun e' => ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ae_all_iff.2 fun r => ?_
    refine mix_ae mt a (C := fun m => (1 - r.1) * mosaicTime m (.mark e.1.1 e.1.2 k) + r.1 * mosaicTime m (.mark e'.1.1 e'.1.2 k'))
      (((P532.mosaicTime_measurable _).const_mul _).add ((P532.mosaicTime_measurable _).const_mul _)) (fun S hS => ?_) 0
    have r0 : (0 : ℝ) < r.1 := by exact_mod_cast r.2.1
    have r1 : (r.1 : ℝ) < 1 := by exact_mod_cast r.2.2
    have hb : (0 : ℝ) < (1 - r.1) * ((e.1.2 : ℝ) - e.1.1) := mul_pos (sub_pos.2 r1) (sub_pos.2 (by exact_mod_cast e.2))
    have hc : (0 : ℝ) < r.1 * ((e'.1.2 : ℝ) - e'.1.1) := mul_pos r0 (sub_pos.2 (by exact_mod_cast e'.2))
    filter_upwards [seeds_avoid hS k k' ((1 - r.1) * e.1.1 + r.1 * e'.1.1) hb hc.le] with m hm
    convert hm using 1
    simp only [mosaicTime]; ring_nf
  filter_upwards [A1, A2, Measure.quasiMeasurePreserving_fst.ae (tree_ratio h1 h3 hp)] with z B1 B2 B3 a v hv
  have ej := jumpAt_node hv
  refine ⟨fun lo hi k σ _ hlt hσ => ?_, fun θ θ' c c' hne r r0 r1 σ hσ => ?_⟩
  · rw [← ej]
    exact B1 a ⟨(lo, hi, 1), hlt, one_pos⟩ k 0 0 σ (.inl rfl) (by simp [hσ])
  · have q1 : ∀ {θ : ℝ≥0}, (θ = 0 ∨ G (path v) θ ≠ 0) → (θ = 0 ∨ jumpAt a ((p.limit z.1).tree, θ) ≠ 0) := fun h => by rwa [ej]
    rcases or_assoc.2 c with d | ⟨lo, hi, k, -, hlt, d⟩ <;> rcases or_assoc.2 c' with d' | ⟨lo', hi', k', -, hlt', d'⟩
    · exact B3 a v hv θ θ' d d' hne r r0 r1 σ hσ
    · rw [← ej]
      refine B1 a ⟨(lo', hi', r), hlt', r0⟩ k' (1 - r) θ σ (q1 d) ?_
      dsimp only
      rw [← d', hσ]; push_cast; ring
    · rw [← ej]
      refine B1 a ⟨(lo, hi, 1 - r), hlt, sub_pos.2 r1⟩ k r θ' σ (q1 d') ?_
      dsimp only
      rw [← d, hσ]; push_cast; ring
    · rw [← ej]
      refine B2 a ⟨(lo, hi), hlt⟩ ⟨(lo', hi'), hlt'⟩ k k' ⟨r, r0, r1⟩ 0 σ (.inl rfl) ?_
      dsimp only
      rw [← d, ← d', hσ]; ring

end CriticalFK.P1844
#print axioms CriticalFK.P1844.Gap3_of
#check (CriticalFK.P1844.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1823.Gap3)
