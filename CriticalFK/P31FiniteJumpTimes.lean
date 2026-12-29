import CriticalFK.P31JumpStopping
import CriticalFK.P31CountClock

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma leb_univ : MoT.Lev.leb univ = ⊤ := by
  rw [MoT.Pf.S27_F1.leb_apply MeasurableSet.univ]
  simp

lemma jumpMeasure_positive_tail_zero (w : Path) {δ : ℝ}
    (h : ∀ t, MoT.Lev.jump (eval w) t ≤ δ) :
    jumpMeasure w (univ ×ˢ Ioi δ) = 0 := by
  rw [jumpMeasure, markMeasure_apply_indicator _ _ (MeasurableSet.univ.prod measurableSet_Ioi)]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_cases ht : MoT.Lev.jump (eval w) t ≠ 0
  · rw [indicator_of_mem (show t ∈ {t | MoT.Lev.jump (eval w) t ≠ 0} from ht)]
    exact indicator_of_notMem (by simpa using not_lt_of_ge (h t)) _
  · exact indicator_of_notMem ht _

theorem firstLargeJump_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {Y : Ω → Path}
    {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hatoms : ∀ᵐ ω ∂P, N ω = jumpMeasure (Y ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ firstLargeJump (Y ω) δ = t ∧
      δ < |MoT.Lev.jump (eval (Y ω)) t| := by
  have hpos : 0 < c * positiveWeight skew r / (r : ℝ) * δ ^ (-(r : ℝ)) :=
    mul_pos (div_pos (mul_pos hc (positiveWeight_pos skew r)) (lt_of_lt_of_le zero_lt_one r.property.1))
      (Real.rpow_pos_of_pos hδ _)
  have hmass : intensity c r skew (univ ×ˢ Ioi δ) = ⊤ := by
    rw [intensity, Measure.prod_prod, leb_univ, levy_positive_tail hc.le r skew hδ]
    exact ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
  have hz : P {ω | N ω (univ ×ˢ Ioi δ) = 0} = 0 := by
    rw [MoT.POIA.void hN (MeasurableSet.univ.prod measurableSet_Ioi), hmass, MoT.POIA.nexp_top]
  have hne : ∀ᵐ ω ∂P, N ω (univ ×ˢ Ioi δ) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hatoms, hne] with ω ha hn
  apply firstLargeJump_attained (Y ω) hδ
  by_contra! he
  apply hn
  rw [ha]
  exact jumpMeasure_positive_tail_zero _ (fun t => (le_abs_self _).trans (he t))

end CriticalFK.P31
