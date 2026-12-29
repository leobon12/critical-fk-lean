import CriticalFK.P933ForkData

/-! The extended lifetime follows from count-clock additivity, including
infinite durations. This step does not inspect any raw split. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933

theorem clock_sup_splice {f g : ℝ≥0 → ℝ} {σ b t : ℝ≥0}
    (hb : 0 < b) (hg : ∀ s, 0 ≤ g s)
    (hpre : ∀ s ≤ σ, f s ≤ t)
    (htail : ∀ s, f (σ + s) = (t : ℝ) + g (b * s)) :
    (⨆ s, ENNReal.ofReal (f s)) = (t : ℝ≥0∞) + ⨆ s, ENNReal.ofReal (g s) := by
  have hadd (s : ℝ≥0) : ENNReal.ofReal (f (σ + s)) =
      (t : ℝ≥0∞) + ENNReal.ofReal (g (b * s)) := by
    rw [htail, ENNReal.ofReal_add t.coe_nonneg (hg _), ENNReal.ofReal_coe_nnreal]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    by_cases hs : s ≤ σ
    · exact (ENNReal.ofReal_le_ofReal (hpre s hs)).trans (by simp)
    · have hsσ : σ ≤ s := (not_le.1 hs).le
      calc
        ENNReal.ofReal (f s) = ENNReal.ofReal (f (σ + (s - σ))) := by
          rw [add_tsub_cancel_of_le hsσ]
        _ = (t : ℝ≥0∞) + ENNReal.ofReal (g (b * (s - σ))) := hadd _
        _ ≤ _ := add_le_add le_rfl (le_iSup (fun r => ENNReal.ofReal (g r)) _)
  · rw [ENNReal.add_iSup]
    refine iSup_le fun s => ?_
    calc
      (t : ℝ≥0∞) + ENNReal.ofReal (g s) =
          ENNReal.ofReal (f (σ + s / b)) := by
        rw [hadd, mul_div_cancel₀ _ (ne_of_gt hb)]
      _ ≤ _ := le_iSup (fun r => ENNReal.ofReal (f r)) _

theorem lifetime_of_clocks {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : ForkClocks D) :
    (redirected z c a u w).1 = t + (selectedChild c a u w t).1 := by
  rw [selectedChild_eq D]
  change S05.duration 2 (redirectDisk z a u w) (redirectGeometry z c a u w) =
    (t : ℝ≥0∞) + S05.duration 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch)
  exact clock_sup_splice D.rate_pos H.nonneg H.before H.tail

end CriticalFK.P933
