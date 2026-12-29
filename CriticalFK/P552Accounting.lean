import CriticalFK.I01DefsLocalCases
import Mathlib.Analysis.SpecificLimits.Basic

/-! The analytic part of arc accounting, with its primitive convergence
requirements explicit. It does not identify raw binding minima. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P552

theorem expression_scaled_tendsto {d r : ℕ} (a : S12.SlotExpression d r)
    (P : ℕ → ℝ) (Y : ℕ → F07.IntVec d) (e : ℕ → F07.IntVec r)
    (y : Fin d → ℝ) (hP : Tendsto P atTop atTop)
    (hY : ∀ i, Tendsto (fun j => (Y j i : ℝ) / P j) atTop (𝓝 (y i)))
    (he : ∀ i, Tendsto (fun j => (e j i : ℝ) / P j) atTop (𝓝 0)) :
    Tendsto (fun j => (a.eval (Y j) (e j) : ℝ) / P j) atTop
      (𝓝 (a.compile.macroscopic y)) := by
  induction a with
  | first i =>
    simpa [S12.SlotExpression.eval, S12.SlotExpression.compile,
      S12.IntegerRow.macroscopic, Pi.single_apply, ite_mul] using hY i
  | discrepancy i =>
    simpa [S12.SlotExpression.eval, S12.SlotExpression.compile,
      S12.IntegerRow.macroscopic] using he i
  | unit z =>
    have hz : Tendsto (fun j => (z : ℝ) / P j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (z : ℝ))).mul (tendsto_inv_atTop_zero.comp hP)
    simpa [S12.SlotExpression.eval, S12.SlotExpression.compile,
      S12.IntegerRow.macroscopic] using hz
  | add a b ha hb =>
    simpa [S12.SlotExpression.eval, S12.SlotExpression.compile,
      S12.IntegerRow.macroscopic, Int.cast_add, add_div, add_mul,
      Finset.sum_add_distrib] using ha.add hb
  | neg a ha =>
    simpa [S12.SlotExpression.eval, S12.SlotExpression.compile,
      S12.IntegerRow.macroscopic, Int.cast_neg, neg_div, neg_mul,
      Finset.sum_neg_distrib] using ha.neg

/-- The exact affine identity, convergence of first-scale coordinates, and
vanishing normalized discrepancies give the stated macroscopic row value. -/
theorem compiledRow_liminf {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (c : I01.FiniteChartCode)
    (z : Ω × I01.MosaicMarks) (q : I01.SlotRowQuery)
    (hq : ∃ a, I01.RowCompiles c q a)
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2)
    (hP : Tendsto p.scale atTop atTop)
    (hY : ∀ i : Fin c.key.schema.first.length,
      Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
        (p.scale j) z.2).Y i : ℝ) / p.scale j) atTop
          (𝓝 (I01.limitCoordinate p c z i)))
    (he : ∀ i : Fin c.key.schema.chunks,
      Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
        (p.scale j) z.2).e i : ℝ) / p.scale j) atTop (𝓝 0)) :
    liminf (fun j => ((I01.slotRowValue c.key (p.finite j z.1) (p.scale j)
      z.2 q).getD 0 : ℝ) / p.scale j) atTop =
        (I01.compiledRow c q).compile.macroscopic (fun i => I01.limitCoordinate p c z i) := by
  have h := expression_scaled_tendsto (I01.compiledRow c q) p.scale
    (fun j => (I01.chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y)
    (fun j => (I01.chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e)
    (fun i => I01.limitCoordinate p c z i) hP hY he
  have hc := I01.compiledRow_correct c q hq
  have ht : Tendsto (fun j => ((I01.slotRowValue c.key (p.finite j z.1)
      (p.scale j) z.2 q).getD 0 : ℝ) / p.scale j) atTop
      (𝓝 ((I01.compiledRow c q).compile.macroscopic
        (fun i => I01.limitCoordinate p c z i))) := by
    apply h.congr'
    filter_upwards [hr] with j hj
    rw [hc _ _ _ hj]
    rfl
  exact ht.liminf_eq

#print axioms expression_scaled_tendsto
#print axioms compiledRow_liminf

end CriticalFK.P552
