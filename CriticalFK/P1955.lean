import CriticalFK.P1955Free
import CriticalFK.P1955Mean
import CriticalFK.P1923Plan
import CriticalFK.P1295Limit

/-! P1955: `P1923.Gap1`, linear forms of the first coordinates have no atom at 0 in a weak limit of the scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1955
open I01

theorem lin_key (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (P : ℝ) (k : RawChartKey c) :
    P1923.lin c w (keyScales c P k) = (∑ i, w i * (k.2.2.1 i : ℝ)) / P := by
  rw [P1923.lin, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [keyScales, i.isLt, dite_true, Fin.eta]
  ring

/-- The reference gives small mass to a thin slab about the hyperplane. -/
theorem lin_small (c : FiniteChartCode) (hc : c.Separable) {w : Fin c.firsts → ℝ} (hw : w ≠ 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
      completedReferenceLaw c P {k | |P1923.lin c w (keyScales c P k)| < η} ≤ ENNReal.ofReal ε := by
  obtain ⟨θ, hθ, P₁, h1⟩ := reference_small c hc ε hε
  obtain ⟨η, hη, P₂, h2⟩ := slab_free c hw hθ
  refine ⟨η, hη, max P₁ P₂, fun P hP hP1 => ?_⟩
  refine (measure_mono fun k hk => ?_).trans (h1 P ((le_max_left _ _).trans hP) hP1 _
    (h2 P ((le_max_right _ _).trans hP) hP1))
  have hP0 : 0 < P := by linarith
  have h3 : |P1923.lin c w (keyScales c P k)| < η := hk
  rw [lin_key, abs_div, abs_of_pos hP0, div_lt_iff₀ hP0] at h3
  exact h3.le

theorem Gap1_of : CriticalFK.P1923.Gap1 := by
  intro c hc _ P hP1 hP w hw R₀ hR
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨η, hη, P₀, h⟩ := lin_small c hc hw ε hε
  have hop : IsOpen {s | |P1923.lin c w s| < η} :=
    isOpen_lt (P1923.lin_continuous c w).abs continuous_const
  refine (measure_mono fun s hs => ?_).trans (P1295.open_le hR hop ENNReal.coe_ne_top ?_)
  · change |P1923.lin c w s| < η
    rw [show P1923.lin c w s = 0 from hs, abs_zero]; exact hη
  · filter_upwards [hP.eventually_ge_atTop P₀] with j hj
    rw [Measure.map_apply (measurable_of_countable _) hop.measurableSet]
    have := h (P j) hj (hP1 j)
    rwa [ENNReal.ofReal_coe_nnreal] at this

#print axioms Gap1_of

end CriticalFK.P1955
