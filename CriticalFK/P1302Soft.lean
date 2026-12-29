import Mathlib

/-! P1302, measure theory without FK: domination up to a small mass gives uniformly small tails
of the clipped density; estimates through the atoms of a countable key. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1302

/-- If `A ≤ ε + C * R` on all events, then the mass where the density exceeds `m+1` is small. -/
theorem tail_of_dominated {E : Type*} [MeasurableSpace E] (A R : Measure E) [IsFiniteMeasure R]
    {ε C K : ℝ≥0∞} (m : ℕ) (hK : A univ ≤ K)
    (h : ∀ V, MeasurableSet V → A V ≤ ε + C * R V) :
    ∫⁻ e, 1 - min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e) ∂A ≤ ε + C * (K / ((m : ℝ≥0∞) + 1)) := by
  set B : Set E := {e | (m : ℝ≥0∞) + 1 < A.rnDeriv R e}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (Measure.measurable_rnDeriv A R)
  have hm0 : (m : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hmt : (m : ℝ≥0∞) + 1 ≠ ∞ := by finiteness
  have h1 : ∫⁻ e, 1 - min 1 (((m : ℝ≥0∞) + 1) / A.rnDeriv R e) ∂A ≤ A B := by
    rw [← lintegral_indicator_one hB]
    refine lintegral_mono fun e => ?_
    by_cases he : e ∈ B
    · rw [indicator_of_mem he]
      exact tsub_le_self
    · rw [indicator_of_notMem he]
      have hle : A.rnDeriv R e ≤ (m : ℝ≥0∞) + 1 := not_lt.mp he
      have : 1 ≤ ((m : ℝ≥0∞) + 1) / A.rnDeriv R e := by
        rw [ENNReal.le_div_iff_mul_le (.inr hm0) (.inr hmt), one_mul]
        exact hle
      simp [this]
  have h2 : ((m : ℝ≥0∞) + 1) * R B ≤ K := calc
    _ = ∫⁻ _ in B, ((m : ℝ≥0∞) + 1) ∂(R) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ e in B, A.rnDeriv R e ∂(R) := setLIntegral_mono' hB fun e he => he.le
    _ ≤ A B := Measure.setLIntegral_rnDeriv_le B
    _ ≤ K := (measure_mono (subset_univ _)).trans hK
  have h3 : R B ≤ K / ((m : ℝ≥0∞) + 1) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hm0) (.inl hmt), mul_comm]
    exact h2
  calc _ ≤ A B := h1
    _ ≤ ε + C * R B := h B hB
    _ ≤ _ := by gcongr

/-- One number m for a whole sequence. -/
theorem exists_level {ε : ℝ} (hε : 0 < ε) {C K : ℝ≥0∞} (hC : C ≠ ∞) (hK : K ≠ ∞) :
    ∃ m : ℕ, C * (K / ((m : ℝ≥0∞) + 1)) ≤ ENNReal.ofReal ε := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.mul_ne_top hC hK) hε')
  refine ⟨m, ?_⟩
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  have h1 := (ENNReal.div_le_iff_le_mul (.inl hε') (.inl ENNReal.ofReal_ne_top)).mp hm.le
  calc C * K ≤ (m : ℝ≥0∞) * ENNReal.ofReal ε := h1
    _ ≤ _ := by rw [mul_comm]; gcongr; exact le_self_add

/-- A measurable event is estimated through the atoms of a countable key. -/
theorem through_atoms {X K U : Type*} [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSpace U] [Countable K] [MeasurableSingletonClass K] (μ : Measure X)
    (ρ : Measure K) (π : Measure U) [SFinite π] (key : X → K) (seed : X → U) (G : Set X)
    (b : K → ℝ≥0∞)
    (h : ∀ k (S : Set U), MeasurableSet S →
      μ (G ∩ {x | key x = k ∧ seed x ∈ S}) ≤ b k * π S)
    (C : ℝ≥0∞) (W : Set K) (hW : ∀ k ∈ W, b k ≤ C * ρ {k}) (V : Set (K × U))
    (hV : MeasurableSet V) :
    μ (G ∩ {x | (key x, seed x) ∈ V ∧ key x ∈ W}) ≤ C * (ρ.prod π) V := by
  have hS : ∀ k : K, MeasurableSet {u | (k,u) ∈ V} := fun k => measurable_prodMk_left hV
  have h1 : G ∩ {x | (key x, seed x) ∈ V ∧ key x ∈ W} ⊆
      ⋃ k ∈ W, G ∩ {x | key x = k ∧ seed x ∈ {u | (k,u) ∈ V}} := by
    rintro x ⟨hG, hx, hk⟩
    exact mem_iUnion₂.mpr ⟨key x, hk, hG, rfl, hx⟩
  calc _ ≤ ∑' k : W, μ (G ∩ {x | key x = k ∧ seed x ∈ {u | (k.1,u) ∈ V}}) :=
        (measure_mono h1).trans (measure_biUnion_le _ (to_countable W) _)
    _ ≤ ∑' k : W, C * (ρ {k.1} * π {u | (k.1,u) ∈ V}) := by
        refine ENNReal.tsum_le_tsum fun k => (h k _ (hS k)).trans ?_
        rw [← mul_assoc]
        gcongr
        exact hW k k.2
    _ ≤ ∑' k : K, C * (ρ {k} * π {u | (k,u) ∈ V}) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun k : K => C * (ρ {k} * π {u | (k,u) ∈ V}))
    _ = _ := by
        rw [ENNReal.tsum_mul_left, Measure.prod_apply hV, lintegral_countable']
        simp only [mul_comm]
        rfl

end CriticalFK.P1302
