import CriticalFK.P604Defs
import InteractingSLE.Spec.Coupling.ProtectedKernel
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! P851: two finite measures on fields are compared on all events as soon as they are compared on continuous functions of finitely many values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 InteractingSLE InteractingSLE.Coupling

/-- In a metric space: continuous functions with values in `[0,1]` suffice. -/
theorem comp_metric {E : Type} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] {α β : Measure E} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {c : ℝ≥0∞} (h : ∀ f : E → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂α ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂β + c) {S : Set E} (hS : MeasurableSet S) : α S ≤ β S + c := by
  have hF : ∀ F : Set E, IsClosed F → α F ≤ β F + c := fun F mF => by
    have dp : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
    have dl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine le_of_tendsto_of_tendsto' (tendsto_lintegral_thickenedIndicator_of_isClosed α mF dp dl)
      ((tendsto_lintegral_thickenedIndicator_of_isClosed β mF dp dl).add_const c) fun n => ?_
    have := h (fun x => (thickenedIndicator (dp n) F x : ℝ)) (NNReal.continuous_coe.comp (thickenedIndicator (dp n) F).continuous)
      fun x => ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one (dp n) F x)⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using this
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨F, h1, h2, h3⟩ := hS.exists_isClosed_lt_add (measure_ne_top α S) (ENNReal.coe_pos.2 hε).ne'
  exact h3.le.trans (add_le_add_left ((hF F h2).trans (add_le_add_left (measure_mono h1) c)) _)

/-- **Comparison on all events.** -/
theorem comp_all {α β : Measure PField} [IsFiniteMeasure α] [IsFiniteMeasure β] {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∫⁻ k, ENNReal.ofReal (f fun i => k (φ i)) ∂α ≤ ∫⁻ k, ENNReal.ofReal (f fun i => k (φ i)) ∂β + c)
    {S : Set PField} (hS : MeasurableSet S) : α S ≤ β S + c := by
  -- cylinders
  have h1 : ∀ T ∈ measurableCylinders (fun _ : ℕ × ℕ => ℝ), α (genPairs pWin ⁻¹' T) ≤ β (genPairs pWin ⁻¹' T) + c := fun T hT => by
    rw [mem_measurableCylinders] at hT
    obtain ⟨s, B, hB, rfl⟩ := hT
    let e := s.equivFin
    let φ : Fin s.card → Test pWin := fun i => LQGMetric.distGen pWin (e.symm i)
    let pr : PField → (Fin s.card → ℝ) := fun k i => k (φ i)
    have mpr : Measurable pr := measurable_pi_iff.2 fun i => LQGMetric.measurable_distOn_apply _
    let r : (Fin s.card → ℝ) → (s → ℝ) := fun x j => x (e j)
    have mr : Measurable r := measurable_pi_iff.2 fun j => measurable_pi_apply _
    have e1 : genPairs pWin ⁻¹' cylinder s B = pr ⁻¹' (r ⁻¹' B) := by
      ext k
      have : (fun j : s => k (LQGMetric.distGen pWin (e.symm (e j)))) = fun j : s => k (LQGMetric.distGen pWin j) := by
        funext j; rw [e.symm_apply_apply]
      show (fun j : s => k (LQGMetric.distGen pWin j)) ∈ B ↔ (fun j : s => k (LQGMetric.distGen pWin (e.symm (e j)))) ∈ B
      rw [this]
    rw [e1, ← Measure.map_apply mpr (mr hB), ← Measure.map_apply mpr (mr hB)]
    refine comp_metric (fun f hf h01 => ?_) (mr hB)
    have mf : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
    rw [lintegral_map mf mpr, lintegral_map mf mpr]
    exact h _ φ f hf h01
  -- all events
  obtain ⟨T, mT, rfl⟩ : ∃ T, MeasurableSet T ∧ genPairs pWin ⁻¹' T = S := by
    have := LQGMetric.distOn_measurableSpace_eq_comap pWin
    rw [this] at hS
    exact hS
  have mg := measurable_genPairs pWin
  have gen : (MeasurableSpace.pi : MeasurableSpace (ℕ × ℕ → ℝ)) = MeasurableSpace.generateFrom (measurableCylinders fun _ : ℕ × ℕ => ℝ) :=
    generateFrom_measurableCylinders.symm
  rw [← Measure.map_apply mg mT, ← Measure.map_apply mg mT]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨C, hC, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := α.map (genPairs pWin) + β.map (genPairs pWin))
    isSetRing_measurableCylinders ⟨{univ}, countable_singleton _, by
      rintro _ rfl; exact isSetAlgebra_measurableCylinders.univ_mem, by simp⟩ gen mT hε2
  have mC : MeasurableSet C := .of_mem_measurableCylinders hC
  have h2 := h1 C hC
  rw [← Measure.map_apply mg mC, ← Measure.map_apply mg mC] at h2
  rw [Measure.add_apply] at hd
  have ha : α.map (genPairs pWin) T ≤ α.map (genPairs pWin) C + ε / 2 := by
    refine (measure_mono (t := C ∪ symmDiff C T) fun x hx => ?_).trans ((measure_union_le _ _).trans ?_)
    · by_cases hc : x ∈ C
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨hx, hc⟩)
    · gcongr; exact (le_add_right le_rfl).trans hd.le
  have hb : β.map (genPairs pWin) C ≤ β.map (genPairs pWin) T + ε / 2 := by
    refine (measure_mono (t := T ∪ symmDiff C T) fun x hx => ?_).trans ((measure_union_le _ _).trans ?_)
    · by_cases hc : x ∈ T
      · exact Or.inl hc
      · exact Or.inr (Or.inl ⟨hx, hc⟩)
    · gcongr; exact (le_add_left le_rfl).trans hd.le
  calc _ ≤ (β.map (genPairs pWin) T + ε / 2 + c) + ε / 2 := ha.trans (by gcongr; exact h2.trans (by gcongr))
    _ = β.map (genPairs pWin) T + c + (ε / 2 + ε / 2) := by ring
    _ = _ := by rw [ENNReal.add_halves]

end CriticalFK.P851
