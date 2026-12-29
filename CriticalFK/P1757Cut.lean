import CriticalFK.P1757Soft
import CriticalFK.P1405Tight

/-! P1757: normalized cut laws; lattice cells in the plane; the cut words of one sweep as an
integral over endpoints. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P1757
open I01

/-- Removal of a small part of the mass changes the normalized law by little. -/
theorem cut_compare {A : Type} [MeasurableSpace A] (μ μ' : Measure A) [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (hle : μ' ≤ μ) (h0 : μ' univ ≠ 0) (ε : ℝ≥0∞)
    (h : μ univ ≤ μ' univ + ε * μ univ) (S : Set A) (hS : MeasurableSet S) :
    unit μ S ≤ unit μ' S + ε := by
  have h1 : μ univ ≠ 0 := fun hz => h0 (le_antisymm ((hle univ).trans hz.le) zero_le)
  have key : μ S ≤ μ' S + ε * μ univ := by
    have e1 := measure_add_measure_compl (μ := μ) hS
    have e2 := measure_add_measure_compl (μ := μ') hS
    have h2 : μ S + μ Sᶜ ≤ μ' S + ε * μ univ + μ Sᶜ := by
      rw [e1]
      calc _ ≤ _ := h
        _ = μ' S + μ' Sᶜ + ε * μ univ := by rw [e2]
        _ ≤ μ' S + μ Sᶜ + ε * μ univ := by gcongr
        _ = _ := by rw [add_right_comm]
    exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h2
  simp only [unit, Measure.smul_apply, smul_eq_mul]
  calc _ ≤ (μ univ)⁻¹ * (μ' S + ε * μ univ) := by gcongr
    _ = (μ univ)⁻¹ * μ' S + ε := by
        rw [mul_add, mul_left_comm, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _), mul_one]
    _ ≤ _ := by gcongr

theorem unit_smul {A : Type} [MeasurableSpace A] (μ : Measure A) {c : ℝ≥0∞} (h0 : c ≠ 0)
    (h1 : c ≠ ∞) : unit (c • μ) = unit μ := by
  rw [unit, unit, Measure.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (.inl h0) (.inl h1), mul_right_comm, ENNReal.inv_mul_cancel h0 h1, one_mul]

theorem unit_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) {φ : A → B}
    (h : Measurable φ) : unit (μ.map φ) = (unit μ).map φ := by
  rw [unit, unit, Measure.map_smul _ h.aemeasurable, Measure.map_apply h .univ, preimage_univ]

/-- Normalized laws with a default for a zero mass. -/
def unitOr {N : Type} [MeasurableSpace N] (d μ : Measure N) : Measure N :=
  if μ univ = 0 then d else unit μ

theorem unitOr_probability {N : Type} [MeasurableSpace N] (d μ : Measure N)
    [IsProbabilityMeasure d] [IsFiniteMeasure μ] : IsProbabilityMeasure (unitOr d μ) := by
  unfold unitOr; split_ifs with h
  · infer_instance
  · exact unit_probability μ h

theorem mass_eventually {N : Type} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {μ : ℕ → Measure N} {ν : Measure N} (h : S03.WeakLimit μ ν) (h0 : ν univ ≠ 0) :
    ∀ᶠ j in atTop, μ j univ ≠ 0 := by
  have := h.1
  have := h.2.1
  have h1 := h.2.2 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
  have h2 : 0 < ν.real univ := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  filter_upwards [h1.eventually (lt_mem_nhds h2)] with j hj hz
  rw [measureReal_def, hz] at hj; simp at hj

theorem unitOr_limit {N : Type} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {μ : ℕ → Measure N} {ν : Measure N} (d : ℕ → Measure N) (hd : ∀ j, IsProbabilityMeasure (d j))
    (h : S03.WeakLimit μ ν) (h0 : ν univ ≠ 0) :
    S03.WeakLimit (fun j => unitOr (d j) (μ j)) (unit ν) := by
  have := h.1
  have := h.2.1
  refine ⟨fun j => (have := unitOr_probability (d j) (μ j); inferInstance),
    (have := unit_probability ν h0; inferInstance), fun f => ?_⟩
  have h1 := (h.2.2 f).div (h.2.2 (BoundedContinuousFunction.const _ 1)) (by
    change ∫ _x, (1:ℝ) ∂ν ≠ 0
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩)
  rw [unit_integral]
  refine h1.congr' ?_
  filter_upwards [mass_eventually h h0] with j hj
  rw [unitOr, ite_eq_right hj, unit_integral]; rfl

/-- Weak convergence can be tested by integrals of nonnegative functions. -/
theorem weak_of_lintegral {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → Measure E) (ν : Measure E) (hμ : ∀ j, IsFiniteMeasure (μ j)) (hν : IsFiniteMeasure ν)
    (h : ∀ f : E →ᵇ ℝ≥0, Tendsto (fun j => ∫⁻ x, f x ∂μ j) atTop (𝓝 (∫⁻ x, f x ∂ν))) :
    S03.WeakLimit μ ν := by
  let F : ℕ → FiniteMeasure E := fun j => ⟨μ j, hμ j⟩
  let F0 : FiniteMeasure E := ⟨ν, hν⟩
  have h1 : Tendsto F atTop (𝓝 F0) := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2 h
  exact ⟨hμ, hν, FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h1⟩

theorem lintegral_real {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E →ᵇ ℝ≥0) :
    ∫⁻ x, f x ∂μ = ENNReal.ofReal (∫ x, (f x : ℝ) ∂μ) := by
  have h : Integrable (fun x => (f x : ℝ)) μ := by
    refine Integrable.of_bound (C := nndist f 0)
      (NNReal.continuous_coe.comp f.continuous).measurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    refine (NNReal.norm_eq _).le.trans ?_
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => (f x).2)]
  simp

/-! ### Cells of the plane -/

def cell (P : ℝ) (u : ℝ × ℝ) : ℤ × ℤ := (⌊P * u.1⌋, ⌊P * u.2⌋)

theorem cell_measurable (P : ℝ) : Measurable (cell P) := by unfold cell; fun_prop

theorem cell_map {P : ℝ} (hP : 0 < P) : (volume : Measure (ℝ × ℝ)).map (cell P) =
    (ENNReal.ofReal P⁻¹ * ENNReal.ofReal P⁻¹) • Measure.count := by
  refine Measure.ext_of_singleton fun z => ?_
  have h1 : ∀ n : ℤ, volume ((fun x : ℝ => ⌊P * x⌋) ⁻¹' {n}) = ENNReal.ofReal P⁻¹ := by
    intro n
    have e : (fun x : ℝ => ⌊P * x⌋) ⁻¹' {n} = Ico ((n : ℝ) / P) (((n : ℝ) + 1) / P) := by
      ext t
      simp only [mem_preimage, mem_singleton_iff, mem_Ico, Int.floor_eq_iff, div_le_iff₀ hP,
        lt_div_iff₀ hP, mul_comm P]
    rw [e, Real.volume_Ico]; congr 1; field_simp; ring
  have e : cell P ⁻¹' {z} = ((fun x : ℝ => ⌊P * x⌋) ⁻¹' {z.1}) ×ˢ ((fun x : ℝ => ⌊P * x⌋) ⁻¹' {z.2}) := by
    ext u; simp [cell, Prod.ext_iff]
  rw [Measure.map_apply (cell_measurable P) (measurableSet_singleton z), e, Measure.volume_eq_prod,
    Measure.prod_prod, h1, h1, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem cell_lintegral {P : ℝ} (hP : 0 < P) (H : ℤ × ℤ → ℝ≥0∞) :
    ∫⁻ u, H (cell P u) = ENNReal.ofReal P⁻¹ * ENNReal.ofReal P⁻¹ * ∑' z, H z := by
  rw [← lintegral_map (μ := volume) (measurable_of_countable H) (cell_measurable P), cell_map hP,
    lintegral_smul_measure, lintegral_count, smul_eq_mul]

theorem cell_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (u : ℝ × ℝ) :
    Tendsto (fun j => S12.scaledEndpoint (P j) (cell (P j) u)) atTop (𝓝 u) := by
  have h1 := P1429.floor_scaled u.1 hP
  have h2 := P1429.floor_scaled u.2 hP
  simp only [mul_comm u.1, mul_comm u.2] at h1 h2
  exact h1.prodMk_nhds h2

theorem cell_near {P : ℝ} (hP : 1 ≤ P) (u : ℝ × ℝ) : ‖u‖ ≤ ‖S12.scaledEndpoint P (cell P u)‖ + 1 := by
  have hP0 : 0 < P := by linarith
  have h : ∀ x : ℝ, |x| ≤ |(⌊P * x⌋ : ℝ) / P| + 1 := by
    intro x
    have h1 := Int.floor_le (P * x)
    have h2 := Int.lt_floor_add_one (P * x)
    have h3 : (⌊P * x⌋ : ℝ) / P ≤ x := by rw [div_le_iff₀ hP0]; linarith
    have h4 : x - 1 ≤ (⌊P * x⌋ : ℝ) / P := by rw [le_div_iff₀ hP0]; nlinarith
    have h5 : |x - (⌊P * x⌋ : ℝ) / P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h6 := abs_sub_abs_le_abs_sub x ((⌊P * x⌋ : ℝ) / P)
    linarith
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le ((h u.1).trans (by gcongr; exact le_max_left _ _))
    ((h u.2).trans (by gcongr; exact le_max_right _ _))

end CriticalFK.P1757
