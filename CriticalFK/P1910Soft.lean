import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! P1910: independence passes to almost sure limits, on an event which is read from the number itself. Let `s j` have the law κ given `w j` on the event `E j`
and be 0 outside of it. Then the limit `s`, where it is not 0, has the law κ given the limit `w`. The events need not converge: weigh with `min |s| 1`. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1910

/-- The weight. -/
def tau (s : ℝ) : ℝ≥0 := min ‖s‖₊ 1

theorem tau_continuous : Continuous tau := by unfold tau; fun_prop
theorem tau_le (s : ℝ) : tau s ≤ 1 := min_le_right _ _
theorem tau_zero : tau 0 = 0 := by simp [tau]
theorem tau_ne {s : ℝ} (h : s ≠ 0) : tau s ≠ 0 := by
  unfold tau
  exact (lt_min (by simpa using h) one_pos).ne'

theorem bcf_le {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) (x : X) : (f x : ℝ≥0∞) ≤ (nndist f 0 : ℝ≥0) :=
  ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f x)

/-- A finite measure on a product is known from the integrals of products. -/
theorem ext_pair {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] {μ ν : Measure (X × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ (f : X →ᵇ ℝ≥0) (g : ℝ →ᵇ ℝ≥0), ∫⁻ p, (f p.1 : ℝ≥0∞) * g p.2 ∂μ = ∫⁻ p, (f p.1 : ℝ≥0∞) * g p.2 ∂ν) : μ = ν := by
  let e : (X × ℝ) ≃ᵐ ((Unit → X) × (Unit → ℝ)) := .symm <| .prodCongr (.funUnique ..) (.funUnique ..)
  rw [← e.map_measurableEquiv_injective.eq_iff]
  have : IsFiniteMeasure (μ.map e) := inferInstance
  refine _root_.Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction fun f g ↦ ?_
  rw [lintegral_map_equiv, lintegral_map_equiv]
  simpa [e] using! h (f ()) (g ())

section
variable {Ω X : Type} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Measure ℝ} [IsProbabilityMeasure κ]

/-- One stage: the integral of a product. -/
theorem stage {E : Set Ω} {w : Ω → X} {s : Ω → ℝ} (hw : Measurable w) (hs : Measurable s) (hE : MeasurableSet E) (h0 : ∀ ω ∉ E, s ω = 0)
    (h : ∀ C V, MeasurableSet C → MeasurableSet V → μ (E ∩ w ⁻¹' C ∩ s ⁻¹' V) = μ (E ∩ w ⁻¹' C) * κ V) (f : X →ᵇ ℝ≥0) (g : ℝ →ᵇ ℝ≥0) :
    ∫⁻ ω, (f (w ω) : ℝ≥0∞) * ((tau (s ω) * g (s ω) : ℝ≥0) : ℝ≥0∞) ∂μ = (∫⁻ ω in E, f (w ω) ∂μ) * ∫⁻ r, ((tau r * g r : ℝ≥0) : ℝ≥0∞) ∂κ := by
  have e : (μ.restrict E).map (fun ω => (w ω, s ω)) = ((μ.restrict E).map w).prod κ := by
    refine (Measure.prod_eq fun C V hC hV => ?_).symm
    rw [Measure.map_apply (hw.prodMk hs) (hC.prod hV), Measure.map_apply hw hC, Measure.restrict_apply ((hw.prodMk hs) (hC.prod hV)),
      Measure.restrict_apply (hw hC), inter_comm (w ⁻¹' C) E, ← h C V hC hV]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
  have mf : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have mg : Measurable fun r => ((tau r * g r : ℝ≥0) : ℝ≥0∞) := (tau_continuous.mul g.continuous).measurable.coe_nnreal_ennreal
  have e1 : ∫⁻ ω, (f (w ω) : ℝ≥0∞) * ((tau (s ω) * g (s ω) : ℝ≥0) : ℝ≥0∞) ∂μ =
      ∫⁻ ω in E, (f (w ω) : ℝ≥0∞) * ((tau (s ω) * g (s ω) : ℝ≥0) : ℝ≥0∞) ∂μ := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, h0 ω hω, tau_zero, zero_mul, ENNReal.coe_zero, mul_zero]
  have m : Measurable fun p : X × ℝ => (f p.1 : ℝ≥0∞) * ((tau p.2 * g p.2 : ℝ≥0) : ℝ≥0∞) := (mf.comp measurable_fst).mul (mg.comp measurable_snd)
  rw [e1]
  have e2 := lintegral_map (μ := μ.restrict E) m (hw.prodMk hs)
  refine e2.symm.trans ?_
  rw [e, lintegral_prod_mul mf.aemeasurable mg.aemeasurable, lintegral_map mf hw]

theorem soft [HasOuterApproxClosed X] (hκ : κ {0} = 0) {E : ℕ → Set Ω} {w : ℕ → Ω → X} {s : ℕ → Ω → ℝ} (hw : ∀ j, Measurable (w j))
    (hs : ∀ j, Measurable (s j)) (hE : ∀ j, MeasurableSet (E j)) (h0 : ∀ j, ∀ ω ∉ E j, s j ω = 0)
    (h : ∀ j C V, MeasurableSet C → MeasurableSet V → μ (E j ∩ w j ⁻¹' C ∩ s j ⁻¹' V) = μ (E j ∩ w j ⁻¹' C) * κ V)
    {w' : Ω → X} {s' : Ω → ℝ} (hw' : Measurable w') (hs' : Measurable s')
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun j => w j ω) atTop (𝓝 (w' ω)) ∧ Tendsto (fun j => s j ω) atTop (𝓝 (s' ω)))
    {C : Set X} {V : Set ℝ} (hC : MeasurableSet C) (hV : MeasurableSet V) :
    μ (w' ⁻¹' C ∩ {ω | s' ω ≠ 0} ∩ s' ⁻¹' V) = μ (w' ⁻¹' C ∩ {ω | s' ω ≠ 0}) * κ V := by
  have mt : Measurable fun r => (tau r : ℝ≥0∞) := tau_continuous.measurable.coe_nnreal_ennreal
  set c : ℝ≥0∞ := ∫⁻ r, tau r ∂κ with hc
  have c1 : c ≤ 1 := (lintegral_mono fun r => (ENNReal.coe_le_coe.2 (tau_le r))).trans (by simp)
  have ct : c ≠ ⊤ := (c1.trans_lt ENNReal.one_lt_top).ne
  have c0 : c ≠ 0 := by
    intro hz
    have h1 := (lintegral_eq_zero_iff mt).1 hz
    have h2 : ∀ᵐ r ∂κ, r ∉ ({0} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 hκ
    obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
    exact tau_ne h4 (by simpa using h3)
  -- the limit of the integrals
  let I : (X →ᵇ ℝ≥0) → (ℝ →ᵇ ℝ≥0) → ℝ≥0∞ := fun f g => ∫⁻ ω, (f (w' ω) : ℝ≥0∞) * ((tau (s' ω) * g (s' ω) : ℝ≥0) : ℝ≥0∞) ∂μ
  have lim : ∀ f g, Tendsto (fun j => ∫⁻ ω, (f (w j ω) : ℝ≥0∞) * ((tau (s j ω) * g (s j ω) : ℝ≥0) : ℝ≥0∞) ∂μ) atTop (𝓝 (I f g)) := by
    intro f g
    have cg : Continuous fun r => tau r * g r := tau_continuous.mul g.continuous
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ((nndist f 0 : ℝ≥0) : ℝ≥0∞) * (nndist g 0 : ℝ≥0)) (fun j => ?_) (fun j => ?_) ?_ ?_
    · exact (f.continuous.measurable.comp (hw j)).coe_nnreal_ennreal.mul (cg.measurable.comp (hs j)).coe_nnreal_ennreal
    · refine ae_of_all _ fun ω => mul_le_mul' (bcf_le f _) ?_
      refine le_trans (ENNReal.coe_le_coe.2 ?_) (bcf_le g (s j ω))
      exact mul_le_of_le_one_left' (tau_le _)
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    · filter_upwards [hl] with ω hω
      simp only [← ENNReal.coe_mul]
      exact ENNReal.tendsto_coe.2 (((f.continuous.tendsto _).comp hω.1).mul ((cg.tendsto _).comp hω.2))
  have key : ∀ f g, I f g * c = I f 1 * ∫⁻ r, ((tau r * g r : ℝ≥0) : ℝ≥0∞) ∂κ := by
    intro f g
    have gt : ∫⁻ r, ((tau r * g r : ℝ≥0) : ℝ≥0∞) ∂κ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ((nndist g 0 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top ?_
      refine (lintegral_mono fun r => (ENNReal.coe_le_coe.2 (mul_le_of_le_one_left' (tau_le r))).trans (bcf_le g r)).trans (by simp)
    refine tendsto_nhds_unique (ENNReal.Tendsto.mul_const (lim f g) (.inr ct)) ?_
    refine (ENNReal.Tendsto.mul_const (lim f 1) (.inr gt)).congr fun j => ?_
    rw [stage (hw j) (hs j) (hE j) (h0 j) (h j) f g, stage (hw j) (hs j) (hE j) (h0 j) (h j) f 1]
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, ← hc]
    ring
  -- two measures
  have ms : Measurable fun ω => (tau (s' ω) : ℝ≥0∞) := mt.comp hs'
  let A : Measure (X × ℝ) := (μ.withDensity fun ω => tau (s' ω)).map fun ω => (w' ω, s' ω)
  let A1 : Measure X := (μ.withDensity fun ω => tau (s' ω)).map w'
  have calcA : ∀ F : X × ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F p ∂A = ∫⁻ ω, tau (s' ω) * F (w' ω, s' ω) ∂μ := fun F hF => by
    rw [lintegral_map hF (hw'.prodMk hs')]
    exact lintegral_withDensity_eq_lintegral_mul _ ms (hF.comp (hw'.prodMk hs'))
  have calcA1 : ∀ F : X → ℝ≥0∞, Measurable F → ∫⁻ p, F p ∂A1 = ∫⁻ ω, tau (s' ω) * F (w' ω) ∂μ := fun F hF => by
    rw [lintegral_map hF hw']
    exact lintegral_withDensity_eq_lintegral_mul _ ms (hF.comp hw')
  have fin : IsFiniteMeasure (μ.withDensity fun ω => (tau (s' ω) : ℝ≥0∞)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    exact (lintegral_mono fun ω => (ENNReal.coe_le_coe.2 (tau_le (s' ω)))).trans (by simp)
  have finA : IsFiniteMeasure A := by unfold A; infer_instance
  have finA1 : IsFiniteMeasure A1 := by unfold A1; infer_instance
  have finc : IsFiniteMeasure (c • A) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ct.lt_top (measure_lt_top _ _)⟩
  have eA : c • A = A1.prod (κ.withDensity fun r => tau r) := by
    refine ext_pair fun f g => ?_
    have mf : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    have mg : Measurable fun x => (g x : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_smul_measure, calcA (fun p => (f p.1 : ℝ≥0∞) * g p.2) ((mf.comp measurable_fst).mul (mg.comp measurable_snd)),
      lintegral_prod_mul mf.aemeasurable mg.aemeasurable, calcA1 _ mf, lintegral_withDensity_eq_lintegral_mul _ mt mg]
    have e1 : ∫⁻ ω, (tau (s' ω) : ℝ≥0∞) * ((f (w' ω) : ℝ≥0∞) * g (s' ω)) ∂μ = I f g :=
      lintegral_congr fun ω => by rw [ENNReal.coe_mul]; ring
    have e2 : ∫⁻ ω, (tau (s' ω) : ℝ≥0∞) * (f (w' ω) : ℝ≥0∞) ∂μ = I f 1 :=
      lintegral_congr fun ω => by simp [mul_comm]
    have e3 : ∫⁻ r, ((fun r => (tau r : ℝ≥0∞)) * fun r => (g r : ℝ≥0∞)) r ∂κ = ∫⁻ r, ((tau r * g r : ℝ≥0) : ℝ≥0∞) ∂κ :=
      lintegral_congr fun r => by simp
    rw [e1, e2, e3, smul_eq_mul, mul_comm, key]
  -- take the weight away
  have out : ∀ V : Set ℝ, MeasurableSet V → c * μ (w' ⁻¹' C ∩ {ω | s' ω ≠ 0} ∩ s' ⁻¹' V) = A1 C * κ V := by
    intro V hV
    have m1 : Measurable (C.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hC
    have m2 : Measurable (V.indicator fun r => (tau r : ℝ≥0∞)⁻¹) := mt.inv.indicator hV
    have h1 := congrArg (fun m : Measure (X × ℝ) => ∫⁻ p, C.indicator 1 p.1 * V.indicator (fun r => (tau r : ℝ≥0∞)⁻¹) p.2 ∂m) eA
    rw [lintegral_smul_measure, calcA (fun p => C.indicator 1 p.1 * V.indicator (fun r => (tau r : ℝ≥0∞)⁻¹) p.2) ((m1.comp measurable_fst).mul (m2.comp measurable_snd)),
      lintegral_prod_mul m1.aemeasurable m2.aemeasurable, lintegral_indicator_one hC, lintegral_withDensity_eq_lintegral_mul _ mt m2, smul_eq_mul] at h1
    have mS : MeasurableSet (w' ⁻¹' C ∩ {ω | s' ω ≠ 0} ∩ s' ⁻¹' V) :=
      ((hw' hC).inter (hs' (measurableSet_singleton (0:ℝ)).compl)).inter (hs' hV)
    have e1 : ∫⁻ ω, (tau (s' ω) : ℝ≥0∞) * (C.indicator 1 (w' ω) * V.indicator (fun r => (tau r : ℝ≥0∞)⁻¹) (s' ω)) ∂μ =
        μ (w' ⁻¹' C ∩ {ω | s' ω ≠ 0} ∩ s' ⁻¹' V) := by
      rw [← lintegral_indicator_one mS]
      refine lintegral_congr fun ω => ?_
      by_cases h2 : w' ω ∈ C <;> by_cases h3 : s' ω ∈ V <;> by_cases h4 : s' ω = 0 <;>
        simp [indicator, h2, h3, h4, tau_zero]
      · exact ENNReal.mul_inv_cancel (by simpa using tau_ne h4) ENNReal.coe_ne_top
    have e2 : ∫⁻ r, ((fun r => (tau r : ℝ≥0∞)) * V.indicator fun r => (tau r : ℝ≥0∞)⁻¹) r ∂κ = κ V := by
      rw [← lintegral_indicator_one hV]
      refine lintegral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hκ] with r hr
      by_cases h3 : r ∈ V
      · simp only [Pi.mul_apply, indicator_of_mem h3, Pi.one_apply]
        exact ENNReal.mul_inv_cancel (by simpa using tau_ne hr) ENNReal.coe_ne_top
      · simp [h3]
    rw [e1, e2] at h1
    exact h1
  have h1 := out V hV
  have h2 := out univ .univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at h2
  rw [← h2, mul_assoc] at h1
  exact (ENNReal.mul_right_inj c0 ct).1 h1

end
end CriticalFK.P1910
#print axioms CriticalFK.P1910.soft
