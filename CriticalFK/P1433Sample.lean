import CriticalFK.P1433Mul
import CriticalFK.P1433Upgrade
import CriticalFK.P266Remark

/-! P1433: the field with its third mark at 1, at a random place of the cylinder: `Keeps` for almost every rescaling. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 MoT.S03S2 P54

/-- The field off 0 with marks 0, 1, ∞ and a height, before the charge at 0. -/
def markedLaw : Measure CylinderField :=
  (planeSampleLaw.prod (gaussianReal 0 1)).map fun p => shift (normalizedSampleField p.1) p.2

theorem l22 : S01.L2_2 := P46.compact_chart_local_limits
theorem derivative : S01.U2_5_DerivativeCylinder := P52.U2_5_DerivativeCylinder_of l22 P05.U2_1_Ceiling_proved

instance : IsProbabilityMeasure planeSampleLaw :=
  (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).1 (by
    rw [planeSampleLaw_fst P266.limit_law.1]; infer_instance)

theorem measurable_marked : Measurable fun p : (ShapeSample × ℂ) × ℝ => shift (normalizedSampleField p.1) p.2 :=
  measurable_shift2 (measurable_normalizedSampleField.comp measurable_fst) measurable_snd

instance : IsProbabilityMeasure markedLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_marked.aemeasurable).2 inferInstance

/-- Null sets of the sample: first shape and height, then the point. -/
theorem sample_iff {C : Set ((ShapeSample × ℂ) × ℝ)} (hC : MeasurableSet C) :
    (∀ᵐ r ∂planeSampleLaw.prod (gaussianReal 0 1), r ∈ C) ↔
      ∀ᵐ x ∂base, ∀ᵐ z ∂normalizedCylinderArea x.1, ((x.1, z), x.2) ∈ C := by
  let κ : Kernel ShapeSample ℂ := ⟨normalizedCylinderArea, P51.measurable_normalizedCylinderArea⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, P51.normalizedCylinderArea_le_one⟩
  have one : ∀ c : ℝ, (∀ᵐ p ∂planeSampleLaw, (p, c) ∈ C) ↔
      ∀ᵐ ω ∂shapeLaw, ∀ᵐ z ∂normalizedCylinderArea ω, ((ω, z), c) ∈ C := by
    intro c
    have hc : MeasurableSet {p : ShapeSample × ℂ | (p, c) ∈ C} := measurable_prodMk_right hC
    have e : planeSampleLaw {p | (p, c) ∈ C}ᶜ =
        ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' {p | (p, c) ∈ C}ᶜ) ∂shapeLaw := by
      rw [planeSampleLaw, Measure.bind_apply hc.compl measurable_planeSampleKernel.aemeasurable]
      refine lintegral_congr fun ω => ?_
      rw [oneKernel, Measure.map_apply measurable_prodMk_left hc.compl]
      rfl
    change planeSampleLaw {p | (p, c) ∈ C}ᶜ = 0 ↔ _
    rw [e, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hc.compl)]
    rfl
  have mk : MeasurableSet {x : ShapeSample × ℝ | ∀ᵐ z ∂normalizedCylinderArea x.1, ((x.1, z), x.2) ∈ C} := by
    let κ2 : Kernel (ShapeSample × ℝ) ℂ := κ.comap Prod.fst measurable_fst
    have : IsFiniteKernel κ2 := inferInstance
    have hC2 : MeasurableSet {q : (ShapeSample × ℝ) × ℂ | ((q.1.1, q.2), q.1.2) ∈ C}ᶜ :=
      (((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd) hC).compl
    exact Kernel.measurable_kernel_prodMk_left (κ := κ2) hC2 (measurableSet_singleton 0)
  have s1 : (∀ᵐ r ∂planeSampleLaw.prod (gaussianReal 0 1), r ∈ C) ↔
      ∀ᵐ c ∂gaussianReal 0 1, ∀ᵐ p ∂planeSampleLaw, (p, c) ∈ C :=
    (Measure.ae_prod_iff_ae_ae hC).trans (Measure.ae_ae_comm hC)
  have s2 : (∀ᵐ x ∂base, ∀ᵐ z ∂normalizedCylinderArea x.1, ((x.1, z), x.2) ∈ C) ↔
      ∀ᵐ c ∂gaussianReal 0 1, ∀ᵐ ω ∂shapeLaw, ∀ᵐ z ∂normalizedCylinderArea ω, ((ω, z), c) ∈ C :=
    (Measure.ae_prod_iff_ae_ae mk).trans (Measure.ae_ae_comm mk)
  rw [s1, s2]
  exact eventually_congr (ae_of_all _ one)

/-- The area of a cylinder field, as a finite measure. -/
def chaosOf (k : CylinderField) : Measure ℂ := criticalChaos (chargedCylinder 2 k)
def unitChaos (k : CylinderField) : Measure ℂ := (chaosOf k univ)⁻¹ • chaosOf k

theorem measurable_chaosOf : Measurable chaosOf := by
  have h : Measurable fun k : CylinderField => chargedCylinder 2 k := by
    have e : (fun k : CylinderField => chargedCylinder 2 k) =
        fun k => k + -regular deletedPlane fun z => 2 * Real.log ‖z‖ := by
      funext k; rw [chargedCylinder, sub_eq_add_neg]
    rw [e]; exact Lib.N25_2.measurable_add_fld _
  exact (P53.measurable_criticalChaos deletedPlane).comp h

def unitKernel : Kernel CylinderField ℂ := ⟨unitChaos, by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact (((Measure.measurable_coe MeasurableSet.univ).comp measurable_chaosOf).inv).mul
    ((Measure.measurable_coe hs).comp measurable_chaosOf)⟩

instance : IsFiniteKernel unitKernel := ⟨1, ENNReal.one_lt_top, fun _ => ENNReal.inv_mul_le_one _⟩

theorem unit_ae {k : CylinderField} (h1 : chaosOf k univ ≠ ⊤) {p : ℂ → Prop} :
    (∀ᵐ u ∂unitChaos k, p u) ↔ ∀ᵐ u ∂chaosOf k, p u := by
  unfold unitChaos
  rw [Measure.ae_ennreal_smul_measure_iff]
  exact ENNReal.inv_ne_zero.2 h1

/-- What the change of the area by a continuous function needs. -/
def Chaotic (h : CylinderField) : Prop := ChaosSequenceLimit chaosSubsequence h (criticalChaos h) ∧
  ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h

theorem charged_add (k : CylinderField) (r : CylinderField) : chargedCylinder 2 (k + r) = chargedCylinder 2 k + r := by
  unfold chargedCylinder; abel

/-- A bounded continuous change keeps the null sets of the area. -/
theorem chaos_add {k : CylinderField} (H : Chaotic (chargedCylinder 2 k)) {g : ℂ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) (h1 : chaosOf k univ ≠ ⊤) (h0 : chaosOf k ≠ 0) :
    chaosOf (k + regular deletedPlane g) univ ≠ ⊤ ∧ chaosOf (k + regular deletedPlane g) ≠ 0 ∧
      ∀ p : ℂ → Prop, (∀ᵐ u ∂chaosOf (k + regular deletedPlane g), p u) ↔ ∀ᵐ u ∂chaosOf k, p u := by
  have e : chaosOf (k + regular deletedPlane g) =
      (chaosOf k).withDensity fun z => ENNReal.ofReal (Real.exp (2 * g z)) := by
    unfold chaosOf
    rw [charged_add]
    exact P53.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2 hg.continuousOn)
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (2 * g z)) := by have := hg.measurable; fun_prop
  have a1 : (chaosOf k).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * g z))) ≪ chaosOf k :=
    withDensity_absolutelyContinuous _ _
  have a2 : chaosOf k ≪ (chaosOf k).withDensity fun z => ENNReal.ofReal (Real.exp (2 * g z)) :=
    withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun z => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  rw [e]
  refine ⟨?_, fun h => h0 ?_, fun p => ⟨fun h => a2.ae_le h, fun h => a1.ae_le h⟩⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine ((lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (2 * C))) fun z => ?_).trans_lt ?_).ne
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [le_abs_self (g z), hC z]))
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.lt_top
  · rw [h] at a2; exact Measure.absolutelyContinuous_zero_iff.1 a2

/-- What is used of a shape sample. -/
def GoodShape (ω : ShapeSample) : Prop := P47.CriticalGood (chargedCylinder 2 (criticalCylinderField ω)) ∧
  chaosOf (criticalCylinderField ω) = normalizedCylinderArea ω ∧ IsProbabilityMeasure (normalizedCylinderArea ω)

theorem good_shape : ∀ᵐ ω ∂shapeLaw, GoodShape ω := by
  filter_upwards [criticalCylinder_criticalGood l22, derivative.1, normalizedCylinderArea_probability_of P266.limit_law.1]
    with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem charged_rescaled {ω : ShapeSample} {v : ℂ} (hv : v ≠ 0) (c : ℝ) : chargedCylinder 2 (rescaled v (ω, c)) =
    shift (MoT.chg 2 deletedPlane (fun z => v * z) (chargedCylinder 2 (criticalCylinderField ω))) c := by
  rw [charged_mul hv, ← mulField_eq _ hv]
  exact charged_add _ _

theorem chaos_rescaled {ω : ShapeSample} (h : GoodShape ω) {v : ℂ} (hv : v ≠ 0) (c : ℝ) :
    chaosOf (rescaled v (ω, c)) =
      ENNReal.ofReal (Real.exp (2 * c)) • (normalizedCylinderArea ω).map fun z => v⁻¹ * z := by
  rw [chaosOf, charged_rescaled hv, P53.criticalChaos_shift, criticalChaos_mul hv h.1]
  congr 2
  exact h.2.1

theorem good_rescaled {ω : ShapeSample} (h : GoodShape ω) {v : ℂ} (hv : v ≠ 0) (c : ℝ) :
    Chaotic (chargedCylinder 2 (rescaled v (ω, c))) ∧ chaosOf (rescaled v (ω, c)) univ ≠ ⊤ ∧
      chaosOf (rescaled v (ω, c)) ≠ 0 ∧
      ∀ p : ℂ → Prop, MeasurableSet {u | p u} → ((∀ᵐ u ∂chaosOf (rescaled v (ω, c)), p u) ↔
        ∀ᵐ z ∂normalizedCylinderArea ω, p (v⁻¹ * z)) := by
  have hp := h.2.2
  have hm : Measurable fun z : ℂ => v⁻¹ * z := by fun_prop
  have hpm : IsProbabilityMeasure ((normalizedCylinderArea ω).map fun z => v⁻¹ * z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  have hpos : ENNReal.ofReal (Real.exp (2 * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have e := chaos_rescaled h hv c
  have h1 : chaosOf (rescaled v (ω, c)) univ = ENNReal.ofReal (Real.exp (2 * c)) := by
    rw [e, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h0 : chaosOf (rescaled v (ω, c)) ≠ 0 := fun h' => hpos (by rw [← h1, h']; rfl)
  refine ⟨?_, by rw [h1]; exact ENNReal.ofReal_ne_top, h0, fun p hp => ?_⟩
  · refine ⟨P53.criticalChaos_limit_of_ne_zero h0, fun n => ?_⟩
    rw [charged_rescaled hv]
    exact (MoT.S03A2M.area_add (P53.nearParameter_mem _) (areaGood_charge_two (conf_mul_deleted hv) (P53.nearParameter_mem _)
      (h.1.2.2 n)) continuousOn_const).1
  · rw [e, Measure.ae_ennreal_smul_measure_iff hpos, ae_map_iff hm.aemeasurable hp]

end CriticalFK.P1433
