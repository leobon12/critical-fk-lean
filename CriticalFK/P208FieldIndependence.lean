import InteractingSLE.GFF.LocalSets.IndepCharFun
import CriticalFK.P202SideLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P208

/-- Finite test coordinates, allowing the two fields to have different domains. -/
def fieldProjection {U : Window} (I : Finset (Test U)) (T : Fld U) : I → ℝ :=
  fun i => T i

theorem measurable_fieldProjection {U : Window} (I : Finset (Test U)) :
    Measurable (fieldProjection I) :=
  measurable_pi_iff.mpr fun i => measurable_distOn_apply (i : Test U)

theorem dual_fieldProjection {U : Window} (I : Finset (Test U))
    (L : StrongDual ℝ (I → ℝ)) (T : Fld U) :
    L (fieldProjection I T) =
      T (∑ i : I, L (fun j => if i = j then 1 else 0) • (i : Test U)) := by
  have h := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (fieldProjection I T)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

theorem fieldProjection_product {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Window}
    {X : Ω → Fld U} {Y : Ω → Fld V} (hX : Measurable X) (hY : Measurable Y)
    (hid : ∀ (φ : Test U) (ψ : Test V),
      (∫ ω, cis (X ω φ + Y ω ψ) ∂P) =
        (∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (Y ω ψ) ∂P)
    (I : Finset (Test U)) (J : Finset (Test V)) :
    P.map (fun ω => (fieldProjection I (X ω), fieldProjection J (Y ω))) =
      (P.map fun ω => fieldProjection I (X ω)).prod
        (P.map fun ω => fieldProjection J (Y ω)) := by
  have hξ : Measurable fun ω => fieldProjection I (X ω) :=
    (measurable_fieldProjection I).comp hX
  have hζ : Measurable fun ω => fieldProjection J (Y ω) :=
    (measurable_fieldProjection J).comp hY
  refine charFunDual_eq_prod_iff.1 fun L => ?_
  rw [charFunDual_apply, charFunDual_apply, charFunDual_apply,
    integral_map (hξ.prodMk hζ).aemeasurable (by fun_prop),
    integral_map hξ.aemeasurable (by fun_prop), integral_map hζ.aemeasurable (by fun_prop)]
  let φ := ∑ i : I, (L.comp (.inl ℝ (I → ℝ) (J → ℝ)))
    (fun j => if i = j then 1 else 0) • (i : Test U)
  let ψ := ∑ j : J, (L.comp (.inr ℝ (I → ℝ) (J → ℝ)))
    (fun k => if j = k then 1 else 0) • (j : Test V)
  have hL : ∀ ω, L (fieldProjection I (X ω), fieldProjection J (Y ω)) =
      X ω φ + Y ω ψ := by
    intro ω
    rw [← L.comp_inl_add_comp_inr, dual_fieldProjection, dual_fieldProjection]
  have h1 : ∀ ω, (L.comp (.inl ℝ (I → ℝ) (J → ℝ))) (fieldProjection I (X ω)) =
      X ω φ := fun ω => dual_fieldProjection I _ _
  have h2 : ∀ ω, (L.comp (.inr ℝ (I → ℝ) (J → ℝ))) (fieldProjection J (Y ω)) =
      Y ω ψ := fun ω => dual_fieldProjection J _ _
  simp_rw [hL, h1, h2, ← Lib.N26_1Fin.cis_eq_exp]
  exact hid φ ψ

/-- Factorization of all test characters gives independence of the full
distribution-valued variables, including all their measurable observations. -/
theorem fields_independent_of_char {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Window}
    {X : Ω → Fld U} {Y : Ω → Fld V} (hX : Measurable X) (hY : Measurable Y)
    (hid : ∀ (φ : Test U) (ψ : Test V),
      (∫ ω, cis (X ω φ + Y ω ψ) ∂P) =
        (∫ ω, cis (X ω φ) ∂P) * ∫ ω, cis (Y ω ψ) ∂P) : IndepFun X Y P := by
  let evX : Ω → Test U → ℝ := fun ω φ => X ω φ
  let evY : Ω → Test V → ℝ := fun ω φ => Y ω φ
  let C (W : Window) := measurableCylinders fun _ : Test W => ℝ
  let p₁ : Set (Set Ω) := {s | ∃ t ∈ C U, evX ⁻¹' t = s}
  let p₂ : Set (Set Ω) := {s | ∃ t ∈ C V, evY ⁻¹' t = s}
  have hcomap : ∀ (W : Window) (Z : Ω → Fld W),
      MeasurableSpace.comap Z inferInstance =
        MeasurableSpace.generateFrom {s | ∃ t ∈ C W,
          (fun ω φ => Z ω φ) ⁻¹' t = s} := by
    intro W Z
    change MeasurableSpace.comap Z (MeasurableSpace.comap
      (fun (T : Fld W) (φ : Test W) => T φ) MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
    rfl
  apply IndepSets.indep (p1 := p₁) (p2 := p₂) hX.comap_le hY.comap_le
    (isPiSystem_measurableCylinders.comap evX) (isPiSystem_measurableCylinders.comap evY)
    (hcomap U X) (hcomap V Y)
  rw [IndepSets_iff]
  rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t₁).1 ht₁
  obtain ⟨J, T, hT, rfl⟩ := (mem_measurableCylinders t₂).1 ht₂
  have hξ : Measurable fun ω => fieldProjection I (X ω) :=
    (measurable_fieldProjection I).comp hX
  have hζ : Measurable fun ω => fieldProjection J (Y ω) :=
    (measurable_fieldProjection J).comp hY
  have e₁ : evX ⁻¹' cylinder I S = (fun ω => fieldProjection I (X ω)) ⁻¹' S := rfl
  have e₂ : evY ⁻¹' cylinder J T = (fun ω => fieldProjection J (Y ω)) ⁻¹' T := rfl
  rw [e₁, e₂]
  have key := fieldProjection_product hX hY hid I J
  have hh := congrArg (fun μ : Measure ((I → ℝ) × (J → ℝ)) => μ (S ×ˢ T)) key
  rw [Measure.map_apply (hξ.prodMk hζ) (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hξ hS, Measure.map_apply hζ hT] at hh
  exact hh

end CriticalFK.P208
