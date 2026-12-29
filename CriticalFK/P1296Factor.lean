import CriticalFK.P559Plan
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! A measurable factor from self-joinings. The two copies are drawn
independently from the conditional law given the observation; if the output
agrees on them, its conditional law is a point mass, whose atom is read by an
integral after a Borel embedding in the real line. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace CriticalFK.P1296

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Observation together with two conditionally independent copies. -/
def paired [StandardBorelSpace X] [Nonempty X] (ν : Measure X) [IsFiniteMeasure ν]
    (obs : X → Y) : Measure (Y × (X × X)) :=
  (ν.map obs) ⊗ₘ ((condDistrib id obs ν) ×ₖ (condDistrib id obs ν))

section
variable [StandardBorelSpace X] [Nonempty X] {ν : Measure X} [IsProbabilityMeasure ν]
  {obs : X → Y}

instance paired_finite : IsFiniteMeasure (paired ν obs) := by unfold paired; infer_instance

theorem paired_fst (h : Measurable obs) :
    (paired ν obs).map (fun p => (p.1, p.2.1)) = ν.map (fun x => (obs x, x)) := by
  have hc := compProd_map_condDistrib (μ := ν) h.aemeasurable (aemeasurable_id (μ := ν))
  simp only [id] at hc
  rw [← hc]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hm : Measurable (fun p : Y × (X × X) => (p.1, p.2.1)) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht)]
  have he : (fun p : Y × (X × X) => (p.1, p.2.1)) ⁻¹' (s ×ˢ t) = s ×ˢ (t ×ˢ univ) := by
    ext p; simp
  rw [he, paired, Measure.compProd_apply_prod hs (ht.prod MeasurableSet.univ),
    Measure.compProd_apply_prod hs ht]
  simp only [Kernel.prod_apply_prod, measure_univ, mul_one]

theorem paired_snd (h : Measurable obs) :
    (paired ν obs).map (fun p => (p.1, p.2.2)) = ν.map (fun x => (obs x, x)) := by
  have hc := compProd_map_condDistrib (μ := ν) h.aemeasurable (aemeasurable_id (μ := ν))
  simp only [id] at hc
  rw [← hc]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hm : Measurable (fun p : Y × (X × X) => (p.1, p.2.2)) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht)]
  have he : (fun p : Y × (X × X) => (p.1, p.2.2)) ⁻¹' (s ×ˢ t) = s ×ˢ (univ ×ˢ t) := by
    ext p; simp
  rw [he, paired, Measure.compProd_apply_prod hs (MeasurableSet.univ.prod ht),
    Measure.compProd_apply_prod hs ht]
  simp only [Kernel.prod_apply_prod, measure_univ, one_mul]

/-- The pair of copies is a local self-joining. -/
theorem paired_joining [StandardBorelSpace Y] (h : Measurable obs) :
    P559.LocalJoining ν obs ((paired ν obs).map Prod.snd) := by
  have : IsProbabilityMeasure (ν.map obs) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (paired ν obs) := by unfold paired; infer_instance
  have hg : Measurable (fun x => (obs x, x)) := h.prodMk measurable_id
  have h1 : Measurable (fun p : Y × (X × X) => (p.1, p.2.1)) := by fun_prop
  have h2 : Measurable (fun p : Y × (X × X) => (p.1, p.2.2)) := by fun_prop
  have hS : MeasurableSet {q : Y × X | obs q.2 = q.1} :=
    measurableSet_eq_fun (h.comp measurable_snd) measurable_fst
  have hd : ∀ᵐ q ∂ν.map (fun x => (obs x, x)), obs q.2 = q.1 :=
    (ae_map_iff hg.aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · have := congrArg (Measure.map Prod.snd) (paired_fst (ν := ν) h)
    rw [Measure.map_map measurable_snd h1, Measure.map_map measurable_snd hg] at this
    rw [Measure.fst, Measure.map_map measurable_fst measurable_snd]
    exact this.trans Measure.map_id
  · have := congrArg (Measure.map Prod.snd) (paired_snd (ν := ν) h)
    rw [Measure.map_map measurable_snd h2, Measure.map_map measurable_snd hg] at this
    rw [Measure.snd, Measure.map_map measurable_snd measurable_snd]
    exact this.trans Measure.map_id
  · have hE : MeasurableSet {v : X × X | obs v.1 = obs v.2} :=
      measurableSet_eq_fun (h.comp measurable_fst) (h.comp measurable_snd)
    refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
    have e1 := ae_of_ae_map h1.aemeasurable (((paired_fst (ν := ν) h).symm ▸ hd :
      ∀ᵐ q ∂(paired ν obs).map (fun p => (p.1, p.2.1)), obs q.2 = q.1))
    have e2 := ae_of_ae_map h2.aemeasurable (((paired_snd (ν := ν) h).symm ▸ hd :
      ∀ᵐ q ∂(paired ν obs).map (fun p => (p.1, p.2.2)), obs q.2 = q.1))
    filter_upwards [e1, e2] with p a b
    exact a.trans b.symm

/-- One probability measure: agreement on the conditionally independent pair
gives a measurable factor. -/
theorem factor [StandardBorelSpace Z] [Nonempty Z] (h : Measurable obs)
    {out : X → Z} (ho : Measurable out)
    (ha : ∀ᵐ v ∂(paired ν obs).map Prod.snd, out v.1 = out v.2) :
    ∃ g : Y → Z, Measurable g ∧ ∀ᵐ x ∂ν, g (obs x) = out x := by
  let κ : Kernel Y X := condDistrib id obs ν
  have he := measurableEmbedding_embeddingReal Z
  let c : Y → ℝ := fun y => ∫ x, embeddingReal Z (out x) ∂κ y
  have hc : Measurable c :=
    ((he.measurable.comp ho).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  let g : Y → Z := fun y => he.invFun (c y)
  have hg : Measurable g := he.measurable_invFun.comp hc
  refine ⟨g, hg, ?_⟩
  have hp : ∀ᵐ y ∂ν.map obs, ∀ᵐ v ∂(κ ×ₖ κ) y, out v.1 = out v.2 :=
    Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_snd.aemeasurable ha)
  have hS : MeasurableSet {q : Y × X | g q.1 = out q.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) (ho.comp measurable_snd)
  have hq : ∀ᵐ q ∂(ν.map obs) ⊗ₘ κ, g q.1 = out q.2 := by
    rw [Measure.ae_compProd_iff hS]
    filter_upwards [hp] with y hy
    rw [Kernel.prod_apply] at hy
    obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hy).exists
    replace hx₀ : ∀ᵐ x ∂κ y, out x₀ = out x := hx₀
    have hi : (fun x => embeddingReal Z (out x)) =ᵐ[κ y] fun _ => embeddingReal Z (out x₀) :=
      hx₀.mono fun x hx => congrArg _ hx.symm
    have hcy : c y = embeddingReal Z (out x₀) := by
      dsimp only [c]
      rw [integral_congr_ae hi, integral_const,
        probReal_univ, one_smul]
    filter_upwards [hx₀] with x hx
    change he.invFun (c y) = out x
    rw [hcy, he.leftInverse_invFun, hx]
  rw [compProd_map_condDistrib h.aemeasurable aemeasurable_id] at hq
  exact ae_of_ae_map (h.prodMk measurable_id).aemeasurable hq
end

/-- The abstract piece of the plan of P559, without extra hypotheses. -/
theorem Gap8_of : P559.Gap8 := by
  intro X Y Z _ _ _ _ _ _ _ μ obs out hμ hobs hout H
  by_cases h0 : Measure.sum μ = 0
  · refine ⟨fun _ => Classical.arbitrary Z, measurable_const, fun n => ?_⟩
    rw [Measure.sum_eq_zero.1 h0 n]
    simp
  · have : NeZero (Measure.sum μ) := ⟨h0⟩
    have : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      exact h0 (Measure.eq_zero_of_isEmpty _)
    obtain ⟨g, hg, hgo⟩ := factor (ν := (Measure.sum μ).toFinite) hobs hout
      (H _ inferInstance (toFinite_absolutelyContinuous _) _ (paired_joining hobs))
    refine ⟨g, hg, fun n => ?_⟩
    exact ((Measure.absolutelyContinuous_sum_right n
      Measure.AbsolutelyContinuous.rfl).trans (absolutelyContinuous_toFinite _)).ae_le hgo

#print axioms Gap8_of
end CriticalFK.P1296
