import CriticalFK.P493TreeArea
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Moving the independent tape from a filling to the outside data. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem measurable_countable_map {X A B : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] (κ : ℕ → Measure A)
    [∀ k, SFinite (κ k)] {p : X → ℕ} (hp : Measurable p)
    {f : X × A → B} (hf : Measurable f) :
    Measurable fun x => (κ (p x)).map (fun a => f (x, a)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hm : Measurable fun z : X × ℕ => κ z.2 {a | f (z.1, a) ∈ S} := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact measurable_measure_prodMk_left (ν := κ k) (hf hS)
  convert hm.comp (measurable_id.prodMk hp) using 1
  funext x
  exact Measure.map_apply (hf.comp (measurable_const.prodMk measurable_id)) hS

def bareLaw (k : ℕ) : Measure S08.Filling :=
  (S03.criticalDisk k).map (Sigma.mk k)

instance bareLaw_probability (k : ℕ) : IsProbabilityMeasure (bareLaw k) := by
  haveI := P308.criticalDisk_probability k
  unfold bareLaw
  infer_instance

instance tapeLaw_probability : IsProbabilityMeasure tapeLaw := by
  unfold tapeLaw
  infer_instance

instance finiteLaw_probability (k : ℕ) : IsProbabilityMeasure (finiteLaw k) := by
  change IsProbabilityMeasure ((bareLaw k).prod tapeLaw)
  infer_instance

theorem filled_eq_bind {X : Type} [MeasurableSpace X] (ρ : Measure X) (p : X → ℕ) :
    filled ρ p = ρ.bind (fun x => (bareLaw (p x)).map (Prod.mk x)) := by
  unfold filled
  apply congrArg (Measure.bind ρ)
  funext x
  have hm : Measurable (Prod.mk x : S08.Filling → X × S08.Filling) :=
    measurable_const.prodMk measurable_id
  exact (Measure.map_map hm (measurable_from_top (f := Sigma.mk (p x)))).symm

theorem lintegral_filled {X : Type} [MeasurableSpace X] (ρ : Measure X)
    {p : X → ℕ} (hp : Measurable p) {f : X × S08.Filling → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂filled ρ p = ∫⁻ x, ∫⁻ C, f (x, C) ∂bareLaw (p x) ∂ρ := by
  have hm : Measurable fun x => (bareLaw (p x)).map (Prod.mk x) :=
    measurable_countable_map bareLaw hp (f := fun z : X × S08.Filling => z) measurable_id
  rw [filled_eq_bind, Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun x => lintegral_map hf (measurable_const.prodMk measurable_id)

theorem filled_probability {X : Type} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] {p : X → ℕ} (hp : Measurable p) :
    IsProbabilityMeasure (filled ρ p) := by
  constructor
  rw [← lintegral_one, lintegral_filled ρ hp measurable_const]
  simp

theorem filled_tape_map {X B : Type} [MeasurableSpace X] [MeasurableSpace B]
    (ρ : Measure X) [SFinite ρ] {p : X → ℕ} (hp : Measurable p)
    {f : X × FDisk → B} (hf : Measurable f) :
    (filled (ρ.prod tapeLaw) (fun z => p z.1)).map
        (fun z : (X × Tape) × S08.Filling => f (z.1.1, z.2, z.1.2)) =
      ρ.bind (fun x => (finiteLaw (p x)).map (fun C => f (x, C))) := by
  have hg : Measurable fun z : (X × Tape) × S08.Filling => f (z.1.1, z.2, z.1.2) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  apply Measure.ext_of_lintegral
  intro g hg'
  rw [lintegral_map hg' hg,
    lintegral_filled (ρ.prod tapeLaw) (p := fun z => p z.1)
      (f := fun z => g (f (z.1.1, z.2, z.1.2))) (hp.comp measurable_fst) (hg'.comp hg),
    Measure.lintegral_bind (measurable_countable_map finiteLaw hp hf).aemeasurable
      hg'.aemeasurable]
  have hm : Measurable fun z : X × Tape =>
      ∫⁻ C, g (f (z.1, C, z.2)) ∂bareLaw (p z.1) := by
    have h : Measurable fun z : (X × Tape) × ℕ =>
        ∫⁻ C, g (f (z.1.1, C, z.1.2)) ∂bareLaw z.2 := by
      refine measurable_from_prod_countable_left fun k => ?_
      exact Measurable.lintegral_prod_right' (ν := bareLaw k) (hg'.comp hg)
    exact h.comp (measurable_id.prodMk (hp.comp measurable_fst))
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hfx : Measurable fun C : FDisk => f (x, C) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map hg' hfx]
  exact (lintegral_prod_symm (μ := bareLaw (p x)) (ν := tapeLaw)
    (fun C => g (f (x, C))) (hg'.comp hfx).aemeasurable).symm

theorem map_bind_measure {X A B : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] (ρ : Measure X)
    {κ : X → Measure A} (hκ : Measurable κ) {f : A → B} (hf : Measurable f) :
    (ρ.bind κ).map f = ρ.bind fun x => (κ x).map f := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable fun x => (κ x).map f := (Measure.measurable_map f hf).comp hκ
  rw [lintegral_map hg hf,
    Measure.lintegral_bind (f := fun a => g (f a)) hκ.aemeasurable (hg.comp hf).aemeasurable,
    Measure.lintegral_bind hm.aemeasurable hg.aemeasurable]
  exact lintegral_congr fun x => (lintegral_map hg hf).symm

theorem forget_noise_law {X A B : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] (ρ : Measure X) (ν : Measure A)
    (μ : Measure B) [SFinite ρ] [IsProbabilityMeasure ν] [SFinite μ] :
    ((ρ.prod ν).prod μ).map (fun z => (z.1.1, z.2)) = ρ.prod μ := by
  have hf : Measurable fun z : (X × A) × B => (z.1.1, z.2) :=
    measurable_fst.fst.prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf,
    lintegral_prod (fun z : (X × A) × B => g (z.1.1, z.2)) (hg.comp hf).aemeasurable,
    lintegral_prod (fun z : X × A => ∫⁻ b, g (z.1, b) ∂μ)
      (Measurable.lintegral_prod_right' (ν := μ) (hg.comp hf)).aemeasurable,
    lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro x
  simp

#print axioms filled_tape_map
#print axioms forget_noise_law
end CriticalFK.P493
