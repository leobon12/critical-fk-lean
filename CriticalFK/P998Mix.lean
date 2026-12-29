import CriticalFK.P932Plan
import MoT.POIAB

/-! P998, part 1: a mixture over a random point and finitely many random marks, where the marks are
conditionally independent, is the iterated mixture. Only rectangle tests of the joint law are used. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P998

variable {Ω V D E ι : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace D]
  [MeasurableSpace E] [Fintype ι]

/-- A measure which is not a probability measure is replaced by a fixed Dirac mass. -/
def fix (x : E) (M : Measure E) : Measure E := if M univ = 1 then M else Measure.dirac x

theorem measurable_fix (x : E) : Measurable (fix x) :=
  Measurable.ite ((Measure.measurable_coe .univ) (measurableSet_singleton 1)) measurable_id
    measurable_const

instance fix_prob (x : E) (M : Measure E) : IsProbabilityMeasure (fix x M) := by
  unfold fix
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

theorem fix_eq (x : E) (M : Measure E) [h : IsProbabilityMeasure M] : fix x M = M :=
  ite_eq_left h.measure_univ

theorem bind_map_ae {μ : Measure Ω} {f : Ω → V} (hf : AEMeasurable f μ) {g : V → Measure E}
    (hg : Measurable g) : (μ.map f).bind g = μ.bind fun x => g (f x) := by
  ext s hs
  have h1 := (Measure.measurable_coe hs).comp hg
  rw [Measure.bind_apply hs hg.aemeasurable, Measure.bind_apply (f := fun x => g (f x)) hs (hg.comp_aemeasurable hf)]
  exact lintegral_map' h1.aemeasurable hf

theorem measurable_pi_fam {M : V → ι → Measure E} [∀ v i, IsProbabilityMeasure (M v i)]
    (hM : ∀ i, Measurable fun v => M v i) : Measurable fun v => Measure.pi (M v) := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hs i trivial)).comp (hM i)
  · simp only [measure_univ]
    exact measurable_const

/-- Independent marks followed by independent samples. -/
theorem pi_bind (κ : ι → Measure D) [∀ i, IsProbabilityMeasure (κ i)] (L : ι → D → Measure E)
    [∀ i d, IsProbabilityMeasure (L i d)] (hL : ∀ i, Measurable (L i)) :
    (Measure.pi κ).bind (fun r => Measure.pi fun i => L i (r i)) =
      Measure.pi fun i => (κ i).bind (L i) := by
  have hb : ∀ i, IsProbabilityMeasure ((κ i).bind (L i)) := fun i =>
    isProbabilityMeasure_bind (hL i).aemeasurable (ae_of_all _ fun _ => inferInstance)
  have hm : Measurable fun r : ι → D => Measure.pi fun i => L i (r i) :=
    measurable_pi_fam fun i => (hL i).comp (measurable_pi_apply i)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hm.aemeasurable]
  simp only [Measure.pi_pi]
  rw [MoT.POIA.lintegral_pi_prod κ (f := fun i d => L i d (s i))
    (fun i => (Measure.measurable_coe (hs i)).comp (hL i))]
  exact Finset.prod_congr rfl fun i _ => (Measure.bind_apply (hs i) (hL i).aemeasurable).symm

theorem measurable_pair {W : Type} [MeasurableSpace W] {p : W → V} (hp : Measurable p)
    {M : W → Measure E} (hM : Measurable M) [∀ w, IsProbabilityMeasure (M w)] :
    Measurable fun w => (M w).map (Prod.mk (p w)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let κ : ProbabilityTheory.Kernel W E := ⟨M, hM⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (M w))⟩
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ)
    (((hp.comp measurable_fst).prodMk measurable_snd : Measurable fun q : W × E => (p q.1, q.2)) hs)
  have e : (fun w => (M w).map (Prod.mk (p w)) s) = fun w => κ w (Prod.mk w ⁻¹' ((fun q : W × E => (p q.1, q.2)) ⁻¹' s)) :=
    funext fun w => Measure.map_apply measurable_prodMk_left hs
  rw [e]; exact h

/-- The joint law of the point and its marks. -/
def joint (Q : Measure V) (κ : V → ι → Measure D) : Measure (V × (ι → D)) :=
  Q.bind fun v => (Measure.pi (κ v)).map (Prod.mk v)

variable {μ : Measure Ω} {Q : Measure V} {p : Ω → V} {R : Ω → ι → D} {κ : V → ι → Measure D}

theorem joint_law [IsFiniteMeasure μ] (hp : AEMeasurable p μ) (hR : AEMeasurable R μ)
    [∀ v i, IsProbabilityMeasure (κ v i)] (hκ : ∀ i, Measurable fun v => κ v i)
    (h : ∀ B, MeasurableSet B → ∀ S : ι → Set D, (∀ i, MeasurableSet (S i)) →
      μ (p ⁻¹' B ∩ R ⁻¹' univ.pi S) = ∫⁻ v in B, ∏ i, κ v i (S i) ∂Q) :
    μ.map (fun w => (p w, R w)) = joint Q κ := by
  have hm : Measurable fun v => (Measure.pi (κ v)).map (Prod.mk v) :=
    measurable_pair measurable_id (measurable_pi_fam hκ)
  have key : ∀ B, MeasurableSet B → ∀ S : ι → Set D, (∀ i, MeasurableSet (S i)) →
      μ.map (fun w => (p w, R w)) (B ×ˢ univ.pi S) = joint Q κ (B ×ˢ univ.pi S) := by
    intro B hB S hS
    have hs := hB.prod (MeasurableSet.univ_pi hS)
    rw [Measure.map_apply_of_aemeasurable (hp.prodMk hR) hs, joint,
      Measure.bind_apply hs hm.aemeasurable]
    refine (h B hB S hS).trans ?_
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun v => ?_
    rw [Measure.map_apply measurable_prodMk_left hs]
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, mk_preimage_prod_right hv, Measure.pi_pi]
    · rw [indicator_of_notMem hv, mk_preimage_prod_right_eq_empty hv, measure_empty]
  refine ext_of_generate_finite _ (generateFrom_eq_prod (C := {s : Set V | MeasurableSet s})
    (D := univ.pi '' univ.pi fun _ : ι => {s : Set D | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet generateFrom_pi
    ⟨fun _ => univ, fun _ => MeasurableSet.univ, iUnion_const _⟩
    ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, pi_univ _⟩, iUnion_const _⟩).symm
    (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) ?_ ?_
  · rintro _ ⟨B, hB, _, ⟨S, hS, rfl⟩, rfl⟩
    exact key B hB S fun i => hS i trivial
  · simpa using key univ .univ (fun _ => univ) fun _ => .univ

variable {U : Type} [MeasurableSpace U]

/-- **Conditional replacement for a measurable kernel.** -/
theorem mix_eq (hj : μ.map (fun w => (p w, R w)) = joint Q κ) (hp : AEMeasurable p μ) (hR : AEMeasurable R μ)
    [∀ v i, IsProbabilityMeasure (κ v i)] (hκ : ∀ i, Measurable fun v => κ v i)
    {lab : V → ι → U} (hl : Measurable lab) {L : U × D → Measure E} (hL : Measurable L)
    [∀ q, IsProbabilityMeasure (L q)] :
    μ.bind (fun w => (Measure.pi fun i => L (lab (p w) i, R w i)).map (Prod.mk (p w))) =
      Q.bind fun v => (Measure.pi fun i => (κ v i).bind fun d => L (lab v i, d)).map (Prod.mk v) := by
  let N : V × (ι → D) → Measure (ι → E) := fun q => Measure.pi fun i => L (lab q.1 i, q.2 i)
  have hN : Measurable N := measurable_pi_fam fun i => hL.comp
    (((measurable_pi_apply i).comp (hl.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hNp : ∀ q, IsProbabilityMeasure (N q) := fun q => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hΨ : Measurable fun q => (N q).map (Prod.mk q.1) := measurable_pair measurable_fst hN
  have hm : Measurable fun v => (Measure.pi (κ v)).map (Prod.mk v) :=
    measurable_pair measurable_id (measurable_pi_fam hκ)
  refine (bind_map_ae (hp.prodMk hR) hΨ).symm.trans ?_
  rw [hj, joint, Measure.bind_bind hm.aemeasurable hΨ.aemeasurable]
  congr 1
  funext v
  rw [bind_map_ae measurable_prodMk_left.aemeasurable hΨ,
    ← pi_bind (κ v) (fun i d => L (lab v i, d)) fun i => hL.comp measurable_prodMk_left]
  have hv : Measurable fun r : ι → D => N (v, r) := hN.comp measurable_prodMk_left
  ext s hs
  rw [Measure.bind_apply (f := fun r => (N (v, r)).map (Prod.mk v)) hs
      (hΨ.comp (measurable_prodMk_left (x := v))).aemeasurable, Measure.map_apply measurable_prodMk_left hs, Measure.bind_apply (measurable_prodMk_left hs) hv.aemeasurable]
  exact lintegral_congr fun r => Measure.map_apply measurable_prodMk_left hs

end CriticalFK.P998
#print axioms CriticalFK.P998.mix_eq
#print axioms CriticalFK.P998.joint_law
