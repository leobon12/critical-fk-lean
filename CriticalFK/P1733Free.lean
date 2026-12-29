import CriticalFK.P1678
import CriticalFK.P1679Abs

/-! P1733: general rules for elements which are free given others: exchange, one coordinate of a product, products of kernels. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open P1678

section general
variable {Z X Y W : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]

theorem mix {μ : Measure X} {ν : Measure Y} {ρ : Measure W} [SFinite μ] [SFinite ν] [SFinite ρ] :
    ((μ.prod ν).prod ρ).map (fun q : (X × Y) × W => ((q.1.1, q.2), q.1.2)) = (μ.prod ρ).prod ν := by
  have e1 := (measurePreserving_prodAssoc μ ν ρ).map_eq
  have e2 := (measurePreserving_prodAssoc μ ρ ν).symm.map_eq
  have e3 : (μ.prod (ν.prod ρ)).map (Prod.map id Prod.swap) = μ.prod (ρ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  rw [← e2, ← e3, ← e1, Measure.map_map (measurable_id.prodMap measurable_swap) (MeasurableEquiv.measurable _),
    Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

/-- **Exchange.** If `g` is free given `f` and `h` is free given both, then `g` is free given `f` and `h`. -/
theorem swap {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → X} {g : Z → Y} {h : Z → W} {ν : Measure Y} {ρ : Measure W} [SFinite ν] [SFinite ρ]
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (h1 : Free μ f g ν) (h2 : Free μ (fun z => (f z, g z)) h ρ) :
    Free μ (fun z => (f z, h z)) g ν := by
  unfold Free at h1 h2 ⊢
  have mr : Measurable fun q : (X × Y) × W => ((q.1.1, q.2), q.1.2) := by fun_prop
  have h3 : μ.map (fun z => ((f z, g z), h z)) ≪ ((μ.map f).prod ν).prod ρ := h2.trans (h1.prod .rfl)
  have h4 := h3.map mr
  rw [mix, Measure.map_map mr ((hf.prodMk hg).prodMk hh)] at h4
  have h5 := P1679.ac_marginal_prod h4
  rwa [Measure.map_map measurable_fst (mr.comp ((hf.prodMk hg).prodMk hh))] at h5

variable {ι : Type} [Fintype ι]

theorem resample [DecidableEq ι] (μ : Measure X) [IsProbabilityMeasure μ] (i : ι) :
    ((Measure.pi fun _ : ι => μ).prod μ).map (fun p => Function.update p.1 i p.2) = Measure.pi fun _ : ι => μ := by
  rw [← Measure.infinitePi_eq_pi]; exact P660.resample_one μ i

/-- **One coordinate** of a free family is free given the others. -/
theorem coord [DecidableEq ι] {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → X} {g : Z → ι → Y} {ν : Measure Y} [IsProbabilityMeasure ν]
    (hf : Measurable f) (hg : Measurable g) (h : Free μ f g (Measure.pi fun _ => ν)) (i : ι) (c : Y) :
    Free μ (fun z => (f z, Function.update (g z) i c)) (fun z => g z i) ν := by
  have hu := P660.measurable_update (X := Y) i
  have mu : Measurable fun w : ι → Y => Function.update w i c := hu.comp (measurable_id.prodMk measurable_const)
  have h1 : (Measure.pi fun _ : ι => ν).map (fun w => (Function.update w i c, w i)) = ((Measure.pi fun _ : ι => ν).map fun w => Function.update w i c).prod ν := by
    conv_lhs => rw [← resample ν i]
    rw [Measure.map_map (mu.prodMk (measurable_pi_apply i)) hu]
    have e : ((fun w : ι → Y => (Function.update w i c, w i)) ∘ fun p : (ι → Y) × Y => Function.update p.1 i p.2) =
        Prod.map (fun w => Function.update w i c) id := by funext p; simp [Prod.map]
    rw [e, ← Measure.map_prod_map _ _ mu measurable_id, Measure.map_id]
  have mt : Measurable fun q : X × (ι → Y) => (q.1, (Function.update q.2 i c, q.2 i)) :=
    measurable_fst.prodMk ((mu.comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have h2 := Measure.AbsolutelyContinuous.map h mt
  have e2 : ((μ.map f).prod (Measure.pi fun _ : ι => ν)).map (fun q : X × (ι → Y) => (q.1, (Function.update q.2 i c, q.2 i))) =
      (μ.map f).prod (((Measure.pi fun _ : ι => ν).map fun w => Function.update w i c).prod ν) := by
    rw [← h1]
    have := Measure.map_prod_map (μ.map f) (Measure.pi fun _ : ι => ν) measurable_id (mu.prodMk (measurable_pi_apply i))
    rw [Measure.map_id] at this
    exact this.symm
  rw [e2, Measure.map_map mt (hf.prodMk hg)] at h2
  have h3 := h2.map (MeasurableEquiv.prodAssoc (α := X) (β := ι → Y) (γ := Y)).symm.measurable
  rw [(measurePreserving_prodAssoc _ _ _).symm.map_eq, Measure.map_map (MeasurableEquiv.measurable _) (mt.comp (hf.prodMk hg))] at h3
  have h4 := P1679.ac_marginal_prod h3
  rwa [Measure.map_map measurable_fst ((MeasurableEquiv.measurable _).comp (mt.comp (hf.prodMk hg)))] at h4

/-- Independent draws. -/
def many {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω] (κ : Kernel L Ω) [IsMarkovKernel κ] (ι : Type) [Fintype ι] : Kernel (ι → L) (ι → Ω) where
  toFun q := Measure.pi fun i => κ (q i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := Set.pi univ '' Set.pi univ fun _ : ι => {s : Set Ω | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Kernel.measurable_coe κ (ht i trivial)).comp (measurable_pi_apply i)

variable {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω] (κ : Kernel L Ω) [IsMarkovKernel κ]

theorem many_apply (q : ι → L) : many κ ι q = Measure.pi fun i => κ (q i) := rfl

instance : IsMarkovKernel (many κ ι) := ⟨fun q => by rw [many_apply]; infer_instance⟩

/-- Averaging the independent draws over independent questions. -/
theorem many_bind (m : Measure L) [IsProbabilityMeasure m] : (Measure.pi fun _ : ι => m).bind (many κ ι) = Measure.pi fun _ : ι => m.bind κ := by
  have : IsProbabilityMeasure (m.bind κ) := by infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (.univ_pi hs) (Kernel.aemeasurable _)]
  simp only [many_apply, Measure.pi_pi]
  have mk : ∀ i, Measurable fun q => κ q (s i) := fun i => Kernel.measurable_coe κ (hs i)
  have h1 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : ι => m) Finset.univ (fun i q => κ (q i) (s i))
    (iIndepFun_pi (X := fun i q => κ q (s i)) fun i => (mk i).aemeasurable) fun i => (mk i).comp (measurable_pi_apply i)
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.bind_apply (hs i) (Kernel.aemeasurable _)]
  exact (measurePreserving_eval (fun _ : ι => m) i).lintegral_comp (mk i)

/-- The law clause on boxes gives it on all sets. -/
theorem box_law {μ : Measure Z} [IsFiniteMeasure μ] {node : Z → ι → Ω} (hn : Measurable node) {K : Kernel Z (ι → Ω)} [IsMarkovKernel K] {C : Set Z}
    (h : ∀ B : ι → Set Ω, (∀ i, MeasurableSet (B i)) → μ (C ∩ node ⁻¹' Set.pi univ B) = ∫⁻ z in C, K z (Set.pi univ B) ∂μ)
    {B : Set (ι → Ω)} (hB : MeasurableSet B) : μ (C ∩ node ⁻¹' B) = ∫⁻ z in C, K z B ∂μ := by
  have e : (μ.restrict C).map node = (μ.restrict C).bind K := by
    refine ext_of_generate_finite (Set.pi univ '' Set.pi univ fun _ : ι => {s : Set Ω | MeasurableSet s}) generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have mt : MeasurableSet (Set.pi univ t) := .univ_pi fun i => ht i trivial
      rw [Measure.map_apply hn mt, Measure.restrict_apply (hn mt), Measure.bind_apply mt (Kernel.aemeasurable _), inter_comm]
      exact h t fun i => ht i trivial
    · rw [Measure.map_apply hn .univ, Measure.bind_apply .univ (Kernel.aemeasurable _)]; simp
  have := DFunLike.congr_fun e B
  rwa [Measure.map_apply hn hB, Measure.restrict_apply (hn hB), Measure.bind_apply hB (Kernel.aemeasurable _), inter_comm] at this

end general
end CriticalFK.P1733
