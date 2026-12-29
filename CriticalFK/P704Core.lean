import CriticalFK.I01StatementsActualFamilies
import CriticalFK.P589Profiles
import CriticalFK.P589Charts
import CriticalFK.P495LoopTransport

/-! P704. General facts on conditional laws, and the reduction of U8.7c, U8.7e and P8.7 to two facts:
the profile law given the full input is a function of state, loops and height in the chart (`FullFree`), and
these can be read from the two fields (`ReadBack`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- A kernel which reads a part of the input only is the conditional law given every part in between. -/
theorem condDistrib_of_factor_map {Ω V C H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace C]
    [MeasurableSpace H] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {z : Ω → Z} {v : Ω → V} {c : V → C} {h : C → H} (hz : AEMeasurable z μ) (hv : AEMeasurable v μ)
    (hc : Measurable c) (hh : Measurable h) (k : Kernel H Z) [IsMarkovKernel k]
    (e : ∀ᵐ s ∂μ, condDistrib z v μ (v s) = k (h (c (v s)))) :
    ∀ᵐ y ∂μ.map fun s => c (v s), condDistrib z (fun s => c (v s)) μ y = k (h y) := by
  have hcv : AEMeasurable (fun s => c (v s)) μ := hc.comp_aemeasurable hv
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := k.comap h hh) hcv hz ?_
  have e1 := compProd_map_condDistrib hv hz (μ := μ)
  ext A hA
  have hm : Measurable fun p : V × Z => (c p.1, p.2) := (hc.comp measurable_fst).prodMk measurable_snd
  have e2 : μ.map (fun s => (c (v s), z s)) = (μ.map fun s => (v s, z s)).map fun p => (c p.1, p.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hv.prodMk hz)]; rfl
  rw [e2, ← e1, Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left (hm hA)).aemeasurable hv,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hA).aemeasurable hcv]
  refine lintegral_congr_ae (e.mono fun s hs => ?_)
  simp only [hs, Kernel.comap_apply]
  rfl

theorem condDistrib_of_factor {Ω V C H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace C]
    [MeasurableSpace H] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {z : Ω → Z} {v : Ω → V} {c : V → C} {h : C → H} (hz : AEMeasurable z μ) (hv : AEMeasurable v μ)
    (hc : Measurable c) (hh : Measurable h) (k : Kernel H Z) [IsMarkovKernel k]
    (e : ∀ᵐ s ∂μ, condDistrib z v μ (v s) = k (h (c (v s)))) :
    ∀ᵐ s ∂μ, condDistrib z (fun s => c (v s)) μ (c (v s)) = k (h (c (v s))) :=
  ae_of_ae_map (hc.comp_aemeasurable hv) (condDistrib_of_factor_map μ hz hv hc hh k e)

private theorem extra_law {Ω V W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {z : Ω → Z} {v : Ω → V} (hz : Measurable z) (hv : Measurable v)
    (K : Kernel V W) [IsMarkovKernel K] (M : Kernel Ω W) [IsMarkovKernel M] (hM : ∀ᵐ ω ∂μ, M ω = K (v ω)) :
    (μ ⊗ₘ M).map (fun s : Ω × W => ((v s.1, s.2), z s.1)) =
      (μ ⊗ₘ M).map (fun s : Ω × W => (v s.1, s.2)) ⊗ₘ (condDistrib z v μ).comap Prod.fst measurable_fst := by
  ext A hA
  have h1 : Measurable fun s : Ω × W => ((v s.1, s.2), z s.1) := by fun_prop
  have h2 : Measurable fun s : Ω × W => (v s.1, s.2) := by fun_prop
  let κ := condDistrib z v μ
  have hF : Measurable fun p : V × Z => K p.1 {w | ((p.1, w), p.2) ∈ A} := by
    have := Kernel.measurable_kernel_prodMk_left (κ := K.comap (Prod.fst : V × Z → V) measurable_fst)
      (t := (fun q : (V × Z) × W => ((q.1.1, q.2), q.1.2)) ⁻¹' A)
      ((by fun_prop : Measurable fun q : (V × Z) × W => ((q.1.1, q.2), q.1.2)) hA)
    exact this
  have hG : Measurable fun p : V × W => κ p.1 {t | (p, t) ∈ A} :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.fst : V × W → V) measurable_fst) hA
  have hG' : Measurable fun a : Ω × W => κ (v a.1) {t | ((v a.1, a.2), t) ∈ A} := hG.comp h2
  rw [Measure.map_apply h1 hA, Measure.compProd_apply (h1 hA), Measure.compProd_apply hA, lintegral_map
    (Kernel.measurable_kernel_prodMk_left hA) h2]
  calc _ = ∫⁻ ω, K (v ω) {w | ((v ω, w), z ω) ∈ A} ∂μ := lintegral_congr_ae (hM.mono fun ω h => by simp only [h]; rfl)
    _ = ∫⁻ p, K p.1 {w | ((p.1, w), p.2) ∈ A} ∂μ.map (fun ω => (v ω, z ω)) := (lintegral_map hF (hv.prodMk hz)).symm
    _ = ∫⁻ y, ∫⁻ t, K y {w | ((y, w), t) ∈ A} ∂κ y ∂μ.map v := by
      rw [← compProd_map_condDistrib hv.aemeasurable hz.aemeasurable, Measure.lintegral_compProd hF]
    _ = ∫⁻ y, ∫⁻ w, κ y {t | ((y, w), t) ∈ A} ∂K y ∂μ.map v := by
      refine lintegral_congr fun y => ?_
      have hy : MeasurableSet {p : Z × W | ((y, p.2), p.1) ∈ A} :=
        (by fun_prop : Measurable fun p : Z × W => ((y, p.2), p.1)) hA
      exact (Measure.prod_apply hy).symm.trans (Measure.prod_apply_symm hy)
    _ = ∫⁻ ω, ∫⁻ w, κ (v ω) {t | ((v ω, w), t) ∈ A} ∂K (v ω) ∂μ :=
      lintegral_map (Measurable.lintegral_kernel_prod_right hG) hv
    _ = ∫⁻ ω, ∫⁻ w, κ (v ω) {t | ((v ω, w), t) ∈ A} ∂M ω ∂μ :=
      lintegral_congr_ae (hM.mono fun ω h => by simp only [h])
    _ = ∫⁻ a, κ (v a.1) {t | ((v a.1, a.2), t) ∈ A} ∂(μ ⊗ₘ M) := (Measure.lintegral_compProd hG').symm

/-- An extra variable which is drawn from the input alone does not change the conditional law. -/
theorem condDistrib_extra {Ω V W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {z : Ω → Z} {v : Ω → V} (hz : AEMeasurable z μ) (hv : AEMeasurable v μ)
    (K : Kernel V W) [IsMarkovKernel K] (M : Kernel Ω W) [IsMarkovKernel M] (hM : ∀ᵐ ω ∂μ, M ω = K (v ω)) :
    ∀ᵐ s ∂(μ ⊗ₘ M), condDistrib (fun s : Ω × W => z s.1) (fun s : Ω × W => (v s.1, s.2)) (μ ⊗ₘ M) (v s.1, s.2) =
      condDistrib z v μ (v s.1) := by
  have q : Measure.QuasiMeasurePreserving (Prod.fst : Ω × W → Ω) (μ ⊗ₘ M) μ :=
    ⟨measurable_fst, (Measure.fst_compProd μ M).le.absolutelyContinuous⟩
  have ez := q.ae hz.ae_eq_mk
  have ev := q.ae hv.ae_eq_mk
  have hz' : AEMeasurable (fun s : Ω × W => z s.1) (μ ⊗ₘ M) := hz.comp_quasiMeasurePreserving q
  have hv' : AEMeasurable (fun s : Ω × W => (v s.1, s.2)) (μ ⊗ₘ M) :=
    (hv.comp_quasiMeasurePreserving q).prodMk measurable_snd.aemeasurable
  refine ae_of_ae_map (p := fun y : V × W => condDistrib (fun s : Ω × W => z s.1) (fun s : Ω × W => (v s.1, s.2))
    (μ ⊗ₘ M) y = condDistrib z v μ y.1) hv' ?_
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := (condDistrib z v μ).comap Prod.fst measurable_fst) hv' hz' ?_
  have ep : (fun s : Ω × W => (v s.1, s.2)) =ᵐ[μ ⊗ₘ M] fun s => (hv.mk v s.1, s.2) := ev.mono fun s h => by simp only [h]
  have e1 : (fun s : Ω × W => ((v s.1, s.2), z s.1)) =ᵐ[μ ⊗ₘ M] fun s => ((hv.mk v s.1, s.2), hz.mk z s.1) := by
    filter_upwards [ez, ev] with s h h'
    simp only [h, h']
  rw [Measure.map_congr e1, Measure.map_congr ep, condDistrib_congr hz.ae_eq_mk hv.ae_eq_mk]
  exact extra_law μ hz.measurable_mk hv.measurable_mk K M (by
    filter_upwards [hM, hv.ae_eq_mk] with ω h h'
    rw [h, h'])

/-! The central loop in a chart is a random variable. -/

theorem dLoop_map_change (f g : P589.HomeoCode) (a : ST3.Loop) :
    dist (a.map f.homeo) (a.map g.homeo) ≤ dist f.val g.val := by
  have h : ST3.dLoop (a.map f.homeo) (a.map g.homeo) ≤ dist f.val g.val := by
    unfold ST3.Loop.map
    rw [ST3.dLoop_loopOf]
    refine (P12.frechet_le _ _ (Homeomorph.refl _)).trans ((ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_)
    change dist (f.homeo _) (g.homeo _) ≤ _
    rw [P589.HomeoCode.homeo_apply, P589.HomeoCode.homeo_apply]
    exact ContinuousMap.dist_apply_le_dist _
  exact h

theorem loop_map_continuous (f : ST3.Sphere ≃ₜ ST3.Sphere) : Continuous fun a : ST3.Loop => a.map f := by
  refine Metric.continuous_iff.mpr fun a ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun b hb => (P352.dLoop_map_le (half_pos hε).le (fun x y hxy => h hxy) hb).trans_lt (half_lt_self hε)⟩

theorem loop_map_joint_continuous : Continuous fun x : P589.HomeoCode × ST3.Loop => x.2.map x.1.homeo := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨f, a⟩
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (loop_map_continuous f.homeo).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨g, b⟩ hg
  have h1 : dist g.val f.val < ε / 2 := (le_max_left _ _).trans_lt (hg.trans_le (min_le_right _ _))
  have h2 : dist b a < δ := (le_max_right _ _).trans_lt (hg.trans_le (min_le_left _ _))
  calc _ ≤ dist (b.map g.homeo) (b.map f.homeo) + dist (b.map f.homeo) (a.map f.homeo) := dist_triangle _ _ _
    _ < ε := by linarith [dLoop_map_change g f b, hd h2]

theorem gaugeLoop_measurable (g : ReadChart) : Measurable (gaugeLoop g) := by
  have hn : Measurable fun s : S09.SphereMarked => P589.homeoCode (gaugeMap g s.1) := by
    refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.mpr fun z => ?_)
    by_cases hg : g = .marks
    · simpa [gaugeMap, hg, S16.prescribedNormalization, Function.comp_def] using
        P49.measurable_normalizingMap_inverse.comp
          ((measurable_snd.comp measurable_fst : Measurable fun s : S09.SphereMarked => s.1.2).prodMk measurable_const)
    · simp [gaugeMap, hg]
  have := loop_map_joint_continuous.measurable.comp (hn.prodMk (measurable_fst.comp measurable_snd))
  simp only [Function.comp_def, P589.homeoCode_homeo] at this
  exact this

end CriticalFK.P704
