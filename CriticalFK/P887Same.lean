import CriticalFK.P887Posterior
import CriticalFK.P594Final
import CriticalFK.P701Measure

/-! P887. The kernels of (7.2) of two free surfaces whose reference laws differ by a density in the parameter are one
kernel in converted units, on the entries which occur. No relation between the scales is used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

theorem convertNode_one (v : S12.PrimaryNode) : convertNode 1 v = v := by
  simp [convertNode, P597.convertPath_one]

theorem convertTree_one (T : S12.PrimaryInput) : convertTree 1 T = T := by
  funext a
  have : convertNode 1 = id := funext convertNode_one
  simp [convertTree, this]

theorem convertPayload_one (u : BlockPayload) : convertPayload 1 u = u := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => convertTree_one _)
  simp [convertPayload, convertReadout, P597.convertPath_one]

/-- Uniqueness: a kernel of the payload given the entry is the posterior kernel. -/
theorem half_rule {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {e : Z → EntryData}
    {U : Z → BlockPayload} (he : Measurable e) (hU : Measurable U) (M : Kernel EntryData BlockPayload)
    [IsMarkovKernel M] (hM : μ.map (fun z => (e z,U z)) = μ.map e ⊗ₘ M) (κ : Kernel ParamMode BlockPayload)
    [IsMarkovKernel κ] (hκ : μ.map (fun z => (((e z).1,(e z).2.1),U z)) = μ.map (fun z => ((e z).1,(e z).2.1)) ⊗ₘ κ)
    (g : ParamMode × BlockPayload → TreeArray) (hg : Measurable g)
    (hgT : ∀ᵐ z ∂μ, g (((e z).1,(e z).2.1),U z) = (e z).2.2) :
    ∀ᵐ a ∂μ.map e, M a = F08.posterior κ g hg ((a.1,a.2.1),a.2.2) := by
  have hS : Measurable fun z => ((e z).1,(e z).2.1) := he.fst.prodMk he.snd.fst
  have h1 := posterior_rule hS hU he.snd.snd κ hκ g hg hgT
  have has : Measurable fun a : EntryData => ((a.1,a.2.1),a.2.2) := by fun_prop
  let P : Kernel EntryData BlockPayload := (F08.posterior κ g hg).comap (fun a => ((a.1,a.2.1),a.2.2)) has
  have hb : Measurable fun v : ParamMode × TreeArray => ((v.1.1,(v.1.2,v.2)) : EntryData) := by fun_prop
  have h2 := F08.map_condition (μ.map fun z => (((e z).1,(e z).2.1),(e z).2.2)) (F08.posterior κ g hg) _ hb P
    (ae_of_all _ fun _ => rfl)
  have hb' : Measurable fun v : (ParamMode × TreeArray) × BlockPayload =>
      (((v.1.1.1,(v.1.1.2,v.1.2)) : EntryData),v.2) := by fun_prop
  rw [← h1, Measure.map_map hb' ((hS.prodMk he.snd.snd).prodMk hU), Measure.map_map hb (hS.prodMk he.snd.snd)] at h2
  have h3 : μ.map (fun z => (e z,U z)) = μ.map e ⊗ₘ P := h2
  rw [hM] at h3
  exact Kernel.ae_eq_of_compProd_eq h3

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {r : ℝ}

/-- (7.2) for one block without a density. -/
theorem plain_rule {κ : SurfaceKind} (hx : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode}
    (M : Fin c.blocks → Kernel EntryData BlockPayload) [∀ b, IsMarkovKernel (M b)]
    (hM : P596.ProductRule x L c M) (b : Fin c.blocks) (bound : ℕ) :
    (limitChartMeasure x.primary c bound).map (fun z => (entryData c b (L.cut c z),(L.actual c b z).2)) =
      (limitChartMeasure x.primary c bound).map (fun z => entryData c b (L.cut c z)) ⊗ₘ M b := by
  have h := block_rule hx M hM b bound (h := fun _ => 1) measurable_const
  simp only [show (fun _ : Ω × MosaicMarks => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h
  exact h

theorem common_posterior (hT : Twins fun U V => U = V) (hR : L7_15_readers) (hfac : U7_4_factorization_actual)
    (hB : BlockReadoutBorel) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists) (hr : 0 < r)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks .free y T' F' N)
    {c c' : FiniteChartCode} (hc : c.Separable) (hc' : c'.Separable) {b : Fin c.blocks} {b' : Fin c'.blocks}
    (hs : SameLocal ⟨c,b⟩ ⟨c',b'⟩)
    (href : S13.L7_21_reference (L.reference c b) (N.reference c' b') (P597.parameterEquiv r hr)
      (P597.payloadEquiv r hr))
    (M : Fin c.blocks → Kernel EntryData BlockPayload) (M' : Fin c'.blocks → Kernel EntryData BlockPayload)
    [∀ b, IsMarkovKernel (M b)] [∀ b, IsMarkovKernel (M' b)]
    (hM : P596.ProductRule x L c M) (hM' : P596.ProductRule y N c' M') :
    ∃ P : Kernel EntryData BlockPayload, IsMarkovKernel P ∧
      (∀ bound, ∀ᵐ e ∂(limitChartMeasure x.primary c bound).map (fun z => entryData c b (L.cut c z)),
        M b e = P e) ∧
      ∀ bound, ∀ᵐ e ∂(limitChartMeasure y.primary c' bound).map (fun z => entryData c' b' (N.cut c' z)),
        M' b' e = (P (convertEntry r⁻¹ e)).map (convertPayload r) := by
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have px := P594.extraction_of hx
  have py := P594.extraction_of hy
  have : IsProbabilityMeasure (L.reference c b) := href.1
  have : IsProbabilityMeasure (N.reference c' b') := href.2.1
  obtain ⟨G, hG, g1, g2⟩ := common_projector hT px py hc hc' hs one_pos hri
  let κ : Kernel ParamMode BlockPayload := (L.reference c b).condKernel.comap Prod.fst measurable_fst
  let g : ParamMode × BlockPayload → TreeArray := fun v => G (v.2,v.1.2)
  have hg : Measurable g := hG.comp (measurable_snd.prodMk measurable_fst.snd)
  have has : Measurable fun a : EntryData => ((a.1,a.2.1),a.2.2) := by fun_prop
  refine ⟨(F08.posterior κ g hg).comap _ has, inferInstance, fun bound => ?_, fun bound => ?_⟩
  · have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) := (px.2.2.2.2.2 c bound).2.1
    have he : Measurable fun z => entryData c b (L.cut c z) :=
      (P599.entryData_measurable c b).comp (px.2.2.2.2.1 c)
    refine half_rule he (px.2.2.2.1 c b).snd (M b) (plain_rule hx M hM b bound) κ
      (block_free hR hfac px hc b bound) g hg ?_
    have h := ae_of_ae_map (measurable_recordAt px.2.2.2 c b one_pos).aemeasurable (Measure.ae_sum_iff.1 g1 bound)
    filter_upwards [h] with z hz
    simp only [recordAt, convertPayload_one, convertTree_one] at hz
    exact hz
  · let μ := limitChartMeasure y.primary c' bound
    have hfin : IsFiniteMeasure μ := (py.2.2.2.2.2 c' bound).2.1
    have hcut := py.2.2.2.2.1 c'
    have hU : Measurable fun z => (N.actual c' b' z).2 := (py.2.2.2.1 c' b').snd
    have he : Measurable fun z => entryData c' b' (N.cut c' z) := (P599.entryData_measurable c' b').comp hcut
    have hpm : Measurable fun z => paramMode c' b' (N.cut c' z) := (paramMode_measurable c' b').comp hcut
    let E := (entryEquiv r hr).symm
    let V := (P597.payloadEquiv r hr).symm
    -- the rule of y in the units of x
    let K : Kernel EntryData BlockPayload := ((M' b').comap E.symm E.symm.measurable).map V
    have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ V.measurable
    have hEV : Measurable fun z : EntryData × BlockPayload => (E z.1,V z.2) := by fun_prop
    have h1 : μ.map (fun z => (E (entryData c' b' (N.cut c' z)),V (N.actual c' b' z).2)) =
        μ.map (fun z => E (entryData c' b' (N.cut c' z))) ⊗ₘ K := by
      have h := P314.transport_compProd (μ.map fun z => entryData c' b' (N.cut c' z)) (M' b') E V
      rw [← plain_rule hy M' hM' b' bound, Measure.map_map hEV (he.prodMk hU), Measure.map_map E.measurable he] at h
      exact h
    -- the law of the payload given the parameter, in the units of x
    let a : ParamMode → ParamMode := fun v => (convertParameter r⁻¹ v.1,v.2)
    have ha : Measurable a := ((P597.measurable_convertParameter r⁻¹ hri).comp measurable_fst).prodMk measurable_snd
    have h2 : μ.map (fun z => (a (paramMode c' b' (N.cut c' z)),V (N.actual c' b' z).2)) =
        μ.map (fun z => a (paramMode c' b' (N.cut c' z))) ⊗ₘ κ := by
      let κy : Kernel ParamMode BlockPayload := (N.reference c' b').condKernel.comap Prod.fst measurable_fst
      have h := block_free hR hfac py hc' b' bound
      have hk : ∀ᵐ v ∂μ.map (fun z => paramMode c' b' (N.cut c' z)), κy.map V v = κ (a v) := by
        have k1 := reference_kernel hr href
        have k2 := ae_of_ae_map (P597.measurable_convertParameter r⁻¹ hri).aemeasurable k1
        have k3 := (parameter_ac hB h16 hcomplete py hc' b' bound).ae_le k2
        have k4 := ae_of_ae_map ((paramMode_measurable c' b').fst.comp hcut).aemeasurable k3
        have hset : MeasurableSet {v : ParamMode | κy.map V v = κ (a v)} := by
          have : IsMarkovKernel (κy.map V) := Kernel.IsMarkovKernel.map _ V.measurable
          exact (measurable_id.prodMk ha) (P701.kernel_eq_measurable (κy.map V) κ)
        refine (ae_map_iff hpm.aemeasurable hset).2 ?_
        filter_upwards [k4] with z hz
        rw [Kernel.map_apply _ V.measurable]
        have hi : ∀ s, convertParameter r (convertParameter r⁻¹ s) = s :=
          (P597.parameterEquiv r hr).apply_symm_apply
        simp only [hi] at hz
        exact hz
      have : IsMarkovKernel (κy.map V) := Kernel.IsMarkovKernel.map _ V.measurable
      have h3 := F08.map_condition (μ.map fun z => paramMode c' b' (N.cut c' z)) (κy.map V) a ha κ hk
      have hza : Measurable fun v : ParamMode × BlockPayload => (a v.1,v.2) :=
        (ha.comp measurable_fst).prodMk measurable_snd
      rw [Measure.compProd_map V.measurable, ← h, Measure.map_map (measurable_id.prodMap V.measurable) (hpm.prodMk hU),
        Measure.map_map hza ((measurable_id.prodMap V.measurable).comp (hpm.prodMk hU)), Measure.map_map ha hpm] at h3
      exact h3
    have h4 := ae_of_ae_map (measurable_recordAt py.2.2.2 c' b' hri).aemeasurable (Measure.ae_sum_iff.1 g2 bound)
    have h5 := half_rule (E.measurable.comp he) (V.measurable.comp hU) K h1 κ h2 g hg h4
    rw [← Measure.map_map E.measurable he] at h5
    filter_upwards [ae_of_ae_map E.measurable.aemeasurable h5] with e h6
    have h7 : K (E e) = (M' b' e).map V := by
      rw [Kernel.map_apply _ V.measurable, Kernel.comap_apply, E.symm_apply_apply]
    rw [h7] at h6
    change _ = Measure.map (P597.payloadEquiv r hr) (F08.posterior κ g hg (((E e).1,(E e).2.1),(E e).2.2))
    rw [← h6, Measure.map_map (P597.payloadEquiv r hr).measurable V.measurable]
    have : (P597.payloadEquiv r hr) ∘ V = id := funext fun u => (P597.payloadEquiv r hr).apply_symm_apply u
    rw [this, Measure.map_id]

end CriticalFK.P887
