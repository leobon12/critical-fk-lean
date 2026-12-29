import CriticalFK.P1432Disk

/-! P1432: all available signatures of one input give its same profile kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1432
open I01 P701

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
  [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading} {L : BlockLimits Ω}
  {K W : Set ℂ} {G : Set P598.Marked} {f : P598.Marked → P598.BlockData}

theorem reading_kernel (hk : L7_20_kernels_actual) (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks .free x T (stageReaders Φ T) L) (hK : IsCompact K)
    (hr : P598.IsReading .marks x L K W G f) :
    ∃ R : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel R ∧
      ∀ᵐ v ∂x.primary.law.map (surfaceInput x),
        ∀ᵐ σ ∂signatureKernel G f v, R σ = P599.profileKernel x .marks T K v := by
  obtain ⟨R, hR, hkR⟩ := hk Φ hΦ .marks (by decide) K hK L.reference
  have hφ := (P589.SurfaceInputMeasurable_of .free Ω x hx.1).2
  let k := P599.profileKernel x .marks T K
  let σ : P598.Marked → LocalSignature := fun v => (localNumber v.2.1,(f v).2)
  have hσ : Measurable σ :=
    ((measurable_of_countable (localNumber : LocalChartType → ℕ)).comp
      measurable_snd.fst).prodMk hr.2.1.snd
  have hm : MeasurableSet {v : P598.Marked | v ∈ G → k v.1 = R (σ v)} := by
    convert hr.1.compl.union ((measurable_fst.prodMk hσ) (kernel_eq_measurable k R)) using 1
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
  have hall := all_charts hx fun c hc hres b =>
    hkR .free Ω x T L hx rfl c hc (fun _ h => by cases h) b
  have hq : ∀ q : LocalChartType, ∀ᵐ v ∂(x.primary.law.map (surfaceInput x)).prod mosaicMarkLaw,
      (v.1,(q,v.2)) ∈ G → k v.1 = R (σ (v.1,(q,v.2))) := by
    intro q
    obtain ⟨hmark, he⟩ := P599.marked_law x hφ
    rw [← he]
    refine (ae_map_iff hmark ((by fun_prop : Measurable fun v : SurfaceInput × MosaicMarks =>
      (v.1,(q,v.2))) hm)).2 ?_
    filter_upwards [hr.2.2 q, hall] with z h1 h2 hz
    have hg := h1.1.2 hz
    have heq := h2 q.1 q.2 hg.1.1 hg.2.1 ⟨mem_iUnion.2 hg.1.2.1,hg.1.2.2⟩
    change k (surfaceInput x z.1) = _ at heq
    change k (surfaceInput x z.1) = R (σ (surfaceInput x z.1,(q,z.2)))
    rw [heq]
    congr 1
    change (_,_) = (localNumber q,(f (surfaceInput x z.1,(q,z.2))).2)
    rw [h1.2 hg]
    rfl
  refine ⟨R,hR,?_⟩
  have hall' := ae_all_iff.2 fun q => Measure.ae_ae_of_ae_prod (hq q)
  filter_upwards [hall'] with v hv
  have hw : ∀ᵐ e ∂P598.chartWeight, (v,e) ∈ G → k v = R (σ (v,e)) := by
    apply P598.weight_ac.ae_le
    exact (Measure.ae_prod_iff_ae_ae ((measurable_prodMk_left : Measurable fun e => (v,e)) hm)).2
      (ae_of_all _ hv)
  have hgood : MeasurableSet {s : LocalSignature | R s = k v} := by
    have h := (measurable_prodMk_left : Measurable fun s : LocalSignature => (v,s))
      (kernel_eq_measurable k R)
    have he : {s : LocalSignature | R s = k v} = {s | k v = R s} :=
      Set.ext fun _ => eq_comm
    rw [he]
    exact h
  rw [signatureKernel, Kernel.map_apply _ signatureOf_measurable]
  refine (ae_map_iff signatureOf_measurable.aemeasurable hgood).2 ?_
  rw [ae_iff]
  change (P598.chartKernel G f v) (signatureOf ⁻¹' {s | R s = k v}ᶜ) = 0
  rw [P598.chartKernel_apply hr.1 hr.2.1 v (signatureOf_measurable hgood.compl)]
  have hzero := ae_iff.1 hw
  convert hzero using 1
  congr 1
  ext e
  change ((v,e) ∈ G ∧ ¬ R (σ (v,e)) = k v) ↔ ¬ ((v,e) ∈ G → k v = R (σ (v,e)))
  rw [not_imp]
  exact and_congr Iff.rfl (not_congr eq_comm)

end

/-- Full conditional kernels coincide whenever the measures of available
signatures overlap. This is on the standard input space, not a disintegration
back into the arbitrary original sample space. -/
theorem fullKernels_of_overlap (hi : FieldInputMeasurable) (hk : L7_20_kernels_actual)
    {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits}
    {Φ : UnitReading} {L : BlockLimits Ω} (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks .free x T (stageReaders Φ T) L) {K : Set ℂ} (hK : IsCompact K)
    (U : Window) {G : Set P598.Marked} {f : P598.Marked → P598.BlockData}
    (hr : P598.IsReading .marks x L K (U : Set ℂ) G f)
    (Q : Measure (FieldInput × FieldInput))
    (h1 : Q.map Prod.fst ≪ fieldInputLaw .marks x)
    (h2 : Q.map Prod.snd ≪ fieldInputLaw .marks x)
    (ho : ∀ᵐ q ∂Q, ∃ η : Measure LocalSignature, η ≠ 0 ∧
      η ≪ signatureKernel G f q.1.1 ∧ η ≪ signatureKernel G f q.2.1) :
    ∀ᵐ q ∂Q, ∀ a, (profileExperiment .marks x T K U).fullKernel a q.1 =
      (profileExperiment .marks x T K U).fullKernel a q.2 := by
  have := (P589.surface_core _ x hx.1).1
  have := P599.companion_markov hi .free x hx.1 .marks (by decide)
  have hs := (P589.surface_core _ x hx.1).2.2.1
  have hφ := (P589.SurfaceInputMeasurable_of .free Ω x hx.1).2
  have he : (fieldInputLaw .marks x).map Prod.fst = x.primary.law.map (surfaceInput x) := by
    rw [P599.fieldInputLaw_eq .marks x hs hφ]
    exact Measure.fst_compProd _ _
  obtain ⟨R,hR,hkR⟩ := reading_kernel hk hΦ hx hK hr
  have hkF : ∀ᵐ v ∂fieldInputLaw .marks x, ∀ᵐ σ ∂signatureKernel G f v.1,
      R σ = P599.profileKernel x .marks T K v.1 := by
    rw [← he] at hkR
    exact ae_of_ae_map measurable_fst.aemeasurable hkR
  have hv := P599.vector_eq .marks x hs hφ T (hx.2.2.1 .marks).2.1 K U
  filter_upwards [ho,
    ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hkF),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hkF),
    ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hv),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hv)] with q hq k1 k2 v1 v2 a
  have ek := equal_of_overlap k1 k2 hq
  have ev := v1.trans ((congrArg P599.unitLaws (Subtype.ext ek)).trans v2.symm)
  exact congrArg (fun z => ((z a) : Measure LocalProfiles)) ev

end CriticalFK.P1432

#print axioms CriticalFK.P1432.fullKernels_of_overlap
