import CriticalFK.P701Defs
import CriticalFK.P704Reduce

/-! P701: the law of full input and profiles reads the law of (embedded input, all profiles) only, so passing to a block
extraction along a subsequence changes neither the inputs nor the conditional profile laws. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- Embedded input and all profiles. -/
def inputProfiles (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) : SurfaceInput × (ReadChart → SurfaceProfiles) :=
  (surfaceInput x ω,fun g => surfaceProfiles g x T ω)

theorem inputProfiles_aem {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {T : CostUnits}
    (hl : HasSurfaceLimits x T) : AEMeasurable (inputProfiles x T) x.primary.law :=
  (P589.SurfaceInputMeasurable_of κ Ω x hx).2.prodMk (Measurable.of_eval fun g => (hl g).2.1).aemeasurable

def inputKernel [IsMarkovKernel fieldCompanionKernel] : Kernel (SurfaceInput × (ReadChart → SurfaceProfiles)) S10.WallSample :=
  (P705.paintedKernel .marks).comap (fun v => v.1.2.1.1) (by fun_prop)

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel inputKernel := by unfold inputKernel; infer_instance

theorem joint_eq [IsMarkovKernel fieldCompanionKernel] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {T : CostUnits} (hl : HasSurfaceLimits x T) :
    (surfaceLaw .marks x).map (fun s => (inputProfiles x T s.1,s.2)) =
      (x.primary.law.map (inputProfiles x T)) ⊗ₘ inputKernel := by
  have hv := inputProfiles_aem hx hl
  have hprob := (P589.surface_core κ x hx).1
  have ht := (P589.surface_core κ x hx).2.2.1
  let M : Kernel Ω S10.WallSample := (P705.paintedKernel .marks).comap x.sphere ht
  have hs : surfaceLaw .marks x = x.primary.law ⊗ₘ M := P705.surfaceLaw_painted .marks x ht
  have q : Measure.QuasiMeasurePreserving (Prod.fst : Ω × S10.WallSample → Ω) (x.primary.law ⊗ₘ M) x.primary.law :=
    ⟨measurable_fst, (Measure.fst_compProd _ M).le.absolutelyContinuous⟩
  have hw : AEMeasurable (fun s : Ω × S10.WallSample => (inputProfiles x T s.1,s.2)) (x.primary.law ⊗ₘ M) :=
    (hv.comp_quasiMeasurePreserving q).prodMk measurable_snd.aemeasurable
  rw [hs]
  have e1 : (fun s : Ω × S10.WallSample => (inputProfiles x T s.1,s.2)) =ᵐ[x.primary.law ⊗ₘ M]
      fun s => (hv.mk _ s.1,s.2) := (q.ae hv.ae_eq_mk).mono fun s h => by simp only [h]
  have hmk : Measurable fun s : Ω × S10.WallSample => (hv.mk _ s.1,s.2) :=
    (hv.measurable_mk.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_congr e1, Measure.map_congr hv.ae_eq_mk]
  ext A hA
  rw [Measure.map_apply hmk hA, Measure.compProd_apply (hmk hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hv.measurable_mk]
  refine lintegral_congr_ae (hv.ae_eq_mk.mono fun ω h => ?_)
  have : inputKernel (hv.mk _ ω) = M ω := by rw [← h]; rfl
  simp only [this]
  rfl

end

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem joint_congr [IsMarkovKernel fieldCompanionKernel] {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
    {x' : RawSurfaceData Ω'} (hx : IsSurface κ x) (hx' : IsSurface κ' x') {T T' : CostUnits}
    (hl : HasSurfaceLimits x T) (hl' : HasSurfaceLimits x' T')
    (e : x'.primary.law.map (inputProfiles x' T') = x.primary.law.map (inputProfiles x T))
    {Z : Type*} [MeasurableSpace Z] {G : SurfaceProfiles → Z} (hG : Measurable G) :
    (surfaceLaw .marks x').map (fun s => (fieldInput x' s,G (surfaceProfiles .marks x' T' s.1))) =
      (surfaceLaw .marks x).map (fun s => (fieldInput x s,G (surfaceProfiles .marks x T s.1))) := by
  have hR : Measurable fun p : (SurfaceInput × (ReadChart → SurfaceProfiles)) × S10.WallSample =>
      (((p.1.1,p.2),G (p.1.2 .marks)) : FieldInput × Z) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk (hG.comp ((measurable_pi_apply _).comp measurable_fst.snd))
  have aem : ∀ {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (_ : IsSurface κ x) {T : CostUnits}
      (_ : HasSurfaceLimits x T), AEMeasurable (fun s : Ω × S10.WallSample => (inputProfiles x T s.1,s.2))
        (surfaceLaw .marks x) := by
    intro Ω _ κ x hx T hl
    have ht := (P589.surface_core κ x hx).2.2.1
    have hprob := (P589.surface_core κ x hx).1
    let M : Kernel Ω S10.WallSample := (P705.paintedKernel .marks).comap x.sphere ht
    have hs : surfaceLaw .marks x = x.primary.law ⊗ₘ M := P705.surfaceLaw_painted .marks x ht
    rw [hs]
    exact ((inputProfiles_aem hx hl).comp_quasiMeasurePreserving
      ⟨measurable_fst, (Measure.fst_compProd _ M).le.absolutelyContinuous⟩).prodMk measurable_snd.aemeasurable
  have h1 := AEMeasurable.map_map_of_aemeasurable hR.aemeasurable (aem hx hl)
  have h2 := AEMeasurable.map_map_of_aemeasurable hR.aemeasurable (aem hx' hl')
  rw [joint_eq hx hl] at h1
  rw [joint_eq hx' hl', e, h1] at h2
  exact h2.symm

/-- The conditional law given the full input is the same function on both sides. -/
theorem condDistrib_eq {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : X → W} {f' : Y → W} {z : X → Z} {z' : Y → Z}
    (e : ν.map (fun s => (f' s,z' s)) = μ.map (fun s => (f s,z s))) : condDistrib z' f' ν = condDistrib z f μ := by
  simp only [condDistrib, e]

end Two

end CriticalFK.P701
