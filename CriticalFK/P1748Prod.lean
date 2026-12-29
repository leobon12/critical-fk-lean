import CriticalFK.P1748Read
import CriticalFK.P1603

/-! P1748: products over disjoint trial annuli for a surface of random size, given the two fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1748
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705 CriticalFK.P546

/-- A product rule for each rectangle, almost everywhere, holds almost everywhere for all rectangles. -/
theorem uniform_rect {E S Y ι : Type} [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace Y] [Fintype ι]
    [MeasurableSpace.CountablyGenerated (ι → Y)] {μ : Measure E} [IsFiniteMeasure μ] (m : Kernel E S) [IsMarkovKernel m]
    {J : ι → S → Y} (hJ : ∀ i, Measurable (J i))
    (h : ∀ D : ι → Set Y, (∀ i, MeasurableSet (D i)) →
      ∀ᵐ a ∂μ, m a {v | ∀ i, J i v ∈ D i} = ∏ i, m a {v | J i v ∈ D i}) :
    ∀ᵐ a ∂μ, ∀ D : ι → Set Y, (∀ i, MeasurableSet (D i)) →
      m a {v | ∀ i, J i v ∈ D i} = ∏ i, m a {v | J i v ∈ D i} := by
  have hJm : Measurable fun (v : S) (i : ι) => J i v := measurable_pi_iff.2 hJ
  have i1 : IsMarkovKernel (m.map fun v i => J i v) := Kernel.IsMarkovKernel.map _ hJm
  have i2 : ∀ i, IsMarkovKernel (m.map (J i)) := fun i => Kernel.IsMarkovKernel.map _ (hJ i)
  have r1 : ∀ a (D : ι → Set Y), (∀ i, MeasurableSet (D i)) →
      m.map (fun v i => J i v) a (univ.pi D) = m a {v | ∀ i, J i v ∈ D i} := fun a D hD => by
    rw [Kernel.map_apply' _ hJm _ (.univ_pi hD)]
    congr 1; ext v; simp
  have r2 : ∀ a (D : ι → Set Y), (∀ i, MeasurableSet (D i)) →
      F08.piKernel (fun i => m.map (J i)) a (univ.pi D) = ∏ i, m a {v | J i v ∈ D i} := fun a D hD => by
    rw [F08.piKernel_apply, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => Kernel.map_apply' _ (hJ i) _ (hD i)
  have key : (m.map fun v i => J i v) =ᵐ[μ] F08.piKernel fun i => m.map (J i) := by
    refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod fun {s t} hs ht => ?_)
    let ν (k : Kernel E (ι → Y)) : Measure (ι → Y) := (μ.restrict s).bind k
    have hν : ∀ (k : Kernel E (ι → Y)) [IsMarkovKernel k] (t : Set (ι → Y)), MeasurableSet t →
        (μ ⊗ₘ k) (s ×ˢ t) = ν k t := fun k _ t ht => by
      rw [Measure.compProd_apply_prod hs ht, Measure.bind_apply ht k.aemeasurable]
    rw [hν _ t ht, hν _ t ht]
    have e : ν (m.map fun v i => J i v) = ν (F08.piKernel fun i => m.map (J i)) := by
      have hf : IsFiniteMeasure (ν (m.map fun v i => J i v)) := ⟨by
        rw [Measure.bind_apply .univ (Kernel.aemeasurable _)]; simp⟩
      refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
      · rintro _ ⟨D, hD, rfl⟩
        have hD' : ∀ i, MeasurableSet (D i) := fun i => hD i (mem_univ i)
        rw [Measure.bind_apply (.univ_pi hD') (Kernel.aemeasurable _), Measure.bind_apply (.univ_pi hD') (Kernel.aemeasurable _)]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [h D hD'] with a ha
        rw [r1 a D hD', r2 a D hD', ha]
      · rw [Measure.bind_apply .univ (Kernel.aemeasurable _), Measure.bind_apply .univ (Kernel.aemeasurable _)]
        simp
    rw [e]
  filter_upwards [key] with a ha D hD
  rw [← r1 a D hD, ← r2 a D hD, ha]

/-- All tests of the shells in C. -/
def cores (C : Finset GridCode) : Set ℂ := ⋃ c ∈ C, core c

theorem cores_compact (C : Finset GridCode) : IsCompact (cores C) := C.isCompact_biUnion fun c _ => core_compact c

theorem coreRead_cores (ξ : ℝ) {C : Finset GridCode} {c : GridCode} (hc : c ∈ C) (p : PassageProfiles) :
    coreRead ξ c (readTests (cores C) p) = coreRead ξ c p :=
  passRead_restrict _ _ _ (subset_biUnion_of_mem (u := fun c => core c) hc) _ _

theorem coreRead_core (ξ : ℝ) (c : GridCode) (v : SurfaceProfiles) :
    coreRead ξ c (firstPassage (restrictProfiles (core c) v)) = coreRead ξ c (firstPassage v) :=
  passRead_restrict _ _ _ subset_rfl _ (firstPassage v)

/-- Section 7 as it is used here: products for disjoint compact sets, given the embedded input. -/
def CompactProducts : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) [IsFiniteMeasure x.primary.law] (T : CostUnits),
    IsSurface .free x → T.Positive → HasSurfaceLimits x T → ∀ (n : ℕ) (K : Fin n → Set ℂ), (∀ i, IsCompact (K i)) →
    (Pairwise fun i l => Disjoint (K i) (K l)) → ∀ D : Fin n → Set SurfaceProfiles, (∀ i, MeasurableSet (D i)) →
      ∀ᵐ a ∂x.primary.law.map (surfaceInput x),
        P1603.profileKernel .marks x T a {v | ∀ i, restrictProfiles (K i) v ∈ D i} =
          ∏ i, P1603.profileKernel .marks x T a {v | restrictProfiles (K i) v ∈ D i}

variable {Ω : Type} [MeasurableSpace Ω]

theorem cores_reads (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive) (hl : HasSurfaceLimits y T)
    [IsFiniteMeasure (surfaceLaw .marks y)] (C : Finset GridCode) : ReadsKernel y T (readTests (cores C))
      (fun s => restrictProfiles (cores C) (surfaceProfiles .marks y T s.1)) :=
  readsKernel_of hK h87 hy hs hT hl (cores_compact C) measurable_id rfl rfl

/-- At almost every sample the kernel given the fields has the product rule for all events of the shells in C. -/
theorem surface_products (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) (hP : CompactProducts)
    {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive) (hl : HasSurfaceLimits y T)
    [IsFiniteMeasure (surfaceLaw .marks y)] (ξ : ℝ) {C : Finset GridCode}
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (trialAnnulus c) (trialAnnulus c')) :
    ∀ᵐ s ∂surfaceLaw .marks y, ∀ D : GridCode → Set PassageProfiles, (∀ c, MeasurableSet (D c)) →
      readKernel y T (readTests (cores C)) (surfaceFields y s) {p | ∀ c ∈ C, coreRead ξ c p ∈ D c} =
        ∏ c ∈ C, readKernel y T (readTests (cores C)) (surfaceFields y s) {p | coreRead ξ c p ∈ D c} := by
  have hF := P589.FieldInputMeasurable_of hK
  have := (P589.SurfaceInputMeasurable_of .free Ω y hy).1
  obtain ⟨_, hfst, hin, -⟩ := hF .free Ω y hy .marks marks_ne
  have hX := (P589.SurfaceInputMeasurable_of .free Ω y hy).2
  have hV : Measurable (surfaceProfiles .marks y T) := (hl .marks).2.1
  have hR := P1603.restrict_measurable (cores C)
  let e := C.equivFin
  let K : Fin C.card → Set ℂ := fun i => core (e.symm i)
  have hdK : Pairwise fun i l => Disjoint (K i) (K l) := fun i l hil =>
    (hd _ (e.symm i).2 _ (e.symm l).2 fun h => hil (e.symm.injective (Subtype.ext h))).mono (core_sub _) (core_sub _)
  have h0 := uniform_rect (P1603.profileKernel .marks y T) (J := fun i => restrictProfiles (K i))
    (fun i => P1603.restrict_measurable _) (hP Ω y T hy hT hl _ K (fun i => core_compact _) hdK)
  have h1 := ae_of_ae_map hX h0
  have h2 : ∀ᵐ s ∂surfaceLaw .marks y, _ := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [show (surfaceLaw .marks y).map Prod.fst = _ from hfst]; exact h1)
  have h3 := ae_of_ae_map hin (cores_reads hK h87 hy hs hT hl C).2
  have h4 := P704.given_fieldInput hF hy (g := .marks) marks_ne (hR.comp hV)
  have h5 := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [show (surfaceLaw .marks y).map Prod.fst = _ from hfst]; exact ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hR))
  filter_upwards [h2, h3, h4, h5] with s g2 g3 g4 g5 D hD
  set m := P1603.profileKernel .marks y T (surfaceInput y s.1) with hm
  -- the kernel given the fields is the image of m
  have hk : readKernel y T (readTests (cores C)) (surfaceFields y s) = m.map (firstPassage ∘ restrictProfiles (cores C)) := by
    refine g3.symm.trans ?_
    rw [← Measure.map_map firstPassage_measurable hR]
    refine congrArg (Measure.map firstPassage) (g4.trans (g5.trans ?_))
    rw [Kernel.map_apply _ hR]
  have hfR := firstPassage_measurable.comp hR
  have hD' : ∀ c, MeasurableSet {p | coreRead ξ c p ∈ D c} := fun c => coreRead_measurable ξ c (hD c)
  have hA : MeasurableSet {p | ∀ c ∈ C, coreRead ξ c p ∈ D c} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter C fun c _ => hD' c
  have hc : ∀ c ∈ C, ∀ v : SurfaceProfiles, coreRead ξ c ((firstPassage ∘ restrictProfiles (cores C)) v) =
      coreRead ξ c (firstPassage (restrictProfiles (core c) v)) := fun c hc v =>
    (coreRead_cores ξ hc (firstPassage v)).trans (coreRead_core ξ c v).symm
  have hr := g2 (fun i => {v | coreRead ξ (e.symm i) (firstPassage v) ∈ D (e.symm i)})
    fun i => (coreRead_measurable ξ _).comp firstPassage_measurable (hD _)
  rw [hk, Measure.map_apply hfR hA]
  calc _ = m {v | ∀ i, restrictProfiles (K i) v ∈ {v | coreRead ξ (e.symm i) (firstPassage v) ∈ D (e.symm i)}} := by
        congr 1; ext v
        refine ⟨fun H i => ?_, fun H c hcC => ?_⟩
        · have := H (e.symm i) (e.symm i).2
          rwa [hc _ (e.symm i).2] at this
        · have := H (e ⟨c, hcC⟩)
          rw [hc c hcC]
          simpa [K] using this
    _ = _ := hr
    _ = _ := by
        rw [← Finset.prod_coe_sort C, ← e.symm.prod_comp]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Measure.map_apply hfR (hD' _)]
        congr 1; ext v
        change _ ↔ coreRead ξ _ _ ∈ D _
        rw [hc _ (e.symm i).2]
        rfl

end CriticalFK.P1748
