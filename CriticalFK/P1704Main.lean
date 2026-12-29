import CriticalFK.P1704Stage
import CriticalFK.P1637Plan

/-! P1704: **the three finite marks**, `P1637.Gap7`. The marks of the sphere and of all finite maps are drawn again, from the same
three uniform variables; then the finite marks converge to those of the sphere almost surely. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01 P1637

variable {Ω : Type} [MeasurableSpace Ω]

theorem newPart_aemeasurable (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
    {E : Ω → EmbeddedPart} (hE : AEMeasurable E μ)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2) :
    AEMeasurable (fun s : Ω × (Fin 3 → ℝ) => newPart T (E s.1) s.2) (μ.prod cube) := by
  have h : Measurable fun s : Ω × (Fin 3 → ℝ) => newPart T (hE.mk E s.1) s.2 :=
    join_measurable.comp ((hE.measurable_mk.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i =>
      points_measurable hT (area_measurable.comp hE.measurable_mk) (fun ω => area_prob _) i))
  exact ⟨_,h,(Measure.quasiMeasurePreserving_fst.ae hE.ae_eq_mk).mono fun s hs => congrArg (newPart T · s.2) hs⟩

/-- **`P1637.Gap7`**, from the convergence of the mosaics for every primary extraction. -/
theorem Gap7_of (hM : I01.MosaicLimitsExist) : CriticalFK.P1637.Gap7 := by
  intro Ω _ _ x hx
  have hb : Bare x := hx.toBare
  have hp : IsProbabilityMeasure x.primary.law := hb.primary.2.2.1.1
  have hf : ∀ j, Measurable (x.primary.finite j) := fun j => (hb.primary.2.1 j).2.1
  have hc := hx.charts
  have hμ : Measurable fun ω => ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) :=
    P49.state_area_measurable.comp (by have := hb.sphere; fun_prop : Measurable fun ω => (x.sphere ω).1.1.1)
  obtain ⟨T,hT,hl,hlim⟩ := transport x.primary.law hμ fun ω => (x.sphere ω).1.1.1.2.2
  let ν := x.primary.law.prod cube
  have hfst : MeasurePreserving Prod.fst ν x.primary.law := measurePreserving_fst
  have hsph : Measurable (fresh x T).sphere := by
    have h1 : Measurable fun (s : Ω × (Fin 3 → ℝ)) (i : Fin 3) => T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i) :=
      measurable_pi_iff.2 fun i => points_measurable hT hμ (fun ω => (x.sphere ω).1.1.1.2.2) i
    have h2 : Measurable fun s : Ω × (Fin 3 → ℝ) => x.sphere s.1 := hb.sphere.comp measurable_fst
    exact (h2.fst.fst.prodMk h1).prodMk h2.snd
  -- primary extraction
  have hpull := (P599.pull_primary x.primary hfst hb.past hb.sources ⟨hb.primary,hM _ _ hb.primary⟩).1
  have hprim : IsPrimaryExtraction (fresh x T).primary := primary_remarked hpull fun j =>
    ⟨finite_measurable hT hf hc j,finite_law hT hl hf hc j (hb.primary.2.1 j).2.2⟩
  -- laws
  have hn := P538.neutralPast_measurable x hb.primary
  have hE := embedded_aemeasurable hb
  have hφ : Measurable fun v : S12.PrimaryInput × (ℕ → PalmSample) => (v.1,fun j => forgetMarks (v.2 j)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  have hfree : FreeMarksGiven x.primary.law (neutralPast x) (embeddedPart x) := fun C A B hC hA hB =>
    hb.marks ((fun v : S12.PrimaryInput × (ℕ → PalmSample) => (v.1,fun j => forgetMarks (v.2 j))) ⁻¹' C) A B (hφ hC) hA hB
  have hlaw : ν.map (fun s => (neutralPast (fresh x T) s,embeddedPart (fresh x T) s)) =
      x.primary.law.map fun ω => (neutralPast x ω,embeddedPart x ω) := law_new x.primary.law hn hE hT hl hfree
  have hpair : AEMeasurable (fun ω => (neutralPast x ω,embeddedPart x ω)) x.primary.law := hn.aemeasurable.prodMk hE
  have hpair' : AEMeasurable (fun s => (neutralPast (fresh x T) s,embeddedPart (fresh x T) s)) ν :=
    (hn.comp measurable_fst).aemeasurable.prodMk (newPart_aemeasurable x.primary.law hE hT)
  have hinput : ν.map (surfaceInput (fresh x T)) = x.primary.law.map (surfaceInput x) := by
    have hg : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => (v.1.1,v.2) :=
      measurable_fst.fst.prodMk measurable_snd
    have h1 := congrArg (Measure.map fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => (v.1.1,v.2)) hlaw
    rwa [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair', AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair] at h1
  have hsh : ν.map (fun s => ((fresh x T).sphere s,(fresh x T).height s)) = x.primary.law.map fun ω => (x.sphere ω,x.height ω) := by
    have hg : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => v.2.1 := measurable_snd.fst
    have h1 := congrArg (Measure.map fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => v.2.1) hlaw
    rwa [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair', AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair] at h1
  have hneutral : IsNeutralEmbedding (fresh x T) := by
    obtain ⟨q,hq,h1⟩ := hb.neutral
    refine ⟨q,hq,hlaw.trans (h1.trans ?_)⟩
    have h2 : ν.map (neutralPast (fresh x T)) = x.primary.law.map (neutralPast x) := P599.map_pull hfst hn.aemeasurable
    exact congrArg (fun κ : Measure _ => κ ⊗ₘ q.comap Prod.fst measurable_fst) h2.symm
  -- the marks converge
  have hconv : ∀ᵐ s ∂ν, ∀ i : Fin 3, Tendsto (fun j => T (placed x.primary j s.1) (s.2 i)) atTop
      (𝓝 (T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i))) := by
    refine ae_all_iff.2 fun i => ?_
    have hms : MeasurableSet {s : Ω × (Fin 3 → ℝ) | Tendsto (fun j => T (placed x.primary j s.1) (s.2 i)) atTop
        (𝓝 (T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i)))} :=
      measurableSet_tendsto_fun (fun j => points_measurable hT (placed_measurable hf hc j) (placed_prob _ j) i)
        (points_measurable hT hμ (fun ω => (x.sphere ω).1.1.1.2.2) i)
    refine (Measure.ae_prod_iff_ae_ae hms).2 ?_
    filter_upwards [hlim, hb.spatial] with ω h1 h2
    exact (measurePreserving_eval (fun _ : Fin 3 => unif) i).quasiMeasurePreserving.ae (h1 _ (placed_prob _ · ω) h2.area)
  have hinj : ∀ᵐ s ∂ν, ∀ j, Function.Injective (points x.primary T j s) := by
    refine ae_all_iff.2 fun j => ?_
    refine (Measure.ae_prod_iff_ae_ae (points_meas hT hf hc j injective_measurable)).2 ?_
    exact Eventually.of_forall fun ω => (stage_law hT hl j ω).2
  have hspatial : ∀ᵐ s ∂ν, (fresh x T).SpatialComparison s := by
    filter_upwards [hconv, hinj, hfst.quasiMeasurePreserving.ae hb.spatial, hfst.quasiMeasurePreserving.ae hx.positive,
      hfst.quasiMeasurePreserving.ae (flag_false hb)] with s h1 h2 h3 h4 h6
    refine spatial_of h3 h6 h4 fun i => (h1 i).congr fun j => ?_
    have h5 : (newMarks (x.primary.finite j s.1) (points x.primary T j s)).val i =
        (x.primary.placement s.1 j).symm (T (placed x.primary j s.1) (s.2 i)) := by
      rw [newMarks_val _ (h2 j) i]
      unfold points
      rw [coordinate_eq, Homeomorph.symm_apply_apply]
    exact ((congrArg (x.primary.placement s.1 j) h5).trans ((x.primary.placement s.1 j).apply_symm_apply _)).symm
  refine ⟨Ω × (Fin 3 → ℝ),inferInstance,inferInstance,fresh x T,⟨rfl,hinput⟩,
    ⟨⟨⟨hprim,hM _ _ hprim⟩,hsph,hb.height.comp measurable_fst,?_,?_,hspatial⟩,charts_measurable hT hf hc,hneutral,
      K15.explored_congr hinput hb.explored⟩,fun a => ?_,
    hb.sources.comp measurable_fst⟩
  · exact hsh.le.absolutelyContinuous.trans hb.small
  · exact hb.large.trans hsh.symm.le.absolutelyContinuous
  · have h1 := hb.past a
    rw [primaryPast, ← measurable_iff_comap_le] at h1
    exact measurable_iff_comap_le.1 (h1.comp measurable_fst)

end CriticalFK.P1704
#print axioms CriticalFK.P1704.Gap7_of
