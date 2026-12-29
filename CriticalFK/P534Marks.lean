import CriticalFK.P534Charts
import CriticalFK.P1704Main
import CriticalFK.P1833Producer

/-! P534: **the three finite marks for exact sizes** (after `P1704.Gap7_of`): an extraction of exact sizes with all its clauses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01 P1637 P1704

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ}

/-- The marks of an extraction of exact sizes are free area points (after `P1833.free_of_bare`). -/
theorem unit_free {x : RawSurfaceData Ω} (hx : UnitBare n x) : FreeMarks (x.primary.law.map (surfaceInput x)) := by
  have hp : IsProbabilityMeasure x.primary.law := unit_prob hx
  have hn : Measurable fun ω => (x.primary.limit ω).tree := (unit_past hx).fst
  exact P1833.freeMarks_of_given hn (unit_embedded hx) fun C A B hC hA hB => hx.marks (Prod.fst ⁻¹' C) A B (measurable_fst hC) hA hB

theorem unit_flag {x : RawSurfaceData Ω} (hx : UnitBare n x) : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false := by
  have hs : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  exact ae_of_ae_map hx.sphere.aemeasurable (hx.small.ae_le (ae_restrict_mem hs))

theorem unit_remarked {p : PrimaryData Ω} {m : (j : ℕ) → (ω : Ω) → Marks (p.finite j ω)} (h : IsUnitPrimaryExtraction n p)
    (hm : ∀ j, Measurable ((remarked p m).finite j) ∧ p.law.map ((remarked p m).finite j) = exactPalmLaw (n j) (p.scale j)) :
    IsUnitPrimaryExtraction n (remarked p m) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨h0,h1,hm,h3,h4,h5,joint_remarked h6,cells_remarked h7,labels_remarked h8,exploration_remarked h9,h10,
    requests_remarked h11,cauchy_remarked h12⟩

theorem sum_zero_measurable (g : PalmSample → ℝ≥0∞) (hg : Measurable g) (k : ℕ) :
    Measurable fun z : PalmSample => if z.1 = k then g z else 0 := by
  have hk : MeasurableSet {z : PalmSample | z.1 = k} := P191.measurable_sigma_out _ (fun _ => measurable_const) (measurableSet_singleton k)
  exact Measurable.ite hk hg measurable_const

theorem source_split {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ z, (if z.1 = k then g z else 0) ∂palmSource = ∫⁻ z, g z ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) := by
  rw [palmSource, lintegral_sum_measure, tsum_eq_single k]
  · refine lintegral_congr_ae ?_
    have hk : MeasurableSet {z : PalmSample | z.1 = k} := P191.measurable_sigma_out _ (fun _ => measurable_const) (measurableSet_singleton k)
    refine (ae_map_iff (P191.measurable_sigma_in k).aemeasurable (measurableSet_eq_fun (sum_zero_measurable g hg k) hg)).2 (ae_of_all _ fun z => ?_)
    simp
  · intro j hj
    rw [lintegral_map (sum_zero_measurable g hg k) (P191.measurable_sigma_in j)]
    simp [hj]

/-- **The marks of a finite map of exact size may be drawn again.** -/
theorem exact_redraw (k : ℕ) (P : ℝ) {g : PalmSample → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, meanMarks g z ∂exactPalmLaw k P = ∫⁻ z, g z ∂exactPalmLaw k P := by
  have hw := P505.palmWeight_measurable P
  have h : (palmWeight P) * meanMarks g = meanMarks (palmWeight P * g) := by
    funext z
    have h1 : Measurable fun m : Marks z => g (remark z m) :=
      hg.comp ((embed_measurable z.1 z.2.1.1.1 z.2.2).comp (measurable_id.prodMk measurable_const))
    exact (lintegral_const_mul (palmWeight P z) h1).symm
  have h2 : (fun z : PalmSample => if z.1 = k then meanMarks (palmWeight P * g) z else 0) =
      meanMarks fun z => if z.1 = k then (palmWeight P * g) z else 0 := by
    funext z
    by_cases hz : z.1 = k
    · simp only [hz, ite_true, meanMarks]
      exact lintegral_congr fun m => by rw [ite_eq_left (show (remark z m).1 = k from hz)]
    · simp only [hz, ite_false, meanMarks]
      refine Eq.trans (lintegral_zero (μ := ST1.markMeasure (mapOf z).val)).symm ?_
      exact lintegral_congr fun m => by rw [ite_eq_right (show ¬ (remark z m).1 = k from hz)]
  have hwg : Measurable (palmWeight P * g) := hw.mul hg
  unfold exactPalmLaw S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_withDensity_eq_lintegral_mul _ hw (meanMarks_measurable hg), h, ← source_split hwg, ← source_split (meanMarks_measurable hwg), h2,
    source_redraw (sum_zero_measurable _ hwg k)]

section laws
variable {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
  (hf : ∀ j, Measurable (x.primary.finite j)) (hc : HasMeasurableCharts x.primary)
include hT hf hc hl

theorem unit_finite_law [SFinite x.primary.law] {P : ℝ} {k : ℕ} (j : ℕ) (h : x.primary.law.map (x.primary.finite j) = exactPalmLaw k P) :
    (x.primary.law.prod cube).map ((fresh x T).primary.finite j) = exactPalmLaw k P := by
  have hm := finite_measurable hT hf hc j
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgm : Measurable fun s => g ((fresh x T).primary.finite j s) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod _ hgm.aemeasurable, ← exact_redraw k P hg, ← h,
    lintegral_map (meanMarks_measurable hg) (hf j)]
  refine lintegral_congr fun ω => ?_
  unfold meanMarks
  rw [← (stage_law hT hl j ω).1]
  have h1 : Measurable fun m : Marks (x.primary.finite j ω) => g (remark (x.primary.finite j ω) m) :=
    hg.comp ((embed_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  have h2 : Measurable fun u : Fin 3 → ℝ => newMarks (x.primary.finite j ω) (points x.primary T j (ω,u)) :=
    (newAt_measurable _).comp (measurable_const.prodMk ((points_meas hT hf hc j).comp measurable_prodMk_left))
  exact (lintegral_map h1 h2).symm

end laws

/-- **An extraction of exact sizes.** -/
theorem unit_marks [StandardBorelSpace Ω] (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {x : RawSurfaceData Ω} (hx : UnitCharted n x) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'), IsUnitChartExtraction n y ∧
      (∀ a, primaryPast y.primary a ≤ ‹MeasurableSpace Ω'›) ∧ (Measurable fun ω => (y.primary.limit ω).sources) ∧
      (∀ᵐ ω ∂y.primary.law, P1456.Conserves (y.primary.limit ω).tree) ∧ ∀ g, Freed meanMarks n x g → Freed id n y g := by
  have hb : UnitBare n x := hx.toUnitBare
  have hp : IsProbabilityMeasure x.primary.law := hb.primary.2.2.2.1.1
  have hf : ∀ j, Measurable (x.primary.finite j) := fun j => (hb.primary.2.2.1 j).1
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
  have hpull := unit_pull x.primary hfst hb.past hb.sources hb.primary
  have hprim : IsUnitPrimaryExtraction n (fresh x T).primary := unit_remarked hpull fun j =>
    ⟨finite_measurable hT hf hc j,unit_finite_law hT hl hf hc j (hb.primary.2.2.1 j).2⟩
  -- laws
  have hn := unit_past hb
  have hE := unit_embedded hb
  have hφ : Measurable fun v : S12.PrimaryInput × (ℕ → PalmSample) => (v.1,fun j => forgetMarks (v.2 j)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  have hfree : FreeMarksGiven x.primary.law (neutralPast x) (embeddedPart x) := fun C A B hC hA hB =>
    hb.marks ((fun v : S12.PrimaryInput × (ℕ → PalmSample) => (v.1,fun j => forgetMarks (v.2 j))) ⁻¹' C) A B (hφ hC) hA hB
  have hlaw : ν.map (fun s => (neutralPast (fresh x T) s,embeddedPart (fresh x T) s)) =
      x.primary.law.map fun ω => (neutralPast x ω,embeddedPart x ω) := law_new x.primary.law hn hE hT hl hfree
  have hpair : AEMeasurable (fun ω => (neutralPast x ω,embeddedPart x ω)) x.primary.law := hn.aemeasurable.prodMk hE
  have hpair' : AEMeasurable (fun s => (neutralPast (fresh x T) s,embeddedPart (fresh x T) s)) ν :=
    (hn.comp measurable_fst).aemeasurable.prodMk (newPart_aemeasurable x.primary.law hE hT)
  have hsh : ν.map (fresh x T).sphere = x.primary.law.map x.sphere := by
    have hg : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => v.2.1.1 := measurable_snd.fst.fst
    have h1 := congrArg (Measure.map fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => v.2.1.1) hlaw
    rwa [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair', AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpair] at h1
  have hinput : ν.map (surfaceInput (fresh x T)) = x.primary.law.map (surfaceInput x) := by
    have hg : Measurable fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => (v.1.1,v.2) :=
      measurable_fst.fst.prodMk measurable_snd
    have h1 := congrArg (Measure.map fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => (v.1.1,v.2)) hlaw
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
      hfst.quasiMeasurePreserving.ae (unit_flag hb)] with s h1 h2 h3 h4 h6
    refine spatial_of h3 h6 h4 fun i => (h1 i).congr fun j => ?_
    have h5 : (newMarks (x.primary.finite j s.1) (points x.primary T j s)).val i =
        (x.primary.placement s.1 j).symm (T (placed x.primary j s.1) (s.2 i)) := by
      rw [newMarks_val _ (h2 j) i]
      unfold points
      rw [coordinate_eq, Homeomorph.symm_apply_apply]
    exact ((congrArg (x.primary.placement s.1 j) h5).trans ((x.primary.placement s.1 j).apply_symm_apply _)).symm
  have hwhole : ∀ᵐ s ∂ν, P1456.Conserves ((fresh x T).primary.limit s).tree := hfst.quasiMeasurePreserving.ae hb.whole
  refine ⟨Ω × (Fin 3 → ℝ),inferInstance,inferInstance,fresh x T,⟨hprim,unit_mosaics h1 h3 hprim hwhole,hsph,hb.height.comp measurable_fst,
    hfst.quasiMeasurePreserving.ae hb.flat,?_,?_,hspatial,charts_measurable hT hf hc,hneutral,
    K15.explored_congr (C := UnitClause) hinput ⟨hb.explored,unit_free hb⟩⟩,fun a => ?_,hb.sources.comp measurable_fst,hwhole,
    fun g hg => freed_fresh hT hl hf hc hsph hsh hg⟩
  · exact hsh.le.absolutelyContinuous.trans hb.small
  · exact hb.large.trans hsh.symm.le.absolutelyContinuous
  · have h1 := hb.past a
    rw [primaryPast, ← measurable_iff_comap_le] at h1
    exact measurable_iff_comap_le.1 (h1.comp measurable_fst)

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_marks
