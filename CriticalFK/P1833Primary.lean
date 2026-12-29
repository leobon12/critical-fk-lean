import CriticalFK.P1833Mosaic
import CriticalFK.P1704Stage

/-! P1833: a primary extraction read on Ω × [0,1]³, with new marks of the finite maps, is a primary extraction; for random and for exact sizes.
On a product no measurability of the birth past is needed: a cylinder has the outer measure of its base. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704

variable {Ω : Type} [MeasurableSpace Ω]

/-- p on Ω × [0,1]³. -/
def up (p : PrimaryData Ω) : PrimaryData (Ω × (Fin 3 → ℝ)) := P599.pullData p (p.law.prod cube) Prod.fst

/-- All clauses of an extraction without the law of the finite maps. -/
def Core {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  S12.D7_1 (primaryExperiment p) ∧ S12.L7_2_encoding_repaired (primaryExperiment p) ∧ S12.L7_2_mesh_exact (primaryExperiment p) ∧
  S12.L7_2_joint_repaired (primaryExperiment p) ∧ PrimaryCellComparison p ∧ PrimaryLabels p ∧
  ExplorationMesh p ∧ PrimaryCellsFill p ∧ PrimaryRequests p ∧ PrimaryObservationCauchy p

theorem cylinder (μ : Measure Ω) [SFinite μ] (S : Set Ω) : (μ.prod cube) (Prod.fst ⁻¹' S) = μ S := by
  rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]

theorem up_D7_1 (p : PrimaryData Ω) (h : S12.D7_1 (primaryExperiment p)) : S12.D7_1 (primaryExperiment (up p)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hp : IsProbabilityMeasure p.law := h1
  have hae : Measure.QuasiMeasurePreserving Prod.fst (p.law.prod cube) p.law := Measure.quasiMeasurePreserving_fst
  refine ⟨inferInstanceAs (IsProbabilityMeasure (p.law.prod cube)),h2.comp measurable_fst,hae.ae h3,
    fun _ _ => ⟨h2.comp measurable_fst,rfl⟩,hae.ae h5,?_⟩
  intro a A hA hf B hB
  obtain ⟨V,hV,rfl⟩ := hA
  have h7 := h6 a (P599.pastRead p a ⁻¹' V) ⟨V,hV,rfl⟩ (fun ω hω => hf (ω,0) hω) B hB
  exact (cylinder p.law _).trans (h7.trans (congrArg (· * volume (B ∩ Ioo 0 1)) (cylinder p.law _).symm))

theorem up_core (p : PrimaryData Ω) (h : Core p) : Core (up p) := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  have hp : IsProbabilityMeasure p.law := h3.1
  have hψ : MeasurePreserving Prod.fst (p.law.prod cube) p.law := measurePreserving_fst
  have ha := hψ.quasiMeasurePreserving
  have h7' : PrimaryCellComparison (up p) := by
    unfold PrimaryCellComparison up
    simp only [P599.cell_pull]
    exact ha.ae h7
  refine ⟨up_D7_1 p h3,⟨ha.ae h4.1,?_⟩,ha.ae h5,P599.pull_joint p hψ h6,h7',ha.ae h8,ha.ae h9,ha.ae h10,ha.ae h11,fun k => ha.ae (h12 k)⟩
  obtain ⟨rd,hrd,hr⟩ := h4.2
  exact ⟨rd,hrd,ha.ae hr⟩

theorem up_mosaics (p : PrimaryData Ω) [SFinite p.law] (h : HasMosaicLimits p) : HasMosaicLimits (up p) := fun k =>
  (Measure.quasiMeasurePreserving_fst (μ := p.law) (ν := cube)).ae (h k)

theorem core_remarked {p : PrimaryData Ω} {m : ∀ j ω, Marks (p.finite j ω)} (h : Core p) : Core (remarked p m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨h3,h4,h5,joint_remarked h6,cells_remarked h7,labels_remarked h8,exploration_remarked h9,h10,requests_remarked h11,cauchy_remarked h12⟩

/-! The law of a map with exactly n edges does not change when its marks are drawn again. -/

theorem lintegral_one {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ z, g z ∂(((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) =
      ∑ c : ST1.F (ST4.size k), ((ST1.FiniteModel.classWeight c : ℝ≥0∞) / ST1.FiniteModel.partitionFunction (ST4.size k)) *
        ∫⁻ q : Seeds × ST1.Flag (ST4.size k), ∫⁻ m, g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ ∂ST1.markMeasure (ST1.representative c).1.val
          ∂(seedsLaw.prod Measure.count) := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have hk : Measurable fun x : FiniteSample k × ST1.Flag (ST4.size k) => g ⟨k,x⟩ := hg.comp (P191.measurable_sigma_in k)
  rw [lintegral_map hg (P191.measurable_sigma_in k)]
  let F : ST1.Sample (ST4.size k) × (Seeds × ST1.Flag (ST4.size k)) → ℝ≥0∞ := fun x => g ⟨k,((x.1,x.2.1),x.2.2)⟩
  have hF : Measurable F := hk.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hs : SFinite (ST1.sampleMeasure (ST4.size k)) := by
    have : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
    infer_instance
  have h1 : ∫⁻ x, g ⟨k,x⟩ ∂((finiteLaw k).prod Measure.count) = ∫⁻ x, F x ∂((ST1.sampleMeasure (ST4.size k)).prod
      (seedsLaw.prod Measure.count)) :=
    ((measurePreserving_prodAssoc (ST1.sampleMeasure (ST4.size k)) seedsLaw Measure.count).lintegral_comp hF)
  rw [h1, lintegral_prod _ hF.aemeasurable, ST1.sampleMeasure, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : Measurable (Sigma.mk c : _ → ST1.Sample (ST4.size k)) := P191.measurable_sigma_in c
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF.lintegral_prod_right' hc]
  refine congrArg _ (lintegral_lintegral_swap ?_)
  exact (hF.comp ((hc.comp measurable_fst).prodMk measurable_snd)).aemeasurable

theorem one_redraw {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ z, meanMarks g z ∂(((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) =
      ∫⁻ z, g z ∂(((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) := by
  rw [lintegral_one hg, lintegral_one (meanMarks_measurable hg)]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (lintegral_congr fun q => ?_)
  have h : ∀ m : ST1.MarkTriple (ST1.representative c).1.val, meanMarks g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ =
      ∫⁻ m, g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ ∂ST1.markMeasure (ST1.representative c).1.val := fun _ => rfl
  simp only [h]
  rw [lintegral_const, measure_univ, mul_one]

theorem exact_redraw (n : ℕ) (P : ℝ) {g : PalmSample → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, meanMarks g z ∂exactPalmLaw n P = ∫⁻ z, g z ∂exactPalmLaw n P := by
  have hw := P505.palmWeight_measurable P
  have h : (palmWeight P) * meanMarks g = meanMarks (palmWeight P * g) := by
    funext z
    have h1 : Measurable fun m : Marks z => g (remark z m) :=
      hg.comp ((embed_measurable z.1 z.2.1.1.1 z.2.2).comp (measurable_id.prodMk measurable_const))
    exact (lintegral_const_mul (palmWeight P z) h1).symm
  unfold exactPalmLaw S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_withDensity_eq_lintegral_mul _ hw (meanMarks_measurable hg), h, one_redraw (hw.mul hg)]

section laws
variable {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
  (hf : ∀ j, Measurable (x.primary.finite j)) (hc : HasMeasurableCharts x.primary)
include hT hl hf hc

/-- The mean over the new marks of one stage is the mean over area marks. -/
theorem stage_mean (j : ℕ) (ω : Ω) {g : PalmSample → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g ((fresh x T).primary.finite j (ω,u)) ∂cube = meanMarks g (x.primary.finite j ω) := by
  unfold meanMarks
  rw [← (stage_law hT hl j ω).1]
  have h1 : Measurable fun m : Marks (x.primary.finite j ω) => g (remark (x.primary.finite j ω) m) :=
    hg.comp ((embed_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  have h2 : Measurable fun u : Fin 3 → ℝ => newMarks (x.primary.finite j ω) (points x.primary T j (ω,u)) :=
    (newAt_measurable _).comp (measurable_const.prodMk ((points_meas hT hf hc j).comp measurable_prodMk_left))
  exact (lintegral_map h1 h2).symm

/-- The law of the finite map stays, if it stays when the marks are drawn again. -/
theorem law_stays [SFinite x.primary.law] {ρ : Measure PalmSample} (j : ℕ)
    (hr : ∀ g : PalmSample → ℝ≥0∞, Measurable g → ∫⁻ z, meanMarks g z ∂ρ = ∫⁻ z, g z ∂ρ) (h : x.primary.law.map (x.primary.finite j) = ρ) :
    (x.primary.law.prod cube).map ((fresh x T).primary.finite j) = ρ := by
  have hm := P1704.finite_measurable hT hf hc j
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgm : Measurable fun s => g ((fresh x T).primary.finite j s) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod _ hgm.aemeasurable, ← hr g hg, ← h, lintegral_map (meanMarks_measurable hg) (hf j)]
  exact lintegral_congr fun ω => stage_mean hT hl hf hc j ω hg

end laws

end CriticalFK.P1833
#print axioms CriticalFK.P1833.law_stays
#print axioms CriticalFK.P1833.up_core
#print axioms CriticalFK.P1833.exact_redraw
