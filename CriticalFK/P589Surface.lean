import CriticalFK.K15Clause
import CriticalFK.I01StatementsActualSpatial
import CriticalFK.P538NeutralContract

/-! Measurability of the embedded input. The nonmeasurable branch of
`Measure.map` is Dirac, so we use a diffuse tape coordinate to exclude it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P589
open I01

def palmSeed (z : PalmSample) : ℝ := z.2.1.2 (0, [], 0)
def unmarkedSeed (z : UnmarkedSample) : ℝ := z.2.1.2 (0, [], 0)

theorem palmSeed_measurable : Measurable palmSeed :=
  P191.measurable_sigma_out _ fun _ =>
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

theorem unmarkedSeed_measurable : Measurable unmarkedSeed :=
  P191.measurable_sigma_out _ fun _ =>
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

theorem seeds_level_null (r : ℝ) : seedsLaw {u | u (0, [], 0) = r} = 0 := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have hm := Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) (0, [], 0)
  have he := congrArg (fun μ : Measure ℝ => μ {r}) hm
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at he
  simpa [seedsLaw, seedLaw, Set.preimage, Set.mem_singleton_iff] using he

theorem finite_level_null (k : ℕ) (r : ℝ) :
    (finiteLaw k) {z | z.2 (0, [], 0) = r} = 0 := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have he : {z : FiniteSample k | z.2 (0, [], 0) = r} =
      Set.univ ×ˢ {u : Seeds | u (0, [], 0) = r} := by ext; simp
  rw [finiteLaw, he, Measure.prod_prod, seeds_level_null, mul_zero]

theorem palm_level_null (k : ℕ) (r : ℝ) :
    (((finiteLaw k).prod Measure.count).map (Sigma.mk k)) (palmSeed ⁻¹' {r}) = 0 := by
  rw [Measure.map_apply (P191.measurable_sigma_in _) (palmSeed_measurable
    (measurableSet_singleton _))]
  have he : (Sigma.mk k) ⁻¹' (palmSeed ⁻¹' {r}) =
      {z : FiniteSample k | z.2 (0, [], 0) = r} ×ˢ
        (Set.univ : Set (ST1.Flag (ST4.size k))) := by ext; simp [palmSeed]
  rw [he, Measure.prod_prod, finite_level_null, zero_mul]

theorem weighted_level_null {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (w : A → ℝ≥0∞) (s : Set A) (hs : μ s = 0) :
    S15.weightedPrototype μ w s = 0 := by
  rw [S15.weightedPrototype, Measure.smul_apply,
    withDensity_absolutelyContinuous μ w hs, smul_zero]

theorem pair_level_null (P r : ℝ) : pairLaw P (palmSeed ⁻¹' {r}) = 0 := by
  apply weighted_level_null
  rw [palmSource, Measure.sum_apply _ (palmSeed_measurable (measurableSet_singleton _))]
  simp only [palm_level_null, tsum_zero]

theorem exact_level_null (n : ℕ) (P r : ℝ) :
    exactPalmLaw n P (palmSeed ⁻¹' {r}) = 0 :=
  weighted_level_null _ _ _ (palm_level_null n r)

theorem surface_core {Ω : Type} [MeasurableSpace Ω]
    (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x) :
    IsProbabilityMeasure x.primary.law ∧ Measurable (neutralPast x) ∧
      Measurable x.sphere ∧ IsNeutralEmbedding x := by
  cases κ with
  | free =>
    exact ⟨hx.1.1.1.2.2.1.1, P538.neutralPast_measurable x hx.1.1.1,
      hx.1.2.1, hx.2.2.1⟩
  | unit n =>
    refine ⟨hx.1.2.2.2.1.1, ?_, hx.2.2.1, hx.2.2.2.2.2.2.2.2.2.1⟩
    exact hx.1.2.2.2.1.2.1.prodMk (Measurable.of_eval fun j =>
      P538.forgetMarks_measurable.comp (hx.1.2.2.1 j).1)

/-- The last clause of an extraction, for both kinds: a property of the law of the embedded input. -/
def KindClause : SurfaceKind → Measure SurfaceInput → Prop
  | .free => K13.HasExploration
  | .unit _ => UnitClause

theorem surface_clause {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    KindClause κ (x.primary.law.map (surfaceInput x)) := by
  cases κ with
  | free => exact hx.2.2.2
  | unit n => exact hx.2.2.2.2.2.2.2.2.2.2

/-- The clause of K13: the tree is an exploration of its marked sphere. -/
theorem surface_explored {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    K13.HasExploration (x.primary.law.map (surfaceInput x)) := by
  cases κ with
  | free => exact hx.2.2.2
  | unit n => exact hx.2.2.2.2.2.2.2.2.2.2.1

/-- The three marks of a surface of exact size are free area points. -/
theorem unit_free_marks {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {x : RawSurfaceData Ω} (hx : IsUnitChartExtraction n x) :
    FreeMarks (x.primary.law.map (surfaceInput x)) := hx.2.2.2.2.2.2.2.2.2.2.2

theorem surface_seed_null {Ω : Type} [MeasurableSpace Ω]
    (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x) (r : ℝ) :
    x.primary.law {ω | palmSeed (x.primary.finite 0 ω) = r} = 0 := by
  have hm : Measurable (x.primary.finite 0) := by
    cases κ with
    | free => exact (hx.1.1.1.2.1 0).2.1
    | unit n => exact (hx.1.2.2.1 0).1
  have he := Measure.map_apply (μ := x.primary.law) hm
    (palmSeed_measurable (measurableSet_singleton r))
  change (x.primary.law.map (x.primary.finite 0)) (palmSeed ⁻¹' {r}) =
    x.primary.law {ω | palmSeed (x.primary.finite 0 ω) = r} at he
  rw [← he]
  cases κ with
  | free => rw [(hx.1.1.1.2.1 0).2.2]; exact pair_level_null _ _
  | unit n => rw [(hx.1.2.2.1 0).2]; exact exact_level_null _ _ _

theorem neutralPast_not_dirac {Ω : Type} [MeasurableSpace Ω]
    (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x)
    (a : S12.PrimaryInput × (ℕ → UnmarkedSample)) :
    x.primary.law.map (neutralPast x) ≠ Measure.dirac a := by
  let F : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ :=
    fun v => unmarkedSeed (v.2 0)
  have hF : Measurable F := unmarkedSeed_measurable.comp
    ((measurable_pi_apply 0).comp measurable_snd)
  intro he
  have h := congrArg (fun μ => μ (F ⁻¹' {F a})) he
  rw [Measure.map_apply (surface_core κ x hx).2.1
    (hF (measurableSet_singleton _)), Measure.dirac_apply'
      _ (hF (measurableSet_singleton _))] at h
  have hn : x.primary.law ((neutralPast x) ⁻¹' (F ⁻¹' {F a})) = 0 :=
    surface_seed_null κ x hx (F a)
  simpa [hn] using h

/-- A non-Dirac measurable first marginal excludes the junk pushforward. -/
theorem measurable_of_neutral {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → A) (g : Ω → B)
    (hf : Measurable f) (hn : ∀ a, μ.map f ≠ Measure.dirac a)
    (q : Kernel A B) [IsMarkovKernel q]
    (he : μ.map (fun ω => (f ω, g ω)) = (μ.map f) ⊗ₘ q) :
    AEMeasurable (fun ω => (f ω, g ω)) μ := by
  by_contra h
  have hj := Measure.map_of_not_aemeasurable_of_ne_zero h
    (IsProbabilityMeasure.ne_zero μ)
  have hm := congrArg (fun ν : Measure (A × B) => ν.map Prod.fst) he
  rw [hj, Measure.map_dirac' measurable_fst] at hm
  change Measure.dirac _ = ((μ.map f) ⊗ₘ q).fst at hm
  rw [Measure.fst_compProd] at hm
  exact hn _ hm.symm

theorem SurfaceInputMeasurable_of : I01.SurfaceInputMeasurable := by
  intro κ Ω _ x hx
  obtain ⟨hp, hm, _, q, hq, he⟩ := surface_core κ x hx
  letI := hp
  letI := hq
  refine ⟨hp, ?_⟩
  have hj := measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    hm (neutralPast_not_dirac κ x hx) (q.comap Prod.fst measurable_fst) he
  exact (measurable_fst.fst.prodMk measurable_snd).comp_aemeasurable hj

end CriticalFK.P589
