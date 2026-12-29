import CriticalFK.P1382Plan
import CriticalFK.P262Homotopy
import CriticalFK.P1157
import CriticalFK.P191AreaMarks
import CriticalFK.P266Geometry
import CriticalFK.P418Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P1652: the placement of a stage as a continuous map read from the finite map and the chart. Every Borel
condition on this map, which may depend on the shape of the map and on one caller, is a Borel set of stages. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1652
open I01 P1382

/-- A set in (disjoint union) × Y is Borel if all its slices over the components are. -/
theorem measurableSet_sigma_prod {ι : Type} [Countable ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    {Y : Type} [MeasurableSpace Y] {S : Set ((Σ i, X i) × Y)}
    (h : ∀ i, MeasurableSet {p : X i × Y | ((⟨i,p.1⟩ : Σ i, X i),p.2) ∈ S}) : MeasurableSet S := by
  have he : ∀ i, MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) := fun i =>
    { injective := sigma_mk_injective
      measurable := P191.measurable_sigma_in i
      measurableSet_image' := fun s hs => MeasurableSpace.measurableSet_iInf.2 fun k => by
        change MeasurableSet (Sigma.mk k ⁻¹' (Sigma.mk i '' s))
        by_cases hk : k = i
        · subst hk
          rwa [preimage_image_eq _ sigma_mk_injective]
        · rw [preimage_image_sigmaMk_of_ne hk]
          exact MeasurableSet.empty }
  have hS : S = ⋃ i, Prod.map (Sigma.mk i) id '' {p : X i × Y | ((⟨i,p.1⟩ : Σ i, X i),p.2) ∈ S} := by
    ext ⟨⟨i,a⟩,b⟩
    simp only [mem_iUnion, mem_image, mem_ofPred_eq, Prod.map, id, Prod.exists]
    constructor
    · exact fun h => ⟨i,a,b,h,rfl⟩
    · rintro ⟨i',a',b',h1,h2⟩
      rwa [h2] at h1
  rw [hS]
  exact MeasurableSet.iUnion fun i =>
    ((he i).prodMap MeasurableEmbedding.id).measurableSet_image' (h i)

abbrev Src {k : ℕ} (M : ST1.F (ST4.size k)) := ST1.FlagSphere (ST1.representative M).1.val

/-- The placement which is read from the inverse chart. -/
def placeRead (s : StagePart) : C(Src s.1.2.1.1.1, ST1.Sphere) :=
  s.2.2.comp (ST4.uniformization (ST1.representative s.1.2.1.1.1).1 s.1.2.1.1.2)

instance src_second {k : ℕ} (M : ST1.F (ST4.size k)) : SecondCountableTopology (Src M) := by
  obtain ⟨S⟩ := P266.flagSphere_sphere (ST1.representative M).1
  exact S.secondCountableTopology

theorem placeRead_apply {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω)
    (p : Src (y.primary.finite j ω).2.1.1.1) :
    placeRead (partOf (rawStage y j ω)) p = y.primary.placement ω j p := by
  change (primaryCoordinate y.primary ω j).symm (ST4.uniformization _ _ p) = _
  rw [Homeomorph.symm_apply_eq, P703.primary_spec, Homeomorph.symm_apply_apply]
  rfl

theorem placeRead_eq {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    placeRead (partOf (rawStage y j ω)) =
      ⟨y.primary.placement ω j, (y.primary.placement ω j).continuous⟩ :=
  ContinuousMap.ext fun p => placeRead_apply y j ω p

/-- Conditions which depend on the shape of the map only. -/
theorem shape_measurable {T : ∀ k (M : ST1.F (ST4.size k)), Set C(Src M, ST1.Sphere)}
    (hT : ∀ k M, MeasurableSet (T k M)) :
    MeasurableSet {s : StagePart | placeRead s ∈ T s.1.1 s.1.2.1.1.1} := by
  refine measurableSet_sigma_prod fun k => ?_
  have h1 : MeasurableSet {p : ST1.Sample (ST4.size k) × ChartPair |
      p.2.2.comp (ST4.uniformization (ST1.representative p.1.1).1 p.1.2) ∈ T k p.1.1} := by
    refine measurableSet_sigma_prod fun M => ?_
    have h2 : Measurable fun p : ST1.MarkTriple (ST1.representative M).1.val × ChartPair =>
        p.2.2.comp (ST4.uniformization (ST1.representative M).1 p.1) := by
      refine ContinuousMap.measurable_iff_eval.2 fun q => ?_
      have h3 : Measurable fun p : ST1.MarkTriple (ST1.representative M).1.val × ChartPair =>
          ST4.uniformization (ST1.representative M).1 p.1 q :=
        (P266.uniformizationMeasurable _ _).comp (measurable_fst.prodMk measurable_const)
      have h4 : Continuous fun z : C(ST1.Sphere, ST1.Sphere) × ST1.Sphere => z.1 z.2 :=
        continuous_eval
      exact h4.measurable.comp (measurable_snd.snd.prodMk h3)
    exact h2 (hT k M)
  have h5 : Measurable fun p : (FiniteSample k × ST1.Flag (ST4.size k)) × ChartPair => (p.1.1.1,p.2) :=
    measurable_fst.fst.fst.prodMk measurable_snd
  exact h5 h1

/-- Shape of the map with one caller. -/
abbrev Code := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Option (FanCaller (ST1.representative M))
instance : MeasurableSpace Code := ⊤
instance : DiscreteMeasurableSpace Code := ⟨fun _ => trivial⟩

/-- Conditions which depend on the shape of the map and on the caller at one address. -/
theorem caller_measurable (a : S12.Address)
    {T : ∀ k (M : ST1.F (ST4.size k)), Option (FanCaller (ST1.representative M)) → Set C(Src M, ST1.Sphere)}
    (hT : ∀ k M o, MeasurableSet (T k M o)) :
    MeasurableSet {s : StagePart | placeRead s ∈ T s.1.1 s.1.2.1.1.1 (finiteCaller s.1 a)} := by
  let d : PalmSample → Code := fun x => ⟨x.1,x.2.1.1.1,finiteCaller x a⟩
  have hd : Measurable d := P1157.two_callers a [] fun k M o _ => (⟨k,M,o⟩ : Code)
  let U : Code → ∀ k (M : ST1.F (ST4.size k)), Set C(Src M, ST1.Sphere) := fun c k M =>
    {H | ∀ o, (⟨k,M,o⟩ : Code) = c → H ∈ T k M o}
  have hU : ∀ c k M, MeasurableSet (U c k M) := by
    intro c k M
    by_cases h : ∃ o, (⟨k,M,o⟩ : Code) = c
    · obtain ⟨o,rfl⟩ := h
      convert hT k M o using 1
      ext H
      refine ⟨fun h => h o rfl, fun h o' ho => ?_⟩
      have : o' = o := by simpa using ho
      rwa [this]
    · convert MeasurableSet.univ using 1
      exact eq_univ_of_forall fun H o ho => absurd ⟨o,ho⟩ h
  have he : {s : StagePart | placeRead s ∈ T s.1.1 s.1.2.1.1.1 (finiteCaller s.1 a)} =
      ⋃ c : Code, {s : StagePart | d s.1 = c} ∩ {s | placeRead s ∈ U c s.1.1 s.1.2.1.1.1} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · refine fun h => ⟨d s.1,rfl,fun o ho => ?_⟩
      have : o = finiteCaller s.1 a := by simpa [d] using ho
      rwa [this]
    · rintro ⟨c,h1,h2⟩
      exact h2 _ h1
  rw [he]
  exact MeasurableSet.iUnion fun c =>
    ((hd.comp measurable_fst) (measurableSet_singleton c)).inter (shape_measurable (hU c))

end CriticalFK.P1652
