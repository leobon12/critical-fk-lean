import CriticalFK.P266Geometry
import CriticalFK.P266Measure
import CriticalFK.P48Integration

/-! P266: every reading of the finite model depends continuously (the mesh: measurably) on the marks. -/
noncomputable section
open Set Topology MeasureTheory Filter
open scoped Classical NNReal
namespace CriticalFK.P266
open ST1

/-! Finite collections of loops. -/

theorem occurrence_equiv {ι : Type*} [Fintype ι] (f : ι → ST3.NonconstantLoop) :
    ∃ e : ST3.Occurrence (ST3.finiteCollection ((Finset.univ : Finset ι).val.map f)) ≃ ι,
      ∀ i, ST3.occurrenceLoop i = (f (e i)).val := by
  let m : ST3.NonconstantLoop → ℕ := (ST3.finiteCollection ((Finset.univ : Finset ι).val.map f)).multiplicity
  have hm : ∀ a, Fintype.card (Fin (m a)) = Fintype.card {i // f i = a} := by
    intro a
    rw [Fintype.card_fin, Fintype.card_subtype]
    change Multiset.count a ((Finset.univ : Finset ι).val.map f) = _
    rw [Multiset.count_map]
    change (Finset.univ.filter fun i => a = f i).card = _
    congr 1; ext i; simp [eq_comm]
  let A : ST3.Occurrence (ST3.finiteCollection ((Finset.univ : Finset ι).val.map f)) ≃ Σ a, Fin (m a) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B := fun a => Fintype.equivOfCardEq (hm a)
  refine ⟨A.trans ((Equiv.sigmaCongrRight B).trans (Equiv.sigmaFiberEquiv f)), fun i => ?_⟩
  exact congrArg Subtype.val (B i.1.1 ⟨i.1.2, i.2⟩).2.symm

theorem collection_continuous {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (F : ι → X → ST3.NonconstantLoop) (hF : ∀ i, Continuous (F i)) :
    Continuous fun x => ST3.finiteCollection ((Finset.univ : Finset ι).val.map fun i => F i x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ x in 𝓝 x₀, ∀ i, dist (F i x) (F i x₀) < ε / 2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hF i).continuousAt (ε / 2) (half_pos hε)
  filter_upwards [h] with x hx
  obtain ⟨e, he⟩ := occurrence_equiv fun i => F i x
  obtain ⟨e', he'⟩ := occurrence_equiv fun i => F i x₀
  refine (ST3.epsilonMatching_dist_le (ε / 2) (half_pos hε).le _ _ ⟨⟨univ, univ,
    (Equiv.Set.univ _).trans ((e.trans e'.symm).trans (Equiv.Set.univ _).symm)⟩, ?_,
    fun i hi => (hi (mem_univ i)).elim, fun i hi => (hi (mem_univ i)).elim⟩).trans_lt (half_lt_self hε)
  intro i
  change ST3.dLoop (ST3.occurrenceLoop i.val) (ST3.occurrenceLoop (e'.symm (e i.val))) ≤ ε / 2
  rw [he, he', Equiv.apply_symm_apply]
  exact (hx (e i.val)).le

/-! Finite sets of points. -/

theorem range_continuous {ι X G : Type*} [Finite ι] [TopologicalSpace X] [MetricSpace G]
    (K : X → TopologicalSpace.NonemptyCompacts G) (g : ι → X → G) (hg : ∀ i, Continuous (g i))
    (hK : ∀ x, (K x : Set G) = range fun i => g i x) : Continuous K := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ x in 𝓝 x₀, ∀ i, dist (g i x) (g i x₀) < ε / 2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hg i).continuousAt (ε / 2) (half_pos hε)
  filter_upwards [h] with x hx
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, hK, hK]
  refine (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, (hx i).le⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, by rw [dist_comm]; exact (hx i).le⟩

theorem graphPoint_continuous {X : Type*} [TopologicalSpace X] {f g : X → ST3.Sphere} {h : X → ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => (⟨f x, g x, h x⟩ : ST3.GraphPoint) := by
  obtain ⟨e, he⟩ := ST3.graphPoint_product_homeomorph
  apply e.comp_continuous_iff.mp
  exact (hf.prodMk (hg.prodMk hh)).congr fun x => (he ⟨f x, g x, h x⟩).symm

theorem diam_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    Continuous fun f : C(X, ST3.Sphere) => Metric.diam (range f) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq]
  refine (P12.frechet_diameter f g).trans ?_
  exact mul_le_mul_of_nonneg_left (P12.frechet_le_dist f g) (by norm_num)

/-! The readings. -/

variable {n : ℕ+} (M : PlanarMap n) (A : Finset (Edge n))

theorem family_continuous : Continuous fun x : MarkTriple M.val => ST4.uniformization M x :=
  (ContinuousMap.curry ⟨_, uniformization_jointly_continuous M⟩).continuous

theorem point_continuous (p : FlagSphere M.val) :
    Continuous fun x : MarkTriple M.val => ST4.uniformization M x p :=
  (uniformization_jointly_continuous M).comp (continuous_id.prodMk continuous_const)

theorem loops_continuous : Continuous (ST4.loopCollection M A) := by
  have h : ST4.loopCollection M A = fun x => ST3.finiteCollection
      ((Finset.univ : Finset (Interface M.val A)).val.map fun c => ringLoop M A x c) := by
    funext x; unfold ST4.loopCollection; rw [finiteLoops_eq]
  rw [h]
  refine collection_continuous (fun c x => ringLoop M A x c) fun c => ?_
  refine Continuous.subtype_mk (ST3.loopOf_continuous.comp ?_) _
  exact (ContinuousMap.continuous_precomp _).comp (family_continuous M)

theorem graph_continuous (a : ℝ≥0) : Continuous fun x : MarkTriple M.val => ST4.distanceGraph M x a :=
  range_continuous _ (fun p x => ST4.embeddedPair M x a p)
    (fun _ => graphPoint_continuous (point_continuous M _) (point_continuous M _) continuous_const)
    fun _ => rfl

theorem area_continuous : Continuous (ST4.embeddedArea M) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have e : ∀ x, ∫ z, f z ∂(ST4.embeddedArea M x : Measure ST3.Sphere) =
      ∫ p, f (ST4.uniformization M x p) ∂(area M.val) := by
    intro x
    rw [ST4.embeddedArea_exact_of FiniteMeasureFacts_holds, ST4.pushedArea]
    exact integral_map (ST4.uniformization M x).continuous.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  simp only [e]
  have : IsProbabilityMeasure (area M.val) := (FiniteMeasureFacts_holds.1 n M).1
  exact (P48.continuous_integral_compact (fun _ : MarkTriple M.val => (⟨area M.val, this⟩ :
    ProbabilityMeasure (FlagSphere M.val))) continuous_const
    ⟨_, f.continuous.comp (uniformization_jointly_continuous M)⟩).continuousAt

theorem mesh_measurable : Measurable (ST4.flagMesh M) := by
  have hT : Nonempty ST1.Triangle := ⟨triangleCorner 0⟩
  apply Measurable.real_toNNReal
  change Measurable fun x : MarkTriple M.val => ⨆ t : ST1.Flag n, Metric.diam (range fun p : ST1.Triangle =>
    ST4.uniformization M x (flagInclusion M.val t p))
  refine Measurable.iSup fun t => ?_
  let i : C(ST1.Triangle, FlagSphere M.val) :=
    ⟨flagInclusion M.val t, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  exact (diam_continuous.comp ((ContinuousMap.continuous_precomp i).comp (family_continuous M))).measurable

theorem labeled_measurable (a : ℝ≥0) :
    Measurable fun x : MarkTriple M.val => ST4.labeledValue M A x a :=
  ((ST3.jointState_measurable_iff _ _ _).mpr ⟨(area_continuous M).measurable, (graph_continuous M a).measurable,
    (loops_continuous M A).measurable⟩).prodMk (mesh_measurable M)

theorem finiteObservablesMeasurable : ST4.FiniteObservablesMeasurable := by
  intro n a s hs
  change MeasurableSet[⨅ c, MeasurableSpace.map (Sigma.mk c) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro c
  exact labeled_measurable (representative c).1 (representative c).2 a hs

/-- The whole finite setup, with no hypothesis. -/
theorem FiniteSetup_of : CriticalFK.ST4.FiniteSetup :=
  ⟨FiniteMeasureFacts_holds, finiteGeometryFacts, finiteObservablesMeasurable⟩

#print axioms FiniteSetup_of
end CriticalFK.P266
