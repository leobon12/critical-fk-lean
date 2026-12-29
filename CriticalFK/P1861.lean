import CriticalFK.P1832Plan
import CriticalFK.P1829
import CriticalFK.P266Observables

/-! P1861: `P1832.Gap4`. The finite history is a Borel function of sample and extra seeds: there are countably many maps and flags; for a fixed
one area, sides and loops are continuous in the marks, the signs take finitely many values, and the pool is measurable by P1829. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1861
open I01 P704

/-! Countably many maps and flags. -/

theorem sigma_embedding {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) where
  injective := sigma_mk_injective
  measurable := P191.measurable_sigma_in i
  measurableSet_image' := fun {s} hs => by
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : i = j
    · subst h; rwa [preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext a
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨b, -, hb⟩
      exact h (congrArg Sigma.fst hb)

theorem measurable_pieces {ι A X : Type} [Countable ι] {B : ι → Type} [MeasurableSpace A] [MeasurableSpace X] [∀ i, MeasurableSpace (B i)]
    {g : ∀ i, B i → A} (hg : ∀ i, MeasurableEmbedding (g i)) (hs : ∀ a, ∃ i b, g i b = a) {f : A → X} (hf : ∀ i, Measurable fun b => f (g i b)) :
    Measurable f := fun S hS => by
  have e : f ⁻¹' S = ⋃ i, g i '' ((fun b => f (g i b)) ⁻¹' S) := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h; obtain ⟨i, b, rfl⟩ := hs a; exact ⟨i, b, h, rfl⟩
    · rintro ⟨i, b, h, rfl⟩; exact h
  rw [e]
  exact .iUnion fun i => (hg i).measurableSet_image.2 (hf i hS)

abbrev Marks {n : ℕ+} (c : ST1.F n) := ST1.MarkTriple (ST1.representative c).1.val

/-- A function of sample and extra seeds is measurable if it is so for every map and flag. -/
theorem measurable_sample {X : Type} [MeasurableSpace X] {f : PalmSample × Pool → X}
    (h : ∀ (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)),
      Measurable fun p : Marks c × (Seeds × Pool) => f (⟨k,((⟨c,p.1⟩,p.2.1),d)⟩,p.2.2)) : Measurable f := by
  refine measurable_pieces (g := fun k (p : (FiniteSample k × ST1.Flag (ST4.size k)) × Pool) => ((⟨k,p.1⟩ : PalmSample),p.2))
    (fun k => (sigma_embedding k).prodMap .id) (fun a => ⟨a.1.1,(a.1.2,a.2),rfl⟩) fun k => ?_
  have h2 : Measurable fun q : (Pool × FiniteSample k) × ST1.Flag (ST4.size k) => f (⟨k,(q.1.2,q.2)⟩,q.1.1) := by
    refine measurable_from_prod_countable_left fun d => ?_
    have h3 : Measurable fun q : ST1.Sample (ST4.size k) × (Seeds × Pool) => f (⟨k,((q.1,q.2.1),d)⟩,q.2.2) :=
      measurable_pieces (g := fun c (p : Marks c × (Seeds × Pool)) => ((⟨c,p.1⟩ : ST1.Sample (ST4.size k)),p.2))
        (fun c => (sigma_embedding c).prodMap .id) (fun a => ⟨a.1.1,(a.1.2,a.2),rfl⟩) fun c => h k c d
    exact h3.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  exact h2.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)

/-! One map: everything is continuous in the marks. -/

section one
variable {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))

theorem areaOf_eq (m : ST1.MarkTriple M.val) : areaOf (ST4.pushedArea M m) = ST4.embeddedArea M m := by
  have h := ST4.embeddedArea_exact_of P266.FiniteMeasureFacts_holds M m
  have hp : IsProbabilityMeasure (ST4.pushedArea M m) := by rw [← h]; infer_instance
  have e : areaOf (ST4.pushedArea M m) = ⟨ST4.pushedArea M m,hp⟩ := dite_eq_left hp
  rw [e]
  exact Subtype.ext h.symm

theorem area_measurable : Measurable fun m : ST1.MarkTriple M.val => areaOf (ST4.pushedArea M m) := by
  rw [funext (areaOf_eq M)]
  exact (P266.area_continuous M).measurable

/-- The area on the image of a fixed set. -/
theorem side_measurable (S : Set (ST1.FlagSphere M.val)) : Measurable fun m : ST1.MarkTriple M.val =>
    (areaOf (ST4.pushedArea M m)).toFiniteMeasure.restrict (ST4.uniformization M m '' S) := by
  have : IsProbabilityMeasure (ST1.area M.val) := (P266.FiniteMeasureFacts_holds.1 n M).1
  have : TopologicalSpace.MetrizableSpace (ST1.FlagSphere M.val) := (P266.flagSphere_sphere M).some.isEmbedding.metrizableSpace
  have h3 : TopologicalSpace.MetrizableSpace (Fin 3 → ST1.FlagSphere M.val) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ST1.MarkTriple M.val) := Topology.IsEmbedding.subtypeVal.metrizableSpace
  have : FirstCountableTopology (ST1.MarkTriple M.val) := inferInstance
  refine Continuous.measurable (continuous_iff_continuousAt.2 fun m₀ => ?_)
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have e : ∀ m, ∫ z, f z ∂((areaOf (ST4.pushedArea M m)).toFiniteMeasure.restrict (ST4.uniformization M m '' S) : Measure ST1.Sphere) =
      ∫ p, f (ST4.uniformization M m p) ∂((ST1.area M.val).restrict S) := by
    intro m
    have hu : MeasurableEmbedding (ST4.uniformization M m) :=
      ((ST4.uniformization M m).continuous.isClosedEmbedding (P266.uniformization_injective M m)).measurableEmbedding
    have ha : ((areaOf (ST4.pushedArea M m)).toFiniteMeasure : Measure ST1.Sphere) = (ST1.area M.val).map (ST4.uniformization M m) := by
      rw [areaOf_eq]; exact ST4.embeddedArea_exact_of P266.FiniteMeasureFacts_holds M m
    rw [FiniteMeasure.restrict_measure_eq, ha, hu.restrict_map, preimage_image_eq _ hu.injective, hu.integral_map]
  simp only [e]
  have hc : Continuous fun p : ST1.MarkTriple M.val × ST1.FlagSphere M.val => f (ST4.uniformization M p.1 p.2) :=
    f.continuous.comp (P266.uniformization_jointly_continuous M)
  refine (continuous_of_dominated (bound := fun _ => ‖f‖) (fun m => ?_) (fun m => .of_forall fun p => f.norm_coe_le_norm _)
    (integrable_const _) (.of_forall fun p => hc.comp (continuous_id.prodMk continuous_const))).continuousAt
  exact (hc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable

/-- The simple loop of the trace of an interface. -/
theorem simpleLoop_ring (m : ST1.MarkTriple M.val) (c : ST1.Interface M.val A) :
    simpleLoop (ST4.uniformization M m '' ST1.interfaceTrace M.val A c) = some (P266.ringLoop M A m c) := by
  have h : ∃ a : ST3.NonconstantLoop, a.val.IsSimple ∧ a.val.trace = ST4.uniformization M m '' ST1.interfaceTrace M.val A c :=
    ⟨P266.ringLoop M A m c, ⟨_, rfl, P266.ring_injective M A m c⟩, (ST3.trace_loopOf _).trans (P266.ring_range M A m c)⟩
  rw [simpleLoop, dite_eq_left h]
  obtain ⟨⟨η, h1, h2⟩, h3⟩ := h.choose_spec
  refine congrArg some (Subtype.ext ?_)
  rw [← h1]
  rw [← h1, ST3.trace_loopOf] at h3
  exact P266.loop_of_trace h2 (P266.ring_injective M A m c) (h3.trans (P266.ring_range M A m c).symm)

theorem ringLoop_continuous (c : ST1.Interface M.val A) : Continuous fun m => P266.ringLoop M A m c :=
  Continuous.subtype_mk (ST3.loopOf_continuous.comp ((ContinuousMap.continuous_precomp _).comp (P266.family_continuous M))) _

/-- The loops with sign s, for given signs. -/
def withSign (σ : ST1.Interface M.val A → Bool) (s : Bool) (m : ST1.MarkTriple M.val) : ST3.LoopCollection :=
  ST3.finiteCollection ((Finset.univ : Finset {c // σ c = s}).val.map fun c => P266.ringLoop M A m c.1)

theorem withSign_measurable (s : Bool) :
    Measurable fun p : ST1.MarkTriple M.val × (ST1.Interface M.val A → Bool) => withSign M A p.2 s p.1 :=
  measurable_from_prod_countable_left fun σ =>
    (P266.collection_continuous (fun (c : {c // σ c = s}) m => P266.ringLoop M A m c.1) fun c => ringLoop_continuous M A c.1).measurable

end one

section sample
variable {k : ℕ} (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k))

def bits (u : Seeds) (a : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : Bool :=
  loopSign u (physicalLoopKey (ST1.representative c) a.out)

theorem bits_measurable : Measurable (bits c) := measurable_pi_iff.2 fun _ => P659.loopSign_measurable _

theorem signedLoops_eq (m : Marks c) (u : Seeds) (s : Bool) :
    signedLoops (⟨c,m⟩,u) s = withSign (ST1.representative c).1 (ST1.representative c).2 (bits c u) s m := by
  have e : ((Finset.univ.filter fun a => physicalDirection ((⟨c,m⟩,u) : FiniteSample k) a.out = s).val.filterMap
      fun a => simpleLoop (finiteTrace ((⟨c,m⟩,u) : FiniteSample k) a)) =
      (Finset.univ : Finset {a // bits c u a = s}).val.map fun a => P266.ringLoop (ST1.representative c).1 (ST1.representative c).2 m a.1 := by
    have h1 : (fun a => simpleLoop (finiteTrace ((⟨c,m⟩,u) : FiniteSample k) a)) =
        some ∘ P266.ringLoop (ST1.representative c).1 (ST1.representative c).2 m := funext fun a => simpleLoop_ring _ _ m a
    rw [h1, Multiset.filterMap_eq_map]
    have h2 : (Finset.univ.filter fun a => physicalDirection ((⟨c,m⟩,u) : FiniteSample k) a.out = s) =
        (Finset.univ : Finset {a // bits c u a = s}).map (Function.Embedding.subtype _) := by
      ext a
      refine ⟨fun h => Finset.mem_map.2 ⟨⟨a, (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _, rfl⟩, fun h => ?_⟩
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩
    rw [h2, Finset.map_val, Multiset.map_map]
    rfl
  unfold signedLoops withSign ST3.finiteCollection
  simp only [e]

/-- The loop of the marked link. -/
abbrev centre : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 :=
  (ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk d

theorem loop_piece : Measurable fun m : Marks c =>
    (simpleLoop (ST4.uniformization (ST1.representative c).1 m '' ST1.interfaceTrace (ST1.representative c).1.val (ST1.representative c).2 (centre c d))).elim
      (ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _))) (·.val) := by
  simp only [simpleLoop_ring, Option.elim_some]
  exact (continuous_subtype_val.comp (ringLoop_continuous _ _ _)).measurable

theorem signed_piece (s : Bool) : Measurable fun p : Marks c × Seeds => signedLoops ((⟨c,p.1⟩,p.2) : FiniteSample k) s := by
  have e : (fun p : Marks c × Seeds => signedLoops ((⟨c,p.1⟩,p.2) : FiniteSample k) s) =
      (fun p => withSign (ST1.representative c).1 (ST1.representative c).2 p.2 s p.1) ∘ fun p : Marks c × Seeds => (p.1,bits c p.2) :=
    funext fun p => signedLoops_eq c p.1 p.2 s
  rw [e]
  exact (withSign_measurable _ _ s).comp (measurable_fst.prodMk ((bits_measurable c).comp measurable_snd))

theorem pool_piece : Measurable fun p : Marks c × (Seeds × Pool) => poolOf ⟨k,((⟨c,p.1⟩,p.2.1),d)⟩ p.2.2 := by
  have h : Measurable fun q : ST1.Sample (ST4.size k) × (Seeds × Pool) => poolOf ⟨k,((q.1,q.2.1),d)⟩ q.2.2 :=
    measurable_snd.comp (P1829.pool_measurable d)
  have g : Measurable fun p : Marks c × (Seeds × Pool) => ((⟨c,p.1⟩ : ST1.Sample (ST4.size k)),p.2) :=
    ((P191.measurable_sigma_in c).comp measurable_fst).prodMk measurable_snd
  exact h.comp g

theorem history_piece (P : ℝ) : Measurable fun p : Marks c × (Seeds × Pool) => P1831.history P ⟨k,((⟨c,p.1⟩,p.2.1),d)⟩ p.2.2 := by
  have f1 : Measurable fun p : Marks c × (Seeds × Pool) => p.1 := measurable_fst
  have f2 : Measurable fun p : Marks c × (Seeds × Pool) => (p.1,p.2.1) := measurable_fst.prodMk measurable_snd.fst
  have a1 := (area_measurable (ST1.representative c).1).comp f1
  have a2 := (side_measurable (ST1.representative c).1 (S03.blueSide (ST1.representative c) (centre c d))).comp f1
  have a3 := (loop_piece c d).comp f1
  have a4 (s : Bool) := (signed_piece c s).comp f2
  have a6 := (P266.point_continuous (ST1.representative c).1
    (ST1.flagInclusion (ST1.representative c).1.val d (ST1.triangleCorner 0))).measurable.comp f1
  have b1 := a1.prodMk a2
  have b2 := a3.prodMk ((a4 true).prodMk (a4 false))
  have a5 : Measurable fun _ : Marks c × (Seeds × Pool) => (pairAreaUnit P * (2 * (k + 1)) : ℝ) := measurable_const
  have b3 := a5.prodMk (pool_piece c d)
  exact ((b1.prodMk b2).prodMk b3).prodMk a6

end sample

/-- The finite history is a Borel function of the sample and the extra seeds. -/
theorem history_measurable (P : ℝ) : Measurable fun q : PalmSample × Pool => P1831.history P q.1 q.2 :=
  measurable_sample fun _ c d => history_piece c d P

theorem historyAt_measurable {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    Measurable (P1831.historyAt x j) := by
  have h1 : Measurable fun p : Ω × Pool => x.primary.finite j p.1 := (finite_measurable hx j).comp measurable_fst
  have h2 : Measurable fun p : Ω × Pool => (x.primary.finite j p.1,p.2) := h1.prodMk measurable_snd
  have e : P1831.historyAt x j = (fun q : PalmSample × Pool => P1831.history (x.primary.scale j) q.1 q.2) ∘
      fun p => (x.primary.finite j p.1,p.2) := rfl
  rw [e]
  exact (history_measurable _).comp h2

theorem Gap4_of : CriticalFK.P1832.Gap4 := fun _ _ _ _ hx j => (historyAt_measurable hx j).aemeasurable

end CriticalFK.P1861

#print axioms CriticalFK.P1861.Gap4_of
