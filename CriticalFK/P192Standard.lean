import CriticalFK.S09DefsMarked
import CriticalFK.P191AreaMarks
import CriticalFK.P191MarkedBundle
import CriticalFK.P189Borel
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-! P192: the sample spaces of the comparison are standard Borel. -/
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal Classical
namespace CriticalFK.P192
open S09

theorem sigma_standard {I : Type*} [Countable I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] : StandardBorelSpace (Σ i, E i) := by
  obtain ⟨c, hc⟩ := exists_injective_nat I
  let f : (Σ i, E i) → ℕ × ℝ := fun x => (c x.1, embeddingReal (E x.1) x.2)
  refine InteractingSLE.Exist.Param12.standardBorelSpace_of_measurableEmbedding (f := f) ⟨?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl := hc (congrArg Prod.fst h)
    exact congrArg _ ((measurableEmbedding_embeddingReal (E i)).injective (congrArg Prod.snd h))
  · refine P191.measurable_sigma_out _ fun i => ?_
    exact (measurable_const (a := c i)).prodMk (measurable_embeddingReal (E i))
  · intro s hs
    have e : f '' s = ⋃ i, ({c i} : Set ℕ) ×ˢ (embeddingReal (E i) '' (Sigma.mk i ⁻¹' s)) := by
      ext ⟨k, t⟩
      simp only [mem_image, mem_iUnion, mem_prod, mem_singleton_iff, mem_preimage]
      constructor
      · rintro ⟨⟨i, x⟩, hx, he⟩
        exact ⟨i, (congrArg Prod.fst he).symm, x, hx, congrArg Prod.snd he⟩
      · rintro ⟨i, hi, x, hx, he⟩
        exact ⟨⟨i, x⟩, hx, Prod.ext hi.symm he⟩
    rw [e]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton _).prod
      ((measurableEmbedding_embeddingReal (E i)).measurableSet_image' (P191.measurable_sigma_in i hs))

instance markTriple_standard {n : ℕ+} (σ : ST1.Rotation n) : StandardBorelSpace (ST1.MarkTriple σ) := by
  have := P70.flagSphere_t2 σ
  have : TopologicalSpace.MetrizableSpace (ST1.FlagSphere σ) := inferInstance
  let _ := TopologicalSpace.metrizableSpaceMetric (ST1.FlagSphere σ)
  have : PolishSpace (ST1.FlagSphere σ) := inferInstance
  exact (P191.markTriple_measurableSet σ).standardBorel

instance sample_standard (n : ℕ+) : StandardBorelSpace (ST1.Sample n) := by
  unfold ST1.Sample
  exact sigma_standard

instance finiteSample_standard : StandardBorelSpace FiniteSample := by
  unfold FiniteSample
  exact sigma_standard

instance finiteMarked_standard : StandardBorelSpace FiniteMarked := by
  let f : FiniteMarked → P191.MarkedBundle := P191.markedEquiv
  have : ∀ (n : ℕ+) (c : ST1.F n), StandardBorelSpace (ST1.MarkTriple (ST1.representative c).1.val ×
      ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool) := fun n c => inferInstance
  have h1 : ∀ n : ℕ+, StandardBorelSpace (Σ c : ST1.F n, ST1.MarkTriple (ST1.representative c).1.val ×
      ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool) := fun n => sigma_standard
  have h2 : StandardBorelSpace P191.MarkedBundle := sigma_standard
  -- the inverse map is an injective measurable map between countably generated spaces
  have hg : Measurable (P191.markedEquiv.symm : P191.MarkedBundle → FiniteMarked) := by
    let g : P191.MarkedBundle → FiniteSample × ℕ × Bool × Bool × Bool := fun y =>
      let x := P191.markedEquiv.symm y
      (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)
    have hg0 : Measurable g := by
      refine P191.measurable_sigma_out _ fun n => P191.measurable_sigma_out _ fun c => ?_
      have a1 : Measurable (fun p : ST1.MarkTriple (ST1.representative c).1.val ×
          ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool =>
            (⟨n, c, p.1⟩ : FiniteSample)) :=
        (P191.measurable_sigma_in n).comp ((P191.measurable_sigma_in c).comp measurable_fst)
      have a2 : Measurable (fun p : ST1.Interface (ST1.representative c).1.val
          (ST1.representative c).2 × Bool => (p.1.out.1.1.val, p.1.out.1.2, p.1.out.2, p.2)) :=
        measurable_of_countable _
      exact a1.prodMk (a2.comp measurable_snd)
    rintro _ ⟨s, hs, rfl⟩
    exact hg0 hs
  have hs : MeasurableSpace.SeparatesPoints FiniteMarked := by
    refine ⟨fun x y h => ?_⟩
    have e := h {z | (z.1, z.2.1.out.1.1.val, z.2.1.out.1.2, z.2.1.out.2, z.2.2) =
        (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)}
      ⟨{(x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)}, measurableSet_singleton _, rfl⟩ rfl
    obtain ⟨u, i, s⟩ := x
    obtain ⟨u', i', s'⟩ := y
    simp only [mem_ofPred_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, a1, a2, a3, rfl⟩ := e
    have : i'.out = i.out := Prod.ext (Prod.ext (Fin.ext a1) a2) a3
    rw [← i'.out_eq, ← i.out_eq, this]
  have hcg : MeasurableSpace.CountablyGenerated FiniteMarked := MeasurableSpace.CountablyGenerated.comap _
  have he : MeasurableEmbedding (P191.markedEquiv.symm : P191.MarkedBundle → FiniteMarked) :=
    hg.measurableEmbedding P191.markedEquiv.symm.injective
  refine InteractingSLE.Exist.Param12.standardBorelSpace_of_measurableEmbedding (f := f)
    ⟨P191.markedEquiv.injective, fun s hs => ?_, fun s hs => ?_⟩
  · have := he.measurableSet_image' hs
    rwa [P191.markedEquiv.symm.image_eq_preimage_symm] at this
  · change MeasurableSet (P191.markedEquiv '' s)
    rw [P191.markedEquiv.image_eq_preimage_symm]
    exact hg hs

instance sphereSample_standard : StandardBorelSpace SphereSample := by
  have := P189.state_standard
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : StandardBorelSpace ST3.LoopCollection := inferInstance
  have : SecondCountableTopology ST3.Sphere := P10.sphere_secondCountable
  have : PolishSpace ST3.Sphere := inferInstance
  infer_instance

instance sphereMarked_standard : StandardBorelSpace SphereMarked := by
  have : PolishSpace ST3.Loop := ST3.loop_polish
  infer_instance

#print axioms finiteMarked_standard
#print axioms sphereMarked_standard
end CriticalFK.P192
