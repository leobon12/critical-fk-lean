import CriticalFK.P598Slice

/-! Assembly: three finite classifications give one, and pools drawn from input and exploration are pools drawn
from the input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P598
open I01

/-- Two finite classifications of a sequence give a common one. -/
theorem common_class {V : Type} {R S : Set (V × V)} (hR : ∀ v w, (v,w) ∈ R → (w,v) ∈ R)
    (hR' : ∀ u v w, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R) (hS : ∀ v w, (v,w) ∈ S → (w,v) ∈ S)
    (hS' : ∀ u v w, (u,v) ∈ S → (v,w) ∈ S → (u,w) ∈ S) {ω : ℕ → V}
    (h1 : ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ R) (h2 : ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ S) :
    ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ R ∩ S := by
  obtain ⟨M₁,h1⟩ := h1
  obtain ⟨M₂,h2⟩ := h2
  choose f hf hf' using h1
  choose g hg hg' using h2
  let F : ℕ → Fin M₁ × Fin M₂ := fun n => (⟨f n,hf n⟩,⟨g n,hg n⟩)
  let r : Fin M₁ × Fin M₂ → ℕ := fun y => if h : ∃ n, F n = y then h.choose else 0
  refine ⟨Finset.univ.sup r + 1,fun n => ⟨r (F n),?_,?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ _))
  · have h : ∃ m, F m = F n := ⟨n,rfl⟩
    have h3 : F (r (F n)) = F n := by
      change F (if h : ∃ m, F m = F n then h.choose else 0) = F n
      rw [dite_eq_left h]; exact h.choose_spec
    have e1 : f (r (F n)) = f n := congrArg (fun y => y.1.val) h3
    have e2 : g (r (F n)) = g n := congrArg (fun y => y.2.val) h3
    refine ⟨hR' _ (ω (f n)) _ (hR _ _ ?_) (hf' n),hS' _ (ω (g n)) _ (hS _ _ ?_) (hg' n)⟩
    · have := hf' (r (F n)); rwa [e1] at this
    · have := hg' (r (F n)); rwa [e2] at this

theorem onField_class {R : Set (SurfaceInput × SurfaceInput)} :
    (∀ v w, (v,w) ∈ onField (SameClass R) → (w,v) ∈ onField (SameClass R)) ∧
    ∀ u v w, (u,v) ∈ onField (SameClass R) → (v,w) ∈ onField (SameClass R) → (u,w) ∈ onField (SameClass R) :=
  ⟨fun _ _ h => sameClass_symm h,fun _ _ _ h h' => sameClass_trans h h'⟩

/-- What holds for almost every input holds for all copies; the copies have the local data l. -/
theorem copies_typical {V P A : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace A]
    [StandardBorelSpace V] [Nonempty V] (Λ : Measure (V × P)) [IsFiniteMeasure Λ] {a : V × P → A}
    (ha : Measurable a) {p : A → V → Prop} (h : ∀ᵐ q ∂Λ, p (a q) q.1)
    (hm : MeasurableSet {r : A × V | p r.1 r.2}) :
    ∀ᵐ l ∂Λ.map a, ∀ᵐ ω ∂copies (exterior Λ a l), ∀ n, p l (ω n) := by
  have hj : Λ.map (fun q => (a q,q.1)) = (Λ.map a) ⊗ₘ exterior Λ a :=
    (compProd_map_condDistrib ha.aemeasurable measurable_fst.aemeasurable).symm
  have h1 : ∀ᵐ r ∂Λ.map (fun q => (a q,q.1)), p r.1 r.2 :=
    (ae_map_iff (ha.prodMk measurable_fst).aemeasurable hm).2 h
  rw [hj] at h1
  exact (Measure.ae_ae_of_ae_compProd h1).mono fun l hl => copies_all _ hl

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

/-- Finitely many classes of rings, passages and ends give finitely many classes of block laws. -/
theorem finitelyMany_blocks {g : ReadChart} {x : RawSurfaceData Ω} {U : Window} {W : Set ℂ}
    [IsProbabilityMeasure (fieldInputLaw g x)] [StandardBorelSpace (S15.LocalPair U)]
    (κ : Kernel FieldInput Seeds) [IsMarkovKernel κ] {R : Set (FieldInput × FieldInput)} {S : Set FieldInput}
    (hS : ∀ᵐ v ∂fieldInputLaw g x, v ∈ S) (hR : ∀ v ∈ S, ∀ v' ∈ S, Alike g U W v v' → (v,v') ∈ R)
    (h1 : FinitelyMany (fieldInputLaw g x ⊗ₘ κ) (localOf g U) (onField (SameClass (Rings g W))))
    (h2 : FinitelyMany (fieldInputLaw g x ⊗ₘ κ) (localOf g U) (onField (SameClass (Passages g W))))
    (h3 : FinitelyMany (fieldInputLaw g x ⊗ₘ κ) (localOf g U) (onField (SameClass (Ends g W)))) :
    FinitelyMany (fieldInputLaw g x ⊗ₘ κ) (localOf g U) R := by
  have ha := localOf_measurable g U
  obtain ⟨t,ht,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  have k1 := copies_typical (fieldInputLaw g x ⊗ₘ κ) ha (p := fun _ v => v ∉ t)
    (P599.ae_fst_compProd _ κ (measure_eq_zero_iff_ae_notMem.1 h0)) (measurable_snd hm).compl
  have k2 := copies_typical (fieldInputLaw g x ⊗ₘ κ) ha (p := fun l v => P599.localData g U v = l.1)
    (ae_of_all _ fun q => rfl) (measurableSet_eq_fun ((P599.localData_measurable g U).comp measurable_snd)
      measurable_fst.fst)
  filter_upwards [h1,h2,h3,k1,k2] with l l1 l2 l3 l4 l5
  filter_upwards [l1,l2,l3,l4,l5] with ω m1 m2 m3 m4 m5
  have e1 := onField_class (R := Rings g W)
  have e2 := onField_class (R := Passages g W)
  have e3 := onField_class (R := Ends g W)
  have m6 := common_class e2.1 e2.2 e3.1 e3.2 m2 m3
  obtain ⟨M,hM⟩ := common_class (S := onField (SameClass (Passages g W)) ∩ onField (SameClass (Ends g W)))
    e1.1 e1.2 (fun v w h => ⟨e2.1 _ _ h.1,e3.1 _ _ h.2⟩)
    (fun u v w h h' => ⟨e2.2 _ _ _ h.1 h'.1,e3.2 _ _ _ h.2 h'.2⟩) m1 m6
  refine ⟨M,fun n => ?_⟩
  obtain ⟨k,hk,c1,c2,c3⟩ := hM n
  exact ⟨k,hk,hR _ (by_contra fun h => m4 k (ht h)) _ (by_contra fun h => m4 n (ht h))
    ⟨(m5 k).trans (m5 n).symm,c1,c2,c3⟩⟩

variable (q : Kernel SurfaceInput Slice) [IsMarkovKernel q]

instance averaged_markov {P : Type} [MeasurableSpace P] (κ : Kernel (FieldInput × Slice) P) [IsMarkovKernel κ] :
    IsMarkovKernel (averaged q κ) := by unfold averaged; infer_instance

theorem averaged_law (Λ : Measure FieldInput) [SFinite Λ] {P : Type} [MeasurableSpace P]
    (κ : Kernel (FieldInput × Slice) P) [IsMarkovKernel κ] :
    Λ ⊗ₘ averaged q κ =
      ((Λ ⊗ₘ q.comap Prod.fst measurable_fst) ⊗ₘ κ).map fun r => (r.1.1,r.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun r : (FieldInput × Slice) × P => (r.1.1,r.2) := by fun_prop
  have h1 : Measurable fun r : (FieldInput × Slice) × P => f (r.1.1,r.2) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf, Measure.lintegral_compProd h1,
    Measure.lintegral_compProd h1.lintegral_kernel_prod_right']
  refine lintegral_congr fun v => ?_
  have h2 : Measurable fun p => f (v,p) := hf.comp measurable_prodMk_left
  unfold averaged
  rw [Kernel.lintegral_comp _ _ _ h2, Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod _ (h2.lintegral_kernel (κ := κ)).aemeasurable, lintegral_dirac']
  exact ((h2.lintegral_kernel (κ := κ)).lintegral_prod_right')

theorem averaged_pools {g : ReadChart} {x : RawSurfaceData Ω} [IsProbabilityMeasure (fieldInputLaw g x)] {n : ℕ}
    (κ : Kernel (FieldInput × Slice) (Fin n → Seeds)) (h : IsJointPools g x q (Measure.pi fun _ => seedsLaw) κ) :
    IsSourcePools g x (averaged q κ) := by
  have := h.1
  refine ⟨inferInstance,?_⟩
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable g
  have hm : Measurable fun v : FieldInput × (Fin n → Seeds) => (inputFields g v.1,v.2) :=
    (hi.comp measurable_fst).prodMk measurable_snd
  rw [averaged_law, Measure.map_map hm (by fun_prop)]
  exact h.2

omit [IsMarkovKernel q] in
theorem averaged_patch {n : ℕ} (κ : Kernel (FieldInput × Slice) (Fin n → Seeds)) (i : Fin n) :
    patchPool (averaged q κ) i = averaged q (κ.map fun p => p i) := by
  unfold patchPool averaged
  rw [Kernel.map_comp]

instance joint_probability {g : ReadChart} {x : RawSurfaceData Ω} [IsProbabilityMeasure (fieldInputLaw g x)] :
    IsProbabilityMeasure (jointInput g x q) := by unfold jointInput; infer_instance

/-- The pool of one patch. -/
theorem joint_patch {g : ReadChart} {x : RawSurfaceData Ω} {n : ℕ}
    [IsProbabilityMeasure (fieldInputLaw g x)]
    (κ : Kernel (FieldInput × Slice) (Fin n → Seeds)) (h : IsJointPools g x q (Measure.pi fun _ => seedsLaw) κ)
    (i : Fin n) : IsJointPools g x q seedsLaw (κ.map fun p => p i) := by
  have := h.1
  have hs : IsProbabilityMeasure seedsLaw := by
    have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
    unfold seedsLaw; infer_instance
  have he : Measurable fun p : Fin n → Seeds => p i := measurable_pi_apply i
  refine ⟨Kernel.IsMarkovKernel.map κ he,?_⟩
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable g
  have hm : Measurable fun r : (FieldInput × Slice) × (Fin n → Seeds) => (inputFields g r.1.1,r.2) :=
    (hi.comp measurable_fst.fst).prodMk measurable_snd
  have hm' : Measurable fun r : (FieldInput × Slice) × Seeds => (inputFields g r.1.1,r.2) :=
    (hi.comp measurable_fst.fst).prodMk measurable_snd
  have h1 := congrArg (Measure.map (Prod.map id fun p : Fin n → Seeds => p i)) h.2
  rw [Measure.map_map (measurable_id.prodMap he) hm] at h1
  have : IsProbabilityMeasure ((fieldInputLaw g x).map (inputFields g)) :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 inferInstance
  rw [Measure.compProd_map he, Measure.map_map hm' (measurable_id.prodMap he)]
  refine h1.trans ?_
  rw [← Measure.map_prod_map _ _ measurable_id he, Measure.map_id, (measurePreserving_eval _ i).map_eq]

/-- Charts of positive mass for almost every sample: the chart kernel is not 0. -/
theorem kernel_ne_zero {g : ReadChart} {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law]
    [IsProbabilityMeasure (surfaceLaw g x)] (h1 : (surfaceLaw g x).map Prod.fst = x.primary.law)
    (hφ : AEMeasurable (fieldInput x) (surfaceLaw g x)) {L : BlockLimits Ω} {K W : Set ℂ} {G : Set Marked}
    {f : Marked → BlockData} (hr : IsReading g x L K W G f)
    (h : ∀ᵐ ω ∂x.primary.law, ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw)
      {e | Good g x K W e.1 (ω,e.2)} ≠ 0) : ∀ᵐ v ∂fieldInputLaw g x, fieldChartKernel G f v ≠ 0 := by
  have hmk := P599.marks_sfinite
  have h2 : ∀ᵐ ω ∂x.primary.law, chartKernel G f (surfaceInput x ω) univ ≠ 0 := by
    have h3 : ∀ᵐ ω ∂x.primary.law, ∀ q, ∀ᵐ m ∂mosaicMarkLaw,
        (Good g x K W q (ω,m) ↔ (surfaceInput x ω,(q,m)) ∈ G) :=
      ae_all_iff.2 fun q => (Measure.ae_ae_of_ae_prod (hr.2.2 q)).mono fun ω hω => hω.mono fun m hm => hm.1
    filter_upwards [h,h3] with ω k1 k2 k3
    rw [chartKernel_apply hr.1 hr.2.1 _ .univ] at k3
    have k4 := absolutelyContinuous_toFinite
      ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw) k3
    refine k1 (measure_mono_null (t := {e | (surfaceInput x ω,e) ∈ G ∧ (f (surfaceInput x ω,e),e) ∈ univ} ∪
      ⋃ q, {q} ×ˢ {m | ¬ (Good g x K W q (ω,m) ↔ (surfaceInput x ω,(q,m)) ∈ G)}) ?_
      (measure_union_null k4 (measure_iUnion_null fun q => ?_)))
    · rintro ⟨q,m⟩ hq
      by_cases hG : (surfaceInput x ω,(q,m)) ∈ G
      · exact .inl ⟨hG,trivial⟩
      · exact .inr (mem_iUnion.2 ⟨q,rfl,fun h => hG (h.1 hq)⟩)
    · rw [Measure.prod_prod, ae_iff.1 (k2 q), mul_zero]
  have hm : MeasurableSet {v : FieldInput | fieldChartKernel G f v univ ≠ 0} :=
    ((fieldChartKernel G f).measurable_coe .univ) (measurableSet_singleton 0).compl
  have h4 : ∀ᵐ v ∂fieldInputLaw g x, fieldChartKernel G f v univ ≠ 0 := by
    refine (ae_map_iff hφ hm).2 ?_
    rw [← h1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  exact h4.mono fun v hv h0 => hv (by rw [h0]; rfl)

end Surface

end CriticalFK.P598
#print axioms CriticalFK.P598.joint_patch
#print axioms CriticalFK.P598.kernel_ne_zero
#print axioms CriticalFK.P598.finitelyMany_blocks
#print axioms CriticalFK.P598.averaged_pools
