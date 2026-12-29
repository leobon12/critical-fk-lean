import CriticalFK.K13Same
import CriticalFK.P231Inputs
import CriticalFK.P223GoodDisk

/-! K13, test (D): **the clause depends on the law of the input only**, and passes to every law with a density which reads the marked sphere and
the height. The kernel q stays the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

/-! General facts. -/

/-- A density which the drawn point shows comes out of a composition. -/
theorem bind_density {E C : Type*} [MeasurableSpace E] [MeasurableSpace C] {ν : Measure E} {κ : E → Measure C} (hκ : AEMeasurable κ ν)
    {g : E → ℝ≥0∞} (hg : Measurable g) {G : C → ℝ≥0∞} (hG : Measurable G) (h : ∀ e, ∀ᵐ c ∂κ e, G c = g e) :
    (ν.withDensity g).bind κ = (ν.bind κ).withDensity G := by
  ext s hs
  have h1 : AEMeasurable (fun e => κ e s) ν := (Measure.measurable_coe hs).comp_aemeasurable hκ
  rw [Measure.bind_apply hs (hκ.mono_ac (withDensity_absolutelyContinuous _ _)), withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_bind hκ (hG.indicator hs).aemeasurable, lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable h1]
  refine lintegral_congr fun e => ?_
  rw [lintegral_indicator hs, Pi.mul_apply, setLIntegral_congr_fun_ae hs ((h e).mono fun c hc _ => hc), setLIntegral_const]

theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {f : A → B} (hf : Measurable f)
    {g : B → ℝ≥0∞} (hg : Measurable g) : (μ.withDensity fun a => g (f a)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs, setLIntegral_map hs hg hf]

/-- Being drawn (up to null sets) from the first coordinate passes to every smaller law. -/
theorem drawn_mono {M D : Type*} [MeasurableSpace M] [MeasurableSpace D] {A : Type*} [MeasurableSpace A] {μ μ' : Measure A} (hμ : μ' ≪ μ)
    {m : A → M} {d : A → D} (hm : AEMeasurable m μ) (hd : AEMeasurable d μ) {η : M → Measure D}
    (hκ : Measurable fun x => (η x).map fun y => (x,y))
    (h : μ.map (fun a => (m a,d a)) ≪ (μ.map m).bind fun x => (η x).map fun y => (x,y)) :
    μ'.map (fun a => (m a,d a)) ≪ (μ'.map m).bind fun x => (η x).map fun y => (x,y) := by
  have hp := hm.prodMk hd
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hκN : Measurable fun x => ((η x).map fun y => (x,y)) N := (Measure.measurable_coe hN).comp hκ
  rw [Measure.bind_apply hN hκ.aemeasurable, lintegral_eq_zero_iff hκN] at h0
  let B : Set M := {x | ((η x).map fun y => (x,y)) N ≠ 0}
  have hB : MeasurableSet B := (hκN (measurableSet_singleton 0)).compl
  have hB0 : μ'.map m B = 0 := h0
  have hS : MeasurableSet (N \ Prod.fst ⁻¹' B) := hN.diff (measurable_fst hB)
  have h1 : (μ.map m).bind (fun x => (η x).map fun y => (x,y)) (N \ Prod.fst ⁻¹' B) = 0 := by
    rw [Measure.bind_apply hS hκ.aemeasurable]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    by_cases hx : x ∈ B
    · rw [Measure.map_apply measurable_prodMk_left hS]
      convert measure_empty (μ := η x) using 2
      ext y; simp [hx]
    · exact measure_mono_null sdiff_subset (not_not.1 hx)
  have h2 := h h1
  rw [Measure.map_apply_of_aemeasurable hp hS] at h2
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac hμ) hB] at hB0
  rw [Measure.map_apply_of_aemeasurable (hp.mono_ac hμ) hN]
  refine measure_mono_null (fun a ha => ?_) (measure_union_null (hμ h2) hB0)
  by_cases hx : m a ∈ B
  · exact Or.inr hx
  · exact Or.inl ⟨ha,hx⟩

theorem pair_kernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {κ : A → Measure B} (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)] : Measurable fun a => (κ a).map fun b => (a,b) := by
  let K : Kernel A B := ⟨κ,hκ⟩
  have : IsMarkovKernel K := ⟨fun a => by change IsProbabilityMeasure (κ a); infer_instance⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : (fun a => ((κ a).map fun b => (a,b)) s) = fun a => K a (Prod.mk a ⁻¹' s) := funext fun a =>
    Measure.map_apply measurable_prodMk_left hs
  rw [h]; exact Kernel.measurable_kernel_prodMk_left hs

/-! The laws in the clause are measurable. -/

theorem birth_mono {P P' : Measure S11.ComparisonBase} (h : P' ≪ P) {n : ℕ} (hP : BirthMarginal P n) : BirthMarginal P' n := by
  obtain ⟨h1,h2,h3,h4⟩ := hP
  have hr := h.restrict {b : S11.ComparisonBase | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}
  have hq := P227.measurable_quantum 0 n
  have h5 := h1.prodMk hq.aemeasurable
  have hg : Measurable fun x : S11.CallerMetadata × S11.QuantumChart => (gffLaw dWin fun _ => x.1.2).map fun z => (x,z) := by
    have : ∀ x : S11.CallerMetadata × S11.QuantumChart, IsProbabilityMeasure (gffLaw dWin fun _ => x.1.2) := fun x =>
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw P226.adm_disk'
        (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
    exact pair_kernel (P231.measurable_gff.comp measurable_fst.snd)
  exact ⟨h1.mono_ac hr,h2.mono_ac hr,drawn_mono hr h1 (P231.measurable_disk.comp hq).aemeasurable P223.measurable_mixture h3,
    drawn_mono hr h5 h2 hg h4⟩

/-- The law of the root point for a fixed caller. -/
def pointLaw (d : Base) (n : ℕ) : Measure Sph :=
  (S11.seedLaw 0 (rim (withBase d) n)).map (quantum (withBase d) n).embed

theorem quantum_measurable (n : ℕ) : Measurable fun d : Base => quantum (withBase d) n :=
  (measurable_pi_apply n).comp measurable_snd.snd.snd

theorem rim_measurable (n : ℕ) : Measurable fun d : Base => rim (withBase d) n :=
  measurable_subtype_coe.comp (P231.measurable_disk.comp (quantum_measurable n)).snd.snd

theorem point_prob (d : Base) (n : ℕ) : IsProbabilityMeasure (pointLaw d n) :=
  (Measure.isProbabilityMeasure_map_iff (P227.measurable_chart_embed.comp measurable_prodMk_left).aemeasurable).2 inferInstance

theorem point_measurable (n : ℕ) : Measurable fun d => pointLaw d n := by
  have h1 := pair_kernel (P227.measurable_seedLaw (0 : ℂ) (rim_measurable n))
  have h2 : Measurable fun p : Base × ℂ => (quantum (withBase p.1) n).embed p.2 :=
    P227.measurable_chart_embed.comp (((quantum_measurable n).comp measurable_fst).prodMk measurable_snd)
  have h3 : (fun d => pointLaw d n) = fun d =>
      (((S11.seedLaw 0 (rim (withBase d) n)).map fun z => (d,z)).map fun p : Base × ℂ => (quantum (withBase p.1) n).embed p.2) :=
    funext fun d => by rw [Measure.map_map h2 measurable_prodMk_left]; rfl
  rw [h3]; exact (Measure.measurable_map _ h2).comp h1

/-- Sources and target lists of all callers. -/
def endsLaw (d : Base) : Measure (ℕ → S11.CallerEndpoints) := Measure.infinitePi fun n => S11.callerEndpointLaw (alone (withBase d)).1 0 n

theorem ends_measurable : Measurable endsLaw := by
  have hp : ∀ d : Base, ∀ k, IsProbabilityMeasure (S11.callerEndpointLaw (alone (withBase d)).1 0 k) := fun d k => P227.endpointLaw_prob 0 _
  exact P227.measurable_infinitePi (ν := fun k d => S11.callerEndpointLaw (alone (withBase d)).1 0 k)
    (fun k => P227.measurable_endpointLaw 0 (rim_measurable k)) fun k d => hp d k

/-- The fresh law with a given number of the root caller. -/
def freshAt (p : Base × ℕ) : Measure ((ℕ → S11.CallerEndpoints) × Sph) := (endsLaw p.1).prod (pointLaw p.1 p.2)

theorem ends_prob (d : Base) : IsProbabilityMeasure (endsLaw d) := by
  have hp : ∀ k, IsProbabilityMeasure (S11.callerEndpointLaw (alone (withBase d)).1 0 k) := fun k => P227.endpointLaw_prob 0 _
  unfold endsLaw; infer_instance

/-- Independent draws from two kernels, as measures. -/
theorem prod_measurable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {κ : A → Measure B} {η : A → Measure C}
    (hκ : Measurable κ) (hη : Measurable η) (h1 : ∀ a, IsProbabilityMeasure (κ a)) (h2 : ∀ a, IsProbabilityMeasure (η a)) :
    Measurable fun a => (κ a).prod (η a) := by
  let K : Kernel A B := ⟨κ,hκ⟩
  let L : Kernel A C := ⟨η,hη⟩
  have : IsMarkovKernel K := ⟨h1⟩
  have : IsMarkovKernel L := ⟨h2⟩
  have h : (fun a => (κ a).prod (η a)) = ⇑(K ×ₖ L) := funext fun a => (Kernel.prod_apply K L a).symm
  rw [h]; exact (K ×ₖ L).measurable

theorem freshAt_measurable : Measurable freshAt := by
  refine measurable_from_prod_countable_left fun n => ?_
  have h := prod_measurable ends_measurable (point_measurable n) ends_prob fun d => point_prob d n
  exact h

theorem freshAt_prob (p : Base × ℕ) : IsProbabilityMeasure (freshAt p) := by
  have := point_prob p.1 p.2
  have := ends_prob p.1
  unfold freshAt; infer_instance

theorem fresh_eq (d : Base) : freshLaw d = freshAt (d,rootCaller (withBase d) true) := by
  unfold freshLaw freshAt endsLaw pointLaw; rfl

/-- What the density may read: the marked sphere with central loop, and the height. -/
abbrev Sphered := S09.SphereMarked × ℝ

/-- The signed field J' given the marked sphere, as a kernel. -/
def signedKernel : Kernel Input S10.AuxiliaryField :=
  ((P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop)).map Prod.fst

theorem alone_measurable : Measurable fun D : Data => (alone D.1).1 := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun D : Data => D.1.1 := measurable_fst.fst
  exact (Measurable.of_eval fun _ => h1.fst).prodMk ((Measurable.of_eval fun _ => h1.snd.fst).prodMk
    ((Measurable.of_eval fun _ => h1.snd.snd.fst).prodMk (Measurable.of_eval fun _ => h1.snd.snd.snd)))

/-- The right side of `fresh`: sphere, base, fresh ends and root point. -/
def freshPair (e : Sphered × Base) : Measure (Sphered × Data) := (freshLaw e.2).map fun s => (e.1,((e.2,s.1),s.2))

theorem freshPair_ae {μ : Measure (Sphered × Base)} (h : AEMeasurable (fun e : Sphered × Base => rootCaller (withBase e.2) true) μ) :
    AEMeasurable freshPair μ := by
  have h1 : Measurable fun x : (Sphered × Base) × ℕ => freshAt (x.1.2,x.2) :=
    freshAt_measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have : ∀ x : (Sphered × Base) × ℕ, IsProbabilityMeasure (freshAt (x.1.2,x.2)) := fun x => freshAt_prob _
  have h2 := pair_kernel h1
  have h3 : Measurable fun p : ((Sphered × Base) × ℕ) × ((ℕ → S11.CallerEndpoints) × Sph) =>
      ((p.1.1.1,((p.1.1.2,p.2.1),p.2.2)) : Sphered × Data) :=
    measurable_fst.fst.fst.prodMk ((measurable_fst.fst.snd.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have h4 := ((Measure.measurable_map _ h3).comp h2).comp_aemeasurable (aemeasurable_id.prodMk h)
  refine h4.congr (ae_of_all _ fun e => ?_)
  change ((freshAt (e.2,rootCaller (withBase e.2) true)).map _).map _ = (freshLaw e.2).map _
  rw [Measure.map_map h3 measurable_prodMk_left, fresh_eq]
  rfl

instance companion_sfinite : IsSFiniteKernel I01.fieldCompanionKernel := by
  by_cases h : ∃ K, I01.FieldCompanionKernelSpec K
  · have h1 : I01.fieldCompanionKernel = h.choose := by unfold I01.fieldCompanionKernel; rw [dite_eq_left h]
    have := h.choose_spec.1
    rw [h1]; infer_instance
  · have h1 : I01.fieldCompanionKernel = 0 := by unfold I01.fieldCompanionKernel; rw [dite_eq_right h]
    rw [h1]; infer_instance

/-- The right side of `field`: sphere, height and the painted field. -/
def fieldPair (v : Input) : Measure (Sphered × S10.AuxiliaryField) :=
  (I01.fieldCompanionKernel (framed v.2.1.1.1)).map fun w => (v.2.1,(paintSample (frame v.2.1.1.1) v.2.1.1 w).1)

theorem fieldPair_eq (v : Input) : fieldPair v = ((Kernel.deterministic (fun v : Input => v.2.1) (by fun_prop)) ×ₖ signedKernel) v := by
  have hp : Measurable fun w => paintSample (frame v.2.1.1.1) v.2.1.1 w :=
    (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
  have : IsSFiniteKernel signedKernel := by unfold signedKernel; infer_instance
  rw [Kernel.prod_apply, Kernel.deterministic_apply, signedKernel, Kernel.map_apply _ measurable_fst, Kernel.comap_apply,
    P705.paintedKernel_apply, Measure.dirac_prod]
  change fieldPair v = ((((I01.fieldCompanionKernel (framed v.2.1.1.1)).map (paintSample (frame v.2.1.1.1) v.2.1.1)).map Prod.fst).map (Prod.mk v.2.1))
  rw [Measure.map_map measurable_fst hp, Measure.map_map measurable_prodMk_left (measurable_fst.comp hp)]
  rfl

theorem fieldPair_measurable : Measurable fieldPair := by
  have : fieldPair = ⇑((Kernel.deterministic (fun v : Input => v.2.1) (by fun_prop)) ×ₖ signedKernel) := funext fieldPair_eq
  rw [this]; exact Kernel.measurable _

/-- **Test (D), densities**: the same kernel q serves. -/
theorem exploration_density {Λ : Measure Input} [SFinite Λ] {q : Kernel Input Data} (h : IsExploration q Λ) {g : Sphered → ℝ≥0∞}
    (hg : Measurable g) : IsExploration q (Λ.withDensity fun v => g v.2.1) := by
  have hq := h.markov
  have hgv : Measurable fun v : Input => g v.2.1 := hg.comp measurable_snd.fst
  have hac : Λ.withDensity (fun v => g v.2.1) ≪ Λ := withDensity_absolutelyContinuous _ _
  have hd : (Λ.withDensity fun v => g v.2.1) ⊗ₘ q = (Λ ⊗ₘ q).withDensity fun r => g r.1.2.1 := Measure.withDensity_compProd hgv
  have hbind : (Λ.withDensity fun v => g v.2.1).bind q ≪ Λ.bind q := by
    rw [← Measure.snd_compProd, ← Measure.snd_compProd]
    exact (hac.compProd_left q).map measurable_snd
  have hG : ∀ {C : Type} [MeasurableSpace C], Measurable fun c : Sphered × C => g c.1 := @fun C _ => hg.comp measurable_fst
  have ha : Measurable fun D : Data => (alone D.1).1 := alone_measurable
  refine ⟨hq,?_,fun n => birth_mono (hbind.map ha) (h.charts n),h.root.mono_ac (hbind.map measurable_fst.fst),?_,(hac.compProd_left q).ae_le h.shown⟩
  · have h1 := map_density (μ := Λ ⊗ₘ q) (f := fun r : Input × Data => (r.1.2.1,r.2.1.1.1))
      (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst) (hG (C := S10.AuxiliaryField))
    rw [hd]
    refine h1.trans ?_
    rw [h.field]
    refine (bind_density (κ := fieldPair) fieldPair_measurable.aemeasurable hgv (hG (C := S10.AuxiliaryField)) fun v => ?_).symm
    unfold fieldPair
    have hm : Measurable fun w => ((v.2.1,(paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × S10.AuxiliaryField) :=
      measurable_const.prodMk ((P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))).fst
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hG (C := S10.AuxiliaryField)) measurable_const)]
    exact ae_of_all _ fun w => rfl
  · have h1 := map_density (μ := Λ ⊗ₘ q) (f := fun r : Input × Data => (r.1.2.1,r.2))
      (measurable_fst.snd.fst.prodMk measurable_snd) (hG (C := Data))
    have h2 := map_density (μ := Λ ⊗ₘ q) (f := fun r : Input × Data => (r.1.2.1,r.2.1.1))
      (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst) (hG (C := Base))
    have hκ : AEMeasurable freshPair ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)) := by
      refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
      have h3 := h.root
      rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
      rwa [Measure.map_map measurable_snd (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst)]
    rw [hd]
    refine h1.trans ?_
    rw [h.fresh]
    refine (bind_density hκ (hG (C := Base)) (hG (C := Data)) fun e => ?_).symm.trans ?_
    · have hm : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
      unfold freshPair
      rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hG (C := Data)) measurable_const)]
      exact ae_of_all _ fun s => rfl
    · rw [← h2]; rfl

/-- The clause passes to all densities which read marked sphere and height. -/
theorem HasExploration.density {Λ : Measure Input} [SFinite Λ] (h : HasExploration Λ) {g : Sphered → ℝ≥0∞} (hg : Measurable g) :
    HasExploration (Λ.withDensity fun v => g v.2.1) := h.imp fun _ hq => exploration_density hq hg

end CriticalFK.K13
#print axioms CriticalFK.K13.HasExploration.density
