import CriticalFK.P557Family
import CriticalFK.P705Target
import CriticalFK.P599Fields
import CriticalFK.P539Positive

/-! P1602: the view of an input in a chart is a Borel function; statements about the profiles pass from the chart `marks`,
third mark red, to the chart `sphere` (`FrameKernels`, `EvenRed`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open I01

/-! Places in a chart. -/

/-- The compact set with the code p. -/
def codeSet (p : ℕ → Bool) : Set ST1.Sphere := {z | ∀ i, z ∈ ballUnion i → p i = true}

theorem ballUnion_open (i : ℕ) : IsOpen (ballUnion i) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- "The image of the coded set meets B" is a Borel condition on map and code. -/
theorem image_meets_measurable {X : Type*} [MeasurableSpace X] {f : X → C(ST1.Sphere,ST1.Sphere)} (hf : Measurable f)
    {p : X → ℕ → Bool} (hp : Measurable p) {B : Set ST1.Sphere} (hB : IsOpen B) :
    MeasurableSet {x | (f x '' codeSet (p x) ∩ B).Nonempty} := by
  obtain ⟨F, hF, -, hU, -⟩ := hB.exists_iUnion_isClosed
  let K : Finset ℕ → Set ST1.Sphere := fun S => ⋂ i ∈ S, (ballUnion i)ᶜ
  have hK : ∀ S, IsCompact (K S) := fun S =>
    (isClosed_biInter fun i _ => (ballUnion_open i).isClosed_compl).isCompact
  have key : {x | (f x '' codeSet (p x) ∩ B).Nonempty} = ⋃ m, ⋂ S : Finset ℕ,
      ({x | ∀ i ∈ S, p x i = false}ᶜ ∪ (f ⁻¹' {g | MapsTo g (K S) (F m)ᶜ})ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hb⟩
      rw [← hU] at hb
      obtain ⟨m, hm⟩ := mem_iUnion.1 hb
      refine ⟨m, fun S => ?_⟩
      by_cases h : ∀ i ∈ S, p x i = false
      · refine Or.inr fun hc => hc (x := z) (mem_iInter₂.2 fun i hi hzi => ?_) hm
        have := hz i hzi
        rw [h i hi] at this; exact Bool.false_ne_true this
      · exact Or.inl h
    · rintro ⟨m, hm⟩
      have hs : IsCompact (f x ⁻¹' F m) := ((hF m).preimage (f x).continuous).isCompact
      obtain ⟨z, hz, hz'⟩ := hs.inter_iInter_nonempty (fun i : {i // p x i = false} => (ballUnion i.1)ᶜ)
        (fun i => (ballUnion_open i.1).isClosed_compl) fun u => by
          rcases hm (u.image Subtype.val) with h | h
          · refine absurd (fun i hi => ?_) h
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
            exact j.2
          · simp only [MapsTo, not_forall, mem_compl_iff, not_not] at h
            obtain ⟨z, hz, hz'⟩ := h
            refine ⟨z, hz', mem_iInter₂.2 fun i hi => mem_iInter₂.1 hz i.1 (Finset.mem_image_of_mem _ hi)⟩
      refine ⟨f x z, ⟨z, fun i hi => ?_, rfl⟩, hU ▸ mem_iUnion.2 ⟨m, hz⟩⟩
      by_contra hc
      exact mem_iInter.1 hz' ⟨i, by simpa using hc⟩ hi
  rw [key]
  refine .iUnion fun m => .iInter fun S => MeasurableSet.union (MeasurableSet.compl ?_) (MeasurableSet.compl ?_)
  · have : {x | ∀ i ∈ S, p x i = false} = ⋂ i ∈ S, {x | p x i = false} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter S fun i _ => (measurable_pi_iff.1 hp i) (measurableSet_singleton false)
  · exact hf (ContinuousMap.isOpen_setOf_mapsTo (hK S) (hF m).isOpen_compl).measurableSet

theorem gaugeCode_measurable (g : ReadChart) : Measurable fun s : S09.SphereMarked => (P589.homeoCode (gaugeMap g s.1)).val := by
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  by_cases hg : g = .marks
  · simpa [gaugeMap, hg, S16.prescribedNormalization, P589.homeoCode, Function.comp_def] using
      P49.measurable_normalizingMap_inverse.comp
        ((measurable_snd.comp measurable_fst : Measurable fun s : S09.SphereMarked => s.1.2).prodMk measurable_const)
  · simp [gaugeMap, hg, P589.homeoCode]

theorem chartCells_measurable (g : ReadChart) : Measurable (chartCells g) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h := image_meets_measurable ((gaugeCode_measurable g).comp (by fun_prop : Measurable fun v : SurfaceInput => v.2.1.1))
    (p := fun v : SurfaceInput => v.2.2 a) (by fun_prop) (ballUnion_open i)
  convert h using 1
  ext v
  simp only [chartCells, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
  rfl

theorem chartBlue_measurable (g : ReadChart) : MeasurableSet {s : S09.SphereMarked | chartBlue g s} := by
  by_cases hg : g = .marks
  · have : {s : S09.SphereMarked | chartBlue g s} = {s | markBlue s} := by ext; simp [chartBlue, hg, markBlue]
    rw [this]; exact P589.Colours.markBlue_measurable
  · have hm : Measurable fun s : S09.SphereMarked => (((s.1.1,fun _ => pt 0),s.2) : S09.SphereMarked) := by fun_prop
    have : {s : S09.SphereMarked | chartBlue g s} =
        (fun s : S09.SphereMarked => (((s.1.1,fun _ => pt 0),s.2) : S09.SphereMarked)) ⁻¹' {s | markBlue s} := by
      ext; simp [chartBlue, hg, markBlue]
    rw [this]; exact hm P589.Colours.markBlue_measurable

theorem viewOf_measurable (g : ReadChart) : Measurable (viewOf g) := by
  have hb : Measurable fun v : SurfaceInput => decide (chartBlue g v.2.1.1) := by
    refine measurable_to_bool ?_
    convert (by fun_prop : Measurable fun v : SurfaceInput => v.2.1.1) (chartBlue_measurable g) using 1
    ext v; simp
  exact (((P589.gaugeTarget_measurable g).comp (by fun_prop)).prodMk
    ((((P589.Colours.gaugeLoop_measurable g).comp (by fun_prop)).prodMk hb).prodMk (by fun_prop))).prodMk
      (measurable_fst.prodMk (chartCells_measurable g))

theorem viewOf_marks (v : SurfaceInput) : (viewOf .marks v).1 = markedTarget v.2.1.1 v.2.1.2 :=
  Prod.ext rfl (Prod.ext (Prod.ext rfl (decide_eq_decide.2 (by simp [chartBlue, markBlue]))) rfl)

theorem redSet_measurable : MeasurableSet {v : ST3.Loop × ST1.Sphere | v.2 ∈ S08.sideDomain v.1 true} := by
  have h : Measurable fun v : ST3.Loop × ST1.Sphere => (((v.1,true),v.2) : (ST3.Loop × Bool) × ST3.Sphere) := by fun_prop
  exact h P170.measurableSet_side

theorem redMass_measurable : Measurable redMass := by
  let a : Kernel MarkedTarget ST1.Sphere := ⟨fun w => w.1.1.2, P49.state_area_measurable.comp
    (by fun_prop : Measurable fun w : MarkedTarget => w.1.1)⟩
  have ha : IsMarkovKernel a := ⟨fun w => (w.1.1.2).2⟩
  have hs : MeasurableSet {v : MarkedTarget × ST1.Sphere | v.2 ∈ S08.sideDomain v.1.2.1.1 true} :=
    (by fun_prop : Measurable fun v : MarkedTarget × ST1.Sphere => (v.1.2.1.1,v.2)) redSet_measurable
  exact Kernel.measurable_kernel_prodMk_left (κ := a) hs

theorem thirdRed_measurable : MeasurableSet thirdRed :=
  (by fun_prop : Measurable fun E : EmbeddedPart => (E.1.1.2.1,E.1.1.1.2 2)) redSet_measurable

theorem redInput_measurable : MeasurableSet {v : SurfaceInput | v.2 ∈ thirdRed} := measurable_snd thirdRed_measurable

theorem onRed_measurable : MeasurableSet {v : FieldInput | P557.onRed v} := measurable_fst redInput_measurable

/-- `ae_map_iff` for a set which is measurable up to a null set. -/
theorem ae_map_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ)
    {p : Y → Prop} (hp : NullMeasurableSet {y | p y} (μ.map f)) : (∀ᵐ y ∂μ.map f, p y) ↔ ∀ᵐ x ∂μ, p (f x) := by
  have e : μ.map f {y | ¬ p y} = μ {x | ¬ p (f x)} := Measure.map_apply₀ hf hp.compl
  rw [ae_iff, ae_iff, e]

/-! From one frame to the other. -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The red side has positive area. -/
theorem red_positive (h9 : S08.P5_9) {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ v ∂I01.inputLaw x, redMass (viewOf .sphere v).1 ≠ 0 := by
  have h : ∀ᵐ z ∂pairContinuumClass, (z.1.1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain z.1.2.1 true) ≠ 0 := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun z : S09.SphereMarked =>
      (z.1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain z.2.1 true) ≠ 0) (ae_restrict_of_ae ?_)
    filter_upwards [P192.marked_is_loop, P192.marked_of_sample (P192.loops_two_sided h9)] with z h1 h2
    obtain ⟨i, hi⟩ := h1
    rw [← hi]
    exact ((P192.two_sided_facts (h2 i)).2.2 true).ne'
  have h1 := ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h)
  have hs : MeasurableSet {v : SurfaceInput | redMass (viewOf .sphere v).1 ≠ 0} :=
    (redMass_measurable.comp (measurable_fst.comp (viewOf_measurable .sphere))) (measurableSet_singleton 0).compl
  refine (ae_map_iff (P589.SurfaceInputMeasurable_of .free Ω x hx).2 hs).2 (h1.mono fun ω hω => ?_)
  have e : (viewOf .sphere (surfaceInput x ω)).1.2.1.1 = (x.sphere ω).2.1 := by
    change (x.sphere ω).2.1.map (gaugeMap .sphere (x.sphere ω).1) = _
    simp [gaugeMap, P38.loop_map_refl]
  change ((viewOf .sphere (surfaceInput x ω)).1.1.1.2 : Measure ST1.Sphere)
    (S08.sideDomain (viewOf .sphere (surfaceInput x ω)).1.2.1.1 true) ≠ 0
  rw [e]
  simpa [viewOf, gaugeTarget, surfaceInput, embeddedPart] using hω

/-- The law of the view `sphere` and the law of the view `marks` on the event "third mark red" have the same null sets. -/
theorem frame_ac (h9 : S08.P5_9) {x : RawSurfaceData Ω} (hx : IsSurface .free x) (he : EvenRed (I01.inputLaw x)) :
    (I01.inputLaw x).map (viewOf .sphere) ≪ ((I01.inputLaw x).restrict {v | v.2 ∈ thirdRed}).map (viewOf .marks) ∧
    ((I01.inputLaw x).restrict {v | v.2 ∈ thirdRed}).map (viewOf .marks) ≪ (I01.inputLaw x).map (viewOf .sphere) := by
  have hm : Measurable fun w : View => redMass w.1 := redMass_measurable.comp measurable_fst
  rw [← he]
  refine ⟨withDensity_absolutelyContinuous' hm.aemeasurable ?_, withDensity_absolutelyContinuous _ _⟩
  exact (ae_map_iff (viewOf_measurable _).aemeasurable (hm (measurableSet_singleton 0).compl)).2 (red_positive h9 hx)

/-- Input and profiles, when one kernel serves the chart g on the event E. -/
theorem view_joint {x : RawSurfaceData Ω} (hx : IsSurface .free x) {T : CostUnits} (hl : HasSurfaceLimits x T)
    [IsFiniteMeasure x.primary.law] {Ψ : Kernel View SurfaceProfiles} [IsMarkovKernel Ψ] {g : ReadChart} {E : Set SurfaceInput}
    (hE : MeasurableSet E) (h : ∀ᵐ v ∂I01.inputLaw x, v ∈ E →
      condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law v = Ψ (viewOf g v))
    {G : Set SurfaceProfiles} (hG : MeasurableSet G) :
    x.primary.law {ω | surfaceInput x ω ∈ E ∧ surfaceProfiles g x T ω ∈ G} =
      ∫⁻ u, Ψ u G ∂((I01.inputLaw x).restrict E).map (viewOf g) := by
  have hX := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hY := (hl g).2.1
  have h1 := congrArg (fun m => m (E ×ˢ G)) (compProd_map_condDistrib hX hY.aemeasurable (μ := x.primary.law))
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY.aemeasurable) (hE.prod hG),
    Measure.compProd_apply_prod hE hG] at h1
  rw [lintegral_map (Kernel.measurable_coe _ hG) (viewOf_measurable g)]
  refine Eq.trans (Eq.trans rfl h1.symm) (lintegral_congr_ae ((ae_restrict_iff' hE).2 ?_))
  exact h.mono fun v hv hvE => congrArg (fun m : Measure SurfaceProfiles => m G) (hv hvE)

/-- What holds for the profiles in the chart `marks` while the third mark is red holds in the chart `sphere`. -/
theorem to_sphere (hf : P557.FrameKernels) (h9 : S08.P5_9) {x : RawSurfaceData Ω} (hx : IsSurface .free x) {T : CostUnits}
    (hT : T.Positive) (hl : HasSurfaceLimits x T) (he : EvenRed (I01.inputLaw x)) {G : Set SurfaceProfiles}
    (hG : MeasurableSet G)
    (h : ∀ᵐ ω ∂x.primary.law, (surfaceInput x ω).2 ∈ thirdRed → surfaceProfiles .marks x T ω ∈ G) :
    ∀ᵐ ω ∂x.primary.law, surfaceProfiles .sphere x T ω ∈ G := by
  have := (P589.SurfaceInputMeasurable_of .free Ω x hx).1
  obtain ⟨Ψ, hΨ, hk⟩ := hf Ω x T hx hT hl he
  have h1 := view_joint hx hl redInput_measurable ((hk .marks (by decide)).mono fun v hv hr => hv fun _ => hr) hG.compl
  have h2 := view_joint hx hl MeasurableSet.univ
    ((hk .sphere (by decide)).mono fun v hv _ => hv (by rintro ⟨⟩)) hG.compl
  have h3 := h1.symm.trans (measure_mono_null (fun ω hω => fun hc => hω.2 (hc hω.1)) (ae_iff.1 h))
  have h4 := (frame_ac h9 hx he).1.ae_le ((lintegral_eq_zero_iff (Kernel.measurable_coe _ hG.compl)).1 h3)
  rw [Measure.restrict_univ, (lintegral_eq_zero_iff (Kernel.measurable_coe _ hG.compl)).2 h4] at h2
  refine ae_iff.2 (Eq.trans ?_ h2)
  congr 1
  ext ω; simp

/-- Small probabilities in the chart `sphere` are small in the chart `marks`, third mark red, uniformly over all
extractions with the same input law. -/
theorem to_marks (hf : P557.FrameKernels) (h9 : S08.P5_9) {x₀ : RawSurfaceData Ω} (hx₀ : IsSurface .free x₀)
    (he : EvenRed (I01.inputLaw x₀)) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
      (T : CostUnits), IsSurface .free x → T.Positive → HasSurfaceLimits x T → I01.inputLaw x = I01.inputLaw x₀ →
      ∀ G : Set SurfaceProfiles, MeasurableSet G → x.primary.law {ω | surfaceProfiles .sphere x T ω ∈ G} ≤ η →
        x.primary.law {ω | (surfaceInput x ω).2 ∈ thirdRed ∧ surfaceProfiles .marks x T ω ∈ G} ≤ δ := by
  have hin0 := P589.SurfaceInputMeasurable_of .free Ω x₀ hx₀
  have hpr0 := hin0.1
  have hΛ : IsProbabilityMeasure (I01.inputLaw x₀) := (Measure.isProbabilityMeasure_map_iff hin0.2).2 inferInstance
  have p3 : IsProbabilityMeasure ((I01.inputLaw x₀).map (viewOf .sphere)) :=
    (Measure.isProbabilityMeasure_map_iff (viewOf_measurable _).aemeasurable).2 inferInstance
  obtain ⟨η, hη, h⟩ := P557.small_mean (γ := ((I01.inputLaw x₀).restrict {v | v.2 ∈ thirdRed}).map (viewOf .marks))
    (by rw [Measure.map_apply (viewOf_measurable _) .univ, preimage_univ, Measure.restrict_apply_univ]; exact prob_le_one)
    (frame_ac h9 hx₀ he).2 hδ hδ'
  refine ⟨η, hη, fun Ω' _ x T hx hT hl e G hG hs => ?_⟩
  have := (P589.SurfaceInputMeasurable_of .free Ω' x hx).1
  obtain ⟨Ψ, hΨ, hk⟩ := hf Ω' x T hx hT hl (e ▸ he)
  refine (view_joint hx hl redInput_measurable ((hk .marks (by decide)).mono fun v hv hr => hv fun _ => hr) hG).le.trans ?_
  rw [e]
  refine h (fun u => Ψ u G) (Kernel.measurable_coe _ hG) (fun u => prob_le_one) ?_
  have h2 := view_joint hx hl MeasurableSet.univ ((hk .sphere (by decide)).mono fun v hv _ => hv (by rintro ⟨⟩)) hG
  rw [Measure.restrict_univ, e] at h2
  refine h2.symm.le.trans (le_trans (le_of_eq ?_) hs)
  congr 1
  ext ω; simp

end CriticalFK.P1602
