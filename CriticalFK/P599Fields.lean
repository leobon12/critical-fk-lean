import CriticalFK.P599Kernel
import CriticalFK.P599Repair
import CriticalFK.P589Charts
import CriticalFK.P705Paint

/-! The full input law of a surface and its profile kernels, read from the law of the embedded input
alone. The added field is drawn from state and loops, so it does not change the profile laws. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P599
open I01

/-- The kernel of the added field, on the embedded input. -/
def fieldKernel (g : ReadChart) : Kernel SurfaceInput S10.WallSample :=
  (P705.paintedKernel g).comap (fun v => v.2.1.1) (by fun_prop)

section One
variable {Ω : Type} [MeasurableSpace Ω]

theorem companion_markov (hF : FieldInputMeasurable) (κ : SurfaceKind) (x : RawSurfaceData Ω)
    (hx : IsSurface κ x) (g : ReadChart) (hg : g ≠ .finite) : IsMarkovKernel fieldCompanionKernel := by
  have hp := (hF κ Ω x hx g hg).1
  by_cases h : ∃ K, FieldCompanionKernelSpec K
  · have : fieldCompanionKernel = h.choose := by unfold fieldCompanionKernel; rw [dite_eq_left h]
    rw [this]; exact h.choose_spec.1
  · exfalso
    have h0 : fieldCompanionKernel = 0 := by unfold fieldCompanionKernel; rw [dite_eq_right h]
    have h1 : surfaceLaw g x = 0 := by
      have : (fun ω => (fieldCompanionKernel (gaugeTarget g (x.sphere ω).1)).map (Prod.mk ω)) =
          fun _ => (0 : Measure (Ω × S10.WallSample)) := by funext ω; simp [h0]
      unfold surfaceLaw plainSurfaceLaw
      rw [this, Measure.bind_const, smul_zero, Measure.map_zero]
    exact (IsProbabilityMeasure.ne_zero (surfaceLaw g x)) h1

variable [IsMarkovKernel fieldCompanionKernel]

instance (g : ReadChart) : IsMarkovKernel (fieldKernel g) := by unfold fieldKernel; infer_instance

/-- The kernel of the added field on the sample space. -/
def sampleKernel (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere) :
    Kernel Ω S10.WallSample :=
  (P705.paintedKernel g).comap x.sphere hs

instance (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere) :
    IsMarkovKernel (sampleKernel g x hs) := by unfold sampleKernel; infer_instance

theorem surfaceLaw_eq (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere)
    [IsProbabilityMeasure x.primary.law] :
    surfaceLaw g x = x.primary.law ⊗ₘ sampleKernel g x hs :=
  P705.surfaceLaw_painted g x hs

theorem fieldInputLaw_eq (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere)
    [IsProbabilityMeasure x.primary.law] (hφ : AEMeasurable (surfaceInput x) x.primary.law) :
    fieldInputLaw g x = x.primary.law.map (surfaceInput x) ⊗ₘ fieldKernel g := by
  unfold fieldInputLaw
  rw [surfaceLaw_eq g x hs]
  exact map_compProd_pull _ _ (fieldKernel g) hφ (ae_of_all _ fun ω => rfl)

/-- The law of all profiles in K given the embedded input. -/
def profileKernel (x : RawSurfaceData Ω) [IsFiniteMeasure x.primary.law] (g : ReadChart)
    (T : CostUnits) (K : Set ℂ) : Kernel SurfaceInput SurfaceProfiles :=
  condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x) x.primary.law

instance (x : RawSurfaceData Ω) [IsFiniteMeasure x.primary.law] (g : ReadChart) (T : CostUnits)
    (K : Set ℂ) : IsMarkovKernel (profileKernel x g T K) := by unfold profileKernel; infer_instance

omit [IsMarkovKernel fieldCompanionKernel] in
theorem restrictProfiles_measurable (K : Set ℂ) : Measurable (restrictProfiles K) := by
  unfold restrictProfiles; fun_prop

/-- One coordinate of a law of profiles, as a probability. -/
def unitLaws (π : ProbabilityMeasure SurfaceProfiles) :
    S14.KernelVector ℕ (fun _ => LocalProfiles) := fun a =>
  ⟨(π : Measure SurfaceProfiles).map fun p => p a,
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply a).aemeasurable).2 inferInstance⟩

omit [IsMarkovKernel fieldCompanionKernel] in
theorem unitLaws_measurable : Measurable unitLaws := by
  refine measurable_pi_iff.2 fun a => Measurable.subtype_mk ?_
  exact (Measure.measurable_map (fun p : SurfaceProfiles => p a) (measurable_pi_apply a)).comp measurable_subtype_coe

theorem joint_eq (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere)
    [IsProbabilityMeasure x.primary.law] (hφ : AEMeasurable (surfaceInput x) x.primary.law)
    (T : CostUnits) (hz : Measurable (surfaceProfiles g x T)) (K : Set ℂ) (U : Window) :
    (profileExperiment g x T K U).joint =
      fieldInputLaw g x ⊗ₘ (profileKernel x g T K).comap Prod.fst measurable_fst := by
  have hz' : Measurable fun ω => restrictProfiles K (surfaceProfiles g x T ω) :=
    (restrictProfiles_measurable K).comp hz
  have h1 := map_compProd_pull x.primary.law (sampleKernel g x hs)
    ((fieldKernel g).comap (Prod.fst : SurfaceInput × SurfaceProfiles → _) measurable_fst)
    (hφ.prodMk hz'.aemeasurable) (ae_of_all _ fun ω => rfl)
  rw [← compProd_map_condDistrib hφ hz'.aemeasurable] at h1
  have h2 := extra_variable (x.primary.law.map (surfaceInput x)) (profileKernel x g T K) (fieldKernel g)
  rw [fieldInputLaw_eq g x hs hφ, ← h2]
  refine Eq.trans ?_ (congrArg (Measure.map fun t : (SurfaceInput × SurfaceProfiles) × S10.WallSample =>
    ((t.1.1,t.2),t.1.2)) h1)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)]
  · change (surfaceLaw g x).map _ = _
    rw [surfaceLaw_eq g x hs]; rfl
  · refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    have hq : Measure.QuasiMeasurePreserving Prod.fst (x.primary.law ⊗ₘ sampleKernel g x hs)
        x.primary.law := ⟨measurable_fst,by
      have := Measure.fst_compProd x.primary.law (sampleKernel g x hs)
      rw [Measure.fst] at this; rw [this]⟩
    exact (hφ.prodMk hz'.aemeasurable).comp_quasiMeasurePreserving hq

/-- The kernel vector of the experiment is read from the profile kernel at the embedded input. -/
theorem vector_eq (g : ReadChart) (x : RawSurfaceData Ω) (hs : Measurable x.sphere)
    [IsProbabilityMeasure x.primary.law] (hφ : AEMeasurable (surfaceInput x) x.primary.law)
    (T : CostUnits) (hz : Measurable (surfaceProfiles g x T)) (K : Set ℂ) (U : Window) :
    ∀ᵐ v ∂fieldInputLaw g x, (profileExperiment g x T K U).vector v =
      unitLaws ⟨profileKernel x g T K v.1,inferInstance⟩ := by
  have : IsProbabilityMeasure (x.primary.law.map (surfaceInput x)) :=
    (Measure.isProbabilityMeasure_map_iff hφ).2 inferInstance
  have hp : IsProbabilityMeasure (fieldInputLaw g x) := by
    rw [fieldInputLaw_eq g x hs hφ]; infer_instance
  let D := profileExperiment g x T K U
  let k : Kernel FieldInput SurfaceProfiles := (profileKernel x g T K).comap Prod.fst measurable_fst
  have hj : D.joint = fieldInputLaw g x ⊗ₘ k := joint_eq g x hs hφ T hz K U
  have hf : IsProbabilityMeasure D.joint := by rw [hj]; infer_instance
  have hfst : D.joint.map Prod.fst = fieldInputLaw g x := by
    rw [hj]; exact Measure.fst_compProd _ _
  have ha : ∀ a, ∀ᵐ v ∂fieldInputLaw g x, D.fullKernel a v = (k v).map fun p => p a := fun a => by
    have he : D.joint.map (fun z => (z.1,z.2 a)) = D.joint.map Prod.fst ⊗ₘ k.map (fun p => p a) := by
      rw [hfst, Measure.compProd_map (measurable_pi_apply a), ← hj]; rfl
    have := condDistrib_ae_eq_of_measure_eq_compProd (μ := D.joint) (X := Prod.fst)
      (Y := fun z => z.2 a) measurable_fst.aemeasurable
      ((measurable_pi_apply a).comp measurable_snd).aemeasurable he
    rw [hfst] at this
    filter_upwards [this] with v hv
    rw [D.fullKernel_of_finite a, hv, Kernel.map_apply _ (measurable_pi_apply a)]
  filter_upwards [ae_all_iff.2 ha] with v hv
  funext a
  exact Subtype.ext (hv a)

end One

end CriticalFK.P599
