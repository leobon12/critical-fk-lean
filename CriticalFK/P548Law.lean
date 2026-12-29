import CriticalFK.P545Surface
import CriticalFK.P705Fields

/-! P548: joint laws of a reading of the real field and of the passage profiles in a compact set, and three ways to
pass their null sets from one experiment to the next. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

section Abstract
variable {A B F Y Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace F] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- Equal kernels, and one law of the condition has fewer null sets. -/
theorem kernel_ac [StandardBorelSpace Y] [Nonempty Y] {S : Measure A} [IsFiniteMeasure S] {R : Measure B}
    [IsFiniteMeasure R] {f : A → F} (hf : AEMeasurable f S) {f' : B → F} (hf' : AEMeasurable f' R) {u : A → Y}
    (hu : AEMeasurable u S) {u' : B → Y} (hu' : AEMeasurable u' R)
    (hk : condDistrib u' f' R =ᵐ[R.map f'] condDistrib u f S) (hac : S.map f ≪ R.map f') :
    S.map (fun a => (f a,u a)) ≪ R.map (fun b => (f' b,u' b)) := by
  rw [← compProd_map_condDistrib hf hu, ← compProd_map_condDistrib hf' hu', Measure.compProd_congr hk]
  exact hac.compProd_left _

theorem compProd_zero {μ : Measure A} [SFinite μ] {κ : Kernel A Y} [IsSFiniteKernel κ] {s : Set (A × Y)}
    (hs : MeasurableSet s) : (μ ⊗ₘ κ) s = 0 ↔ ∀ᵐ a ∂μ, κ a (Prod.mk a ⁻¹' s) = 0 := by
  rw [Measure.compProd_apply hs, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)]
  rfl

/-- Equal kernels along a coupling of the two inputs, with equal readings of the inputs. -/
theorem coupling_ac {V V' : Type*} [MeasurableSpace V] [MeasurableSpace V'] {ν : Measure V} [SFinite ν]
    {ν' : Measure V'} [SFinite ν'] {k : Kernel V Y} [IsSFiniteKernel k] {k' : Kernel V' Y} [IsSFiniteKernel k']
    {g : V → Z} (hg : Measurable g) {g' : V' → Z} (hg' : Measurable g') {Q : Measure (V × V')}
    (h1 : Q.map Prod.fst ≪ ν) (h2 : ν' ≪ Q.map Prod.snd)
    (h : ∀ᵐ q ∂Q, g q.1 = g' q.2 ∧ k q.1 = k' q.2) :
    (ν' ⊗ₘ k').map (Prod.map g' id) ≪ (ν ⊗ₘ k).map (Prod.map g id) := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply (hg.prodMap measurable_id) hN] at h0
  rw [Measure.map_apply (hg'.prodMap measurable_id) hN]
  have h3 := (compProd_zero ((hg.prodMap measurable_id) hN)).1 h0
  refine (compProd_zero ((hg'.prodMap measurable_id) hN)).2 ?_
  have h4 := ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le h3)
  refine h2.ae_le ((ae_map_iff measurable_snd.aemeasurable
    ((Kernel.measurable_kernel_prodMk_left ((hg'.prodMap measurable_id) hN)) (measurableSet_singleton 0))).2 ?_)
  filter_upwards [h4, h] with q a ⟨b, c⟩
  change k' q.2 {y | (g' q.2,y) ∈ N} = 0
  rw [← b, ← c]
  exact a

end Abstract

variable {Ω : Type} [MeasurableSpace Ω]

/-- Passage profiles of all tests with support in K, for the cost unit 0, in the chart of the three marks. -/
def surfaceProf (K : Set ℂ) (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) : ℕ → ℝ≥0∞ × ℝ≥0∞ :=
  P545.costOf (restrictProfiles K (surfaceProfiles .marks y T ω))

/-- Joint law of a reading φ of the real field and of the profiles in K. -/
def readLaw {Z : Type} [MeasurableSpace Z] (φ : PlaneField → Z) (K : Set ℂ) (y : RawSurfaceData Ω) (T : CostUnits) :
    Measure (Z × (ℕ → ℝ≥0∞ × ℝ≥0∞)) :=
  (surfaceLaw .marks y).map fun s => (φ (inputFields .marks (fieldInput y s)).1,surfaceProf K y T s.1)

def costPart (w : LocalProfiles) : ℕ → ℝ≥0∞ × ℝ≥0∞ := fun j => (w j).1

theorem costPart_measurable : Measurable costPart := by unfold costPart; fun_prop

theorem fieldInput_aem (hi : FieldInputMeasurable) {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    IsProbabilityMeasure (surfaceLaw .marks y) ∧ AEMeasurable (fieldInput y) (surfaceLaw .marks y) :=
  ⟨(hi κ Ω y hy .marks (by decide)).1,(hi κ Ω y hy .marks (by decide)).2.2.1⟩

theorem inputFields_meas : Measurable (inputFields .marks) :=
  P589.inputFields_measurable P589.gaugeTarget_measurable _

theorem profiles_measurable {y : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits y T) :
    Measurable (surfaceProfiles .marks y T) := (hl .marks).2.1

theorem surfaceProf_measurable (K : Set ℂ) {y : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits y T) :
    Measurable (surfaceProf K y T) :=
  P545.costOf_measurable.comp ((P704.restrictProfiles_measurable K).comp (profiles_measurable hl))

instance (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)] (T : CostUnits) (K : Set ℂ) (U : Window) :
    IsFiniteMeasure (profileExperiment .marks y T K U).joint := by unfold profileExperiment; infer_instance

/-- The joint law of input and profiles is the law of the input followed by the full kernel. -/
theorem joint_eq (hi : FieldInputMeasurable) {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y)
    {T : CostUnits} (hl : HasSurfaceLimits y T) (K : Set ℂ) (U : Window) :
    (surfaceLaw .marks y).map (fun s => (fieldInput y s,restrictProfiles K (surfaceProfiles .marks y T s.1) 0)) =
      fieldInputLaw .marks y ⊗ₘ (profileExperiment .marks y T K U).fullKernel 0 := by
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  have hZ : Measurable fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks y T s.1) :=
    (P704.restrictProfiles_measurable K).comp ((profiles_measurable hl).comp measurable_fst)
  have h0 : Measurable fun z : FieldInput × (ℕ → LocalProfiles) => (z.1,z.2 0) := by fun_prop
  have e : (profileExperiment .marks y T K U).fullKernel 0 =
      condDistrib (fun s => restrictProfiles K (surfaceProfiles .marks y T s.1) 0) (fieldInput y) (surfaceLaw .marks y) := by
    rw [S14.ProfileExperiment.fullKernel_of_finite]
    exact P701.condDistrib_eq (AEMeasurable.map_map_of_aemeasurable h0.aemeasurable (hX.prodMk hZ.aemeasurable))
  rw [e]
  exact (compProd_map_condDistrib hX ((measurable_pi_apply 0).comp hZ).aemeasurable).symm

theorem readLaw_eq (hi : FieldInputMeasurable) {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y)
    {T : CostUnits} (hl : HasSurfaceLimits y T) (K : Set ℂ) (U : Window) {Z : Type} [MeasurableSpace Z]
    {φ : PlaneField → Z} (hφ : Measurable φ) :
    readLaw φ K y T = ((fieldInputLaw .marks y ⊗ₘ (profileExperiment .marks y T K U).fullKernel 0).map
      (Prod.map (fun v => φ (inputFields .marks v).1) id)).map (Prod.map id costPart) := by
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  have hg : Measurable fun v => φ (inputFields .marks v).1 := hφ.comp (measurable_fst.comp inputFields_meas)
  have hZ : Measurable fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks y T s.1) 0 :=
    (measurable_pi_apply 0).comp ((P704.restrictProfiles_measurable K).comp ((profiles_measurable hl).comp measurable_fst))
  rw [← joint_eq hi hy hl K U, Measure.map_map (measurable_id.prodMap costPart_measurable) (hg.prodMap measurable_id),
    AEMeasurable.map_map_of_aemeasurable
      ((measurable_id.prodMap costPart_measurable).comp (hg.prodMap measurable_id)).aemeasurable
      (hX.prodMk hZ.aemeasurable)]
  rfl

/-- From an ordinary extraction to the surface which carries it: also where the density vanishes. -/
theorem free_ac (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hE : P705.BothColours) (h87 : P8_7_actual)
    {Ω' : Type} [MeasurableSpace Ω'] {x : OrdinaryData Ω'} (hx : IsOrdinaryExtraction x) {y : RawSurfaceData Ω}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) {T : CostUnits} (hT : T.Positive) (hl : HasSurfaceLimits y T)
    {ξ : ℝ} {i : ℤ} {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hid : x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),
        surfacePassage .marks y T ω))).withDensity fun v => w v.1)
    {K : Set ℂ} (hK : IsCompact K) {Z : Type} [MeasurableSpace Z] {φ : PlaneField → Z} (hφ : Measurable φ) :
    readLaw φ K y T ≪ x.law.map fun ω => (φ (x.field ω),P545.readK K (ordinaryProfiles x ξ i ω)) := by
  have hC := P513.FieldCompanionExtension_of hS hU
  have hi := P545.fieldInputs hS hU
  have : IsMarkovKernel fieldCompanionKernel := hC.1
  have : IsProbabilityMeasure x.law := hx.2.1
  obtain ⟨hp, hX⟩ := fieldInput_aem hi hy
  have hfld := P519.fields_measurable x hx
  have hprofx := P519.OrdinaryProfilesMeasurable_of Ω' x hx ξ i
  let G : PassageProfiles → PassageProfiles := fun p =>
    (fun j => p.1 (supportCoordinate K j),fun j => p.2 (supportCoordinate K j))
  have hG : Measurable G := by fun_prop
  let H : PassageProfiles → ℕ → ℝ≥0∞ × ℝ≥0∞ := fun p j => (p.1 j,p.2 j)
  have hH : Measurable H := by fun_prop
  have hM := P513.fieldLaw_eq x hx.2.2.2.1
  have hOprob : IsProbabilityMeasure (ordinaryFieldLaw x) := by rw [hM]; infer_instance
  have hfst : (ordinaryFieldLaw x).map Prod.fst = x.law := by
    rw [hM]; exact Measure.fst_compProd _ _
  have hpg : Measurable fun s : Ω × S10.WallSample => surfaceProfiles .marks y T s.1 :=
    (profiles_measurable hl).comp measurable_fst
  have hsp : Measurable fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1) :=
    hG.comp ((P705.surfacePassage_measurable hl).comp measurable_fst)
  have hk := P545.condDistrib_push ((P704.restrictProfiles_measurable K).comp hpg).aemeasurable hX
    (inputFields_meas.comp_aemeasurable hX) P545.passOf_measurable
    ((h87 .free Ω y T hy hs hT hl .marks (by decide)).1 K hK)
  obtain ⟨h1, -⟩ := P705.transfer_offset hC hx hy hl hw hid hG hk
  have h2 := P705.fields_ac hS hU hE hx hy
  have h3 := kernel_ac (inputFields_meas.comp_aemeasurable hX) hfld.aemeasurable hsp.aemeasurable
    (hG.comp (hprofx.comp measurable_fst)).aemeasurable h1 h2
  have hq : Measurable fun q : (PlaneField × S10.AuxiliaryField) × PassageProfiles => (φ q.1.1,H q.2) :=
    (hφ.comp measurable_fst.fst).prodMk (hH.comp measurable_snd)
  have h4 := h3.map hq
  rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable ((inputFields_meas.comp_aemeasurable hX).prodMk hsp.aemeasurable),
    Measure.map_map hq (hfld.prodMk (hG.comp (hprofx.comp measurable_fst)))] at h4
  refine Measure.AbsolutelyContinuous.trans (Eq.absolutelyContinuous rfl) (h4.trans (Eq.absolutelyContinuous ?_))
  have hfx : Measurable x.field := P519.field_measurable x hx.2.2.2.1 hx.2.2.2.2.1
  have hr : Measurable fun ω => (φ (x.field ω),P545.readK K (ordinaryProfiles x ξ i ω)) :=
    (hφ.comp hfx).prodMk ((P545.readK_measurable K).comp hprofx)
  rw [← hfst, Measure.map_map hr measurable_fst]
  rfl

end CriticalFK.P548
