import CriticalFK.P705Readouts

/-! P705: `I01.OrdinaryKernelConversion` from the pieces (E), (W), (L), (B) of `P705Defs`, the companion surfaces, the
conversion for free surfaces and Proposition 8.7. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The two fields of a surface sample. -/
def surfaceFields (y : RawSurfaceData Ω) : Ω × S10.WallSample → PlaneField × S10.AuxiliaryField :=
  inputFields .marks ∘ fieldInput y

theorem marks_ne : ReadChart.marks ≠ ReadChart.finite := by simp

theorem inputFields_marks_measurable : Measurable (inputFields .marks) :=
  P589.inputFields_measurable P589.gaugeTarget_measurable .marks

theorem fieldInput_aemeasurable (hK : FieldCompanionExtension) {y : RawSurfaceData Ω} (hy : IsSurface .free y) :
    AEMeasurable (fieldInput y) (surfaceLaw .marks y) :=
  (P589.FieldInputMeasurable_of hK .free Ω y hy .marks marks_ne).2.2.1

theorem restricted_measurable (K : Set ℂ) {y : RawSurfaceData Ω} {T : CostUnits} (hy : HasSurfaceLimits y T) :
    Measurable fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks y T s.1) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun q => ?_
  exact ((measurable_pi_apply _).comp ((measurable_pi_apply l).comp (hy .marks).2.1)).comp measurable_fst

/-- Kernel of a readout of the passage profiles, given the fields. -/
def readKernel (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)] (T : CostUnits)
    (G : PassageProfiles → PassageProfiles) : Kernel (PlaneField × S10.AuxiliaryField) PassageProfiles :=
  condDistrib (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) (surfaceFields y) (surfaceLaw .marks y)

/-- The readout G has the kernel of the fields, and the kernel of the profiles Z given the full input reads it. -/
def ReadsKernel (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)] (T : CostUnits)
    (G : PassageProfiles → PassageProfiles) (Z : Ω × S10.WallSample → SurfaceProfiles) : Prop :=
  (∀ᵐ s ∂surfaceLaw .marks y,
    condDistrib (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) (fieldInput y) (surfaceLaw .marks y)
      (fieldInput y s) = readKernel y T G (inputFields .marks (fieldInput y s))) ∧
  ∀ᵐ v ∂fieldInputLaw .marks y,
    (condDistrib Z (fieldInput y) (surfaceLaw .marks y) v).map firstPassage = readKernel y T G (inputFields .marks v)

theorem readsKernel_of (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : RawSurfaceData Ω}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) [IsFiniteMeasure (surfaceLaw .marks y)] {T T' : CostUnits}
    (hT : T'.Positive)
    (hl : HasSurfaceLimits y T') {K : Set ℂ} (hKc : IsCompact K) {G : PassageProfiles → PassageProfiles}
    {H : SurfaceProfiles → SurfaceProfiles} (hH : Measurable H) {Z : Ω × S10.WallSample → SurfaceProfiles}
    (hZ : Z = H ∘ fun s => restrictProfiles K (surfaceProfiles .marks y T' s.1))
    (hG : (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) = firstPassage ∘ Z) :
    ReadsKernel y T G Z := by
  have hv := fieldInput_aemeasurable hK hy
  have hf := inputFields_marks_measurable
  have hR := restricted_measurable K hl
  have hZm : Measurable Z := hZ ▸ hH.comp hR
  have h1 := kernel_readout hv hR.aemeasurable hf (firstPassage_measurable.comp hH)
    ((h87 .free Ω y T' hy hs hT hl .marks marks_ne).1 K hKc)
  rw [Function.comp_assoc, ← hZ, ← hG] at h1
  refine ⟨h1, ?_⟩
  filter_upwards [kernel_on_law hv hf h1, condDistrib_comp hv hZm.aemeasurable firstPassage_measurable] with v h2 h3
  rw [← Kernel.map_apply _ firstPassage_measurable, ← h3, ← hG]
  exact h2

/-- Null sets of the auxiliary law are null for the auxiliary field of a surface. -/
theorem auxiliary_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    {p : S10.AuxiliaryField → Prop} (hp : ∀ᵐ J ∂S10.auxiliaryLaw, p J) :
    ∀ᵐ f ∂(surfaceLaw .marks y).map (surfaceFields y), p f.2 := by
  have hv := fieldInput_aemeasurable (P513.FieldCompanionExtension_of hC h6) hy
  have h1 := auxiliary_ac hC h6 hy
  have h2 : (surfaceLaw .marks y).map (fun s => s.2.1) = ((surfaceLaw .marks y).map (surfaceFields y)).map Prod.snd :=
    (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (inputFields_marks_measurable.comp_aemeasurable hv)).symm
  rw [h2] at h1
  exact ae_of_ae_map measurable_snd.aemeasurable (h1.ae_le hp)

theorem on_input (hK : FieldCompanionExtension) {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    {p : PlaneField × S10.AuxiliaryField → Prop} (hp : ∀ᵐ f ∂(surfaceLaw .marks y).map (surfaceFields y), p f) :
    ∀ᵐ v ∂fieldInputLaw .marks y, p (inputFields .marks v) := by
  have hf := inputFields_marks_measurable
  rw [surfaceFields, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (fieldInput_aemeasurable hK hy)] at hp
  exact ae_of_ae_map hf.aemeasurable hp

/-- The step inside the coupling: if the kernel ki of the second surface is a function of the fields on U wherever a
whole wall exists, so is the kernel km of the first one, at the zoomed fields. -/
theorem coupled_local {K : Set ℂ} {U : Window} {E G : Set S10.AuxiliaryField} (hEm : MeasurableSet E)
    (hGw : ∀ J ∈ G, ∀ J' ∈ G, S10.localField U J = S10.localField U J' →
      ∀ W, S10.Occurs (S10.walls false J) W → W.loop.trace ⊆ onSphere U →
        ∃ V, S10.Occurs (S10.walls false J') V ∧ S10.SameWall W V)
    {L1 L2 : Measure FieldInput} {Qc : Measure (FieldInput × FieldInput)} (q1 : Qc.map Prod.fst ≪ L1)
    (q2 : L1 ≪ Qc.map Prod.fst) (q3 : Qc.map Prod.snd ≪ L2)
    {Zf : PlaneField × S10.AuxiliaryField → PlaneField × S10.AuxiliaryField} (hZf : Measurable Zf)
    {ki km : Kernel (PlaneField × S10.AuxiliaryField) PassageProfiles} [IsFiniteKernel km]
    {Q0 : Kernel (S15.LocalPair U) PassageProfiles} {A B : Kernel FieldInput SurfaceProfiles}
    (q4 : ∀ᵐ q ∂Qc, S16.localFields U (inputFields .marks q.2) = S16.localFields U (Zf (inputFields .marks q.1)) ∧
      A q.2 = B q.1)
    (hA : ∀ᵐ v ∂L2, (A v).map firstPassage = ki (inputFields .marks v))
    (hB : ∀ᵐ v ∂L1, (B v).map firstPassage = km (inputFields .marks v))
    (hloc : ∀ᵐ v ∂L2, (inputFields .marks v).2 ∈ E →
      ki (inputFields .marks v) = Q0 (S16.localFields U (inputFields .marks v)))
    (h2 : ∀ᵐ v ∂L2, (∀ h : PlaneField, Enclosed K U (h,(inputFields .marks v).2) ↔ (inputFields .marks v).2 ∈ E) ∧
      (inputFields .marks v).2 ∈ G)
    (h1 : ∀ᵐ v ∂L1, (∀ h : PlaneField, Enclosed K U (h,(Zf (inputFields .marks v)).2) ↔
      (Zf (inputFields .marks v)).2 ∈ E) ∧ (Zf (inputFields .marks v)).2 ∈ G) :
    ∀ᵐ f ∂L1.map (inputFields .marks), (Zf f).2 ∈ E → km f = Q0 (S16.localFields U (Zf f)) := by
  have hf := inputFields_marks_measurable
  have b1 {p : FieldInput → Prop} (hp : ∀ᵐ v ∂L2, p v) : ∀ᵐ q ∂Qc, p q.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le hp)
  have b2 {p : FieldInput → Prop} (hp : ∀ᵐ v ∂L1, p v) : ∀ᵐ q ∂Qc, p q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hp)
  have key : ∀ᵐ q ∂Qc, (Zf (inputFields .marks q.1)).2 ∈ E →
      km (inputFields .marks q.1) = Q0 (S16.localFields U (Zf (inputFields .marks q.1))) := by
    filter_upwards [q4, b1 hA, b2 hB, b1 hloc, b1 h2, b2 h1] with q ⟨d1,d2⟩ d3 d4 d5 d6 d7 hz
    have e1 : ki (inputFields .marks q.2) = km (inputFields .marks q.1) := by rw [← d3, ← d4, d2]
    have e2 : S10.localField U (Zf (inputFields .marks q.1)).2 = S10.localField U (inputFields .marks q.2).2 :=
      (congrArg Prod.snd d1).symm
    have e3 : Enclosed K U ((inputFields .marks q.2).1,(inputFields .marks q.2).2) :=
      enclosed_of_walls (hGw _ d7.2 _ d6.2 e2) ((d7.1 0).2 hz)
    rw [← e1, d5 ((d6.1 _).1 e3), d1]
  have hm : MeasurableSet {f | (Zf f).2 ∈ E → km f = Q0 (S16.localFields U (Zf f))} :=
    (hZf.snd hEm).imp (measurableSet_kernel_eq km.measurable
      (Q0.comap _ ((P589.localFields_measurable U).comp hZf)).measurable)
  exact (ae_map_iff hf.aemeasurable hm).2 (ae_of_coupling q2 (hf hm) key)

/-- Locality of the ordinary kernel, passed to a surface with the same kernel. -/
theorem local_on_surface {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {K : Set ℂ} {U : Window}
    {E : Set S10.AuxiliaryField} (hEm : MeasurableSet E) {k ki : Kernel (PlaneField × S10.AuxiliaryField) PassageProfiles}
    [IsFiniteKernel ki] {Q0 : Kernel (S15.LocalPair U) PassageProfiles}
    (hloc : ∀ᵐ ω ∂ordinaryFieldLaw x, Enclosed K U (ordinaryFields x ω) →
      k (ordinaryFields x ω) = Q0 (S16.localFields U (ordinaryFields x ω)))
    (hE : ∀ᵐ f ∂(ordinaryFieldLaw x).map (ordinaryFields x), ∀ h : PlaneField, Enclosed K U (h,f.2) ↔ f.2 ∈ E)
    (hk : k =ᵐ[(ordinaryFieldLaw x).map (ordinaryFields x)] ki) :
    ∀ᵐ f ∂(ordinaryFieldLaw x).map (ordinaryFields x), f.2 ∈ E → ki f = Q0 (S16.localFields U f) := by
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  have h1 : MeasurableSet {f | f.2 ∈ E → ki f = Q0 (S16.localFields U f)} :=
    (measurable_snd hEm).imp (measurableSet_kernel_eq ki.measurable
      (Q0.comap _ (P589.localFields_measurable U)).measurable)
  refine (ae_map_iff hF.aemeasurable h1).2 ?_
  filter_upwards [hloc, ae_of_ae_map hF.aemeasurable hE, ae_of_ae_map hF.aemeasurable hk] with ω h3 h4 h5 h6
  exact h5.symm.trans (h3 ((h4 (ordinaryFields x ω).1).2 h6))

theorem log_ratio (m i : ℤ) : -Real.log ((2 : ℝ) ^ (m - i)) = ((i:ℝ) - m) * Real.log 2 := by
  rw [Real.log_zpow]
  push_cast
  ring

end CriticalFK.P705
