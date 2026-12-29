import CriticalFK.P1747Family
import CriticalFK.P705Moved
import CriticalFK.P705Walls

/-! P1747: the bound at the prototype passes to every shell off the marks, by the conversion for free surfaces; the law of
the fields is the same for all ordinary extractions of one family. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1747
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705
open CriticalFK.P546

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The law of target and profiles of x is that of the surface y with density w. -/
def IsCompanion (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (r : ℕ → ℕ) (y : RawSurfaceData Ω') (w : MarkedTarget → ℝ≥0∞) : Prop :=
  x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
    (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),
      surfacePassage .marks y (ordinaryUnits x ξ i r) ω))).withDensity fun v => w v.1

/-- What the shell c reads from the profiles at offset 0. -/
def shellRead (ξ : ℝ) (c : GridCode) : PassageProfiles → PassageProfiles :=
  readMoved (shellShift c) ((actualShell c).radius : ℂ) trialBand (ENNReal.ofReal (S18.weight ξ (actualShell c).label))

theorem shellReading_eq (x : OrdinaryData Ω) (ξ : ℝ) (c : GridCode) (ω : OrdinaryFieldSample Ω) :
    P546.shellReading x ξ c ω = (trialPair c (ordinaryFields x ω),shellRead ξ c (ordinaryProfiles x ξ 0 ω.1)) := rfl

theorem prototypeReading_eq (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    prototypeReading x ξ i ω = (proto (ordinaryFields x ω),readTests trialBand (ordinaryProfiles x ξ i ω.1)) := rfl

theorem shellReading_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (c : GridCode) :
    Measurable (P546.shellReading x ξ c) :=
  ((trialPair_measurable c).comp (P519.fields_measurable x hx)).prodMk
    ((readMoved_measurable _ _ _ _).comp ((P519.OrdinaryProfilesMeasurable_of Ω x hx ξ 0).comp measurable_fst))

theorem shell_bound (hconv : I01.U8_2_conversion_actual) (h87 : I01.P8_7_actual) (h6 : S10.U6_1b) (hC : S02.CLE4SphereLaw)
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : ℝ} [IsFiniteMeasure (ordinaryFieldLaw x)]
    {c : GridCode} (hc : Clear prototypeChart.1 c) {i : ℤ} (hi : (actualShell c).label = i)
    {ym yi : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r) {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hym : IsSurface .free ym) (hyi : IsSurface .free yi)
    [IsFiniteMeasure (surfaceLaw .marks ym)] [IsFiniteMeasure (surfaceLaw .marks yi)]
    (hms : IsSharedInput (inputLaw ym)) (his : IsSharedInput (inputLaw yi)) (hT : (ordinaryUnits x ξ i r).Positive)
    (hlm : HasSurfaceLimits ym (ordinaryUnits x ξ 0 r)) (hli : HasSurfaceLimits yi (ordinaryUnits x ξ i r))
    (hsm : ym.primary.scale = x.perimeter 0 ∘ r) (hsi : yi.primary.scale = x.perimeter i ∘ r)
    (hidm : IsCompanion x ξ 0 r ym w) {A : Set P546.Reading} (hA : MeasurableSet A)
    {φ : LocalPair trialWindow → ℝ≥0∞} (hφ : Measurable φ)
    (hb : ∀ᵐ F ∂P701.fieldsLaw yi, protoValue yi (ordinaryUnits x ξ i r) A F ≤ φ (proto F))
    {B : Set (PlaneField × S10.AuxiliaryField)} (hB : MeasurableSet B) :
    ordinaryFieldLaw x (ordinaryFields x ⁻¹' B ∩ {ω | P546.shellReading x ξ c ω ∈ A}) ≤
      ∫⁻ ω in ordinaryFields x ⁻¹' B, φ (trialPair c (ordinaryFields x ω)) ∂ordinaryFieldLaw x := by
  subst hi
  set i := (actualShell c).label with hi
  set z := shellShift c
  set a : ℂ := ((actualShell c).radius : ℂ) with ha'
  have ha : a ≠ 0 := by rw [ha']; exact_mod_cast (P546.radius_pos c).ne'
  have hK := P513.FieldCompanionExtension_of hC h6
  have hlp : 0 < S18.weight ξ (i - 0) := Real.rpow_pos_of_pos two_pos _
  have hG : readMoved z a trialBand (ENNReal.ofReal (S18.weight ξ (i - 0))) = shellRead ξ c := by rw [sub_zero]; rfl
  have hres := ordinary_rescaled x ξ 0 i r
  have hlm' := limits_rescaled hlp hres hlm
  obtain ⟨K', hK'c, hK'⟩ := MovedCompact_holds z a trialBand ha band_compact
  have hki := proto_reads hK h87 hyi his hT hli
  have hkm : ReadsKernel ym (ordinaryUnits x ξ 0 r) (readMoved z a trialBand (ENNReal.ofReal (S18.weight ξ (i - 0))))
      (fun s => movedProfiles z a trialBand (surfaceProfiles .marks ym (ordinaryUnits x ξ i r) s.1)) :=
    readsKernel_of hK h87 hym hms hT hlm' hK'c (readCompact_measurable z a trialBand K')
      (funext fun s => compact_reading fun l q => hK' Ω' ym _ .marks s.1 l q)
      (funext fun s => (moved_reading hlp hres ym z a trialBand s.1).symm)
  obtain ⟨htm, hacm⟩ := transfer_offset hK hx hym hlm hw hidm (readMoved_measurable z a trialBand _) hkm.1
  have hscale : Tendsto (fun j => yi.primary.scale j / ym.primary.scale j) atTop (𝓝 ((2 : ℝ) ^ (0 - i))) := by
    rw [hsm, hsi]
    exact perimeter_ratio x hx.1 0 i hr
  obtain ⟨Qc, q1, q2, q3, q4⟩ := hconv Ω' Ω' ym yi _ ((2 : ℝ) ^ (0 - i)) hym hyi hT hlm' hli (by positivity) hscale
    z a trialBand 10 5 ha band_compact band_ball (shell_free hc)
  rw [log_ratio] at q4
  have hf := inputFields_marks_measurable
  have hb' := ae_of_ae_map hf.aemeasurable hb
  have key : ∀ᵐ q ∂Qc, readKernel ym (ordinaryUnits x ξ 0 r) (shellRead ξ c) (inputFields .marks q.1)
      {p | (trialPair c (inputFields .marks q.1),p) ∈ A} ≤ φ (trialPair c (inputFields .marks q.1)) := by
    filter_upwards [q4, ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le hki.2),
      ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hkm.2), ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le hb')]
      with q ⟨d1,d2⟩ d3 d4 d5
    have e1 : readKernel yi (ordinaryUnits x ξ i r) (readTests trialBand) (inputFields .marks q.2) =
        readKernel ym (ordinaryUnits x ξ 0 r) (shellRead ξ c) (inputFields .marks q.1) := by
      rw [← hG, ← d3, ← d4]; exact congrArg _ d2
    have e2 : proto (inputFields .marks q.2) = trialPair c (inputFields .marks q.1) := by
      rw [← proto_zoom c]
      refine proto_congr (d1.trans ?_)
      simp only [Int.cast_zero, sub_zero]
      rfl
    rw [protoValue, e1, e2] at d5
    exact d5
  have hkM : Measurable fun F => readKernel ym (ordinaryUnits x ξ 0 r) (shellRead ξ c) F {p | (trialPair c F,p) ∈ A} :=
    section_measurable _ (trialPair_measurable c) hA
  have hms' : MeasurableSet {F | readKernel ym (ordinaryUnits x ξ 0 r) (shellRead ξ c) F {p | (trialPair c F,p) ∈ A} ≤
      φ (trialPair c F)} := measurableSet_le hkM (hφ.comp (trialPair_measurable c))
  have h1 : ∀ᵐ F ∂(fieldInputLaw .marks ym).map (inputFields .marks),
      readKernel ym (ordinaryUnits x ξ 0 r) (shellRead ξ c) F {p | (trialPair c F,p) ∈ A} ≤ φ (trialPair c F) :=
    (ae_map_iff hf.aemeasurable hms').2 (ae_of_coupling q2 (hf hms') key)
  rw [fieldInputLaw, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (fieldInput_aemeasurable hK hym)] at h1
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => shellRead ξ c (ordinaryProfiles x ξ 0 ω.1) :=
    (readMoved_measurable _ _ _ _).comp ((P519.OrdinaryProfilesMeasurable_of Ω x hx ξ 0).comp measurable_fst)
  have h2 := prob_section (P := ordinaryFieldLaw x) hF hX (trialPair_measurable c) hA hB
  rw [hG] at htm
  calc _ = _ := h2
    _ ≤ ∫⁻ F in B, φ (trialPair c F) ∂(ordinaryFieldLaw x).map (ordinaryFields x) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [htm, hacm.ae_le h1] with F g1 g2
        rw [g1]; exact g2
    _ = _ := setLIntegral_map hB (hφ.comp (trialPair_measurable c)) hF

/-- The mean of the conditional probability at the prototype. -/
theorem proto_mean (h87 : I01.P8_7_actual) (h6 : S10.U6_1b) (hC : S02.CLE4SphereLaw)
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : ℝ} [IsFiniteMeasure (ordinaryFieldLaw x)] {i : ℤ}
    {y : RawSurfaceData Ω'} {r : ℕ → ℕ} {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hy : IsSurface .free y) [IsFiniteMeasure (surfaceLaw .marks y)]
    (hs : IsSharedInput (inputLaw y)) (hT : (ordinaryUnits x ξ i r).Positive)
    (hl : HasSurfaceLimits y (ordinaryUnits x ξ i r)) (hid : IsCompanion x ξ i r y w) {A : Set P546.Reading}
    (hA : MeasurableSet A) :
    ∫⁻ F, protoValue y (ordinaryUnits x ξ i r) A F ∂(ordinaryFieldLaw x).map (ordinaryFields x) =
      ordinaryFieldLaw x {ω | prototypeReading x ξ i ω ∈ A} := by
  have hK := P513.FieldCompanionExtension_of hC h6
  obtain ⟨ht, -⟩ := transfer_offset hK hx hy hl hw hid (readTests_measurable trialBand) (proto_reads hK h87 hy hs hT hl).1
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => readTests trialBand (ordinaryProfiles x ξ i ω.1) :=
    (readTests_measurable _).comp ((P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_fst)
  have h2 := prob_section (P := ordinaryFieldLaw x) hF hX proto_measurable hA MeasurableSet.univ
  rw [preimage_univ, univ_inter, Measure.restrict_univ] at h2
  refine Eq.trans (lintegral_congr_ae ?_) h2.symm
  filter_upwards [ht] with F hF
  rw [protoValue, hF]
  rfl

/-- The law of the fields of an extraction is a function of the law of the target of its companion and of the density. -/
theorem fields_from_target (h6 : S10.U6_1b) (hC : S02.CLE4SphereLaw) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {ξ : ℝ} {i : ℤ} {y : RawSurfaceData Ω'} (hy : IsSurface .free y) {r : ℕ → ℕ} {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hl : HasSurfaceLimits y (ordinaryUnits x ξ i r)) (hid : IsCompanion x ξ i r y w) :
    (ordinaryFieldLaw x).map (ordinaryFields x) =
      ((y.primary.law.map fun ω => markedTarget (y.sphere ω) (y.height ω)).withDensity w ⊗ₘ targetKernel).map targetFields := by
  have hK := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hK.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have mx : Measurable fun ω => markedTarget (x.limit ω) (x.height ω) :=
    markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)
  have my : Measurable fun ω => markedTarget (y.sphere ω) (y.height ω) :=
    markedTarget_measurable.comp ((P589.surface_core .free y hy).2.2.1.prodMk hy.1.2.2.1)
  have e : x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) =
      (y.primary.law.map fun ω => markedTarget (y.sphere ω) (y.height ω)).withDensity w := by
    have h1 := congrArg (Measure.map Prod.fst) hid
    have h2 := withDensity_map_eq (μ := y.primary.law.map fun ω => (markedTarget (y.sphere ω) (y.height ω),
      surfacePassage .marks y (ordinaryUnits x ξ i r) ω)) (f := Prod.fst) measurable_fst.aemeasurable hw
    rw [Measure.map_map measurable_fst (mx.prodMk (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i))] at h1
    rw [Measure.map_map measurable_fst (my.prodMk (surfacePassage_measurable hl))] at h2
    exact h1.trans h2.symm
  rw [← e, ordinary_target_law hx, ← push_compProd (κ := targetKernel) mx,
    Measure.map_map targetFields_measurable (mx.prodMap measurable_id)]
  rfl

end CriticalFK.P1747
