import CriticalFK.P1747Shell
import CriticalFK.P546Plan
import CriticalFK.P1604

/-! P1747: `P546.Gap5`, local domination uniform in the extraction (pp. 134, 139-140, 159). A contrary sequence of
extractions, events and labels is put over one input (`OrdinarySurfaceCompanion`): entry 2n is the n-th extraction at its
label, entry 2n+1 the same extraction at offset 0. There one finite list serves all entries. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1747
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705
open CriticalFK.P546

/-- The domination at one label. -/
def GoodLabel {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ ε : ℝ) (A : Set P546.Reading) (i : ℤ) : Prop :=
  ∃ φ : LocalPair trialWindow → ℝ≥0∞, Measurable φ ∧ (∀ f, φ f ≤ 1) ∧
    ∫⁻ f, φ f ∂prototypePairLaw trialWindow 6 ≤ ENNReal.ofReal ε ∧
    ∀ c, Clear prototypeChart.1 c → (actualShell c).label = i → ∀ B : Set (PlaneField × S10.AuxiliaryField), MeasurableSet B →
      ordinaryFieldLaw x (ordinaryFields x ⁻¹' B ∩ {ω | P546.shellReading x ξ c ω ∈ A}) ≤
        ∫⁻ ω in ordinaryFields x ⁻¹' B, φ (trialPair c (ordinaryFields x ω)) ∂ordinaryFieldLaw x

theorem domination_of_labels {ξ ε q : ℝ}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → ∀ A : Set P546.Reading,
      MeasurableSet A → ∀ i : ℤ, ordinaryFieldLaw x {ω | prototypeReading x ξ i ω ∈ A} ≤ ENNReal.ofReal q →
        GoodLabel x ξ ε A i) : Domination ξ ε q := by
  intro Ω _ x A hA
  have hx := x.property.1
  refine ⟨fun c _ => shellReading_measurable hx ξ c hA, ?_⟩
  have hc : ∀ i : ℤ, ∃ φ : LocalPair trialWindow → ℝ≥0∞, Measurable φ ∧ (∀ f, φ f ≤ 1) ∧
      (ordinaryFieldLaw x.val {ω | prototypeReading x.val ξ i ω ∈ A} ≤ ENNReal.ofReal q →
        ∫⁻ f, φ f ∂prototypePairLaw trialWindow 6 ≤ ENNReal.ofReal ε) ∧
      ∀ c, Clear prototypeChart.1 c → (actualShell c).label = i → ∀ B : Set (PlaneField × S10.AuxiliaryField),
        MeasurableSet B →
        ordinaryFieldLaw x.val (ordinaryFields x.val ⁻¹' B ∩ {ω | P546.shellReading x.val ξ c ω ∈ A}) ≤
          ∫⁻ ω in ordinaryFields x.val ⁻¹' B, φ (trialPair c (ordinaryFields x.val ω)) ∂ordinaryFieldLaw x.val := by
    intro i
    by_cases hi : ordinaryFieldLaw x.val {ω | prototypeReading x.val ξ i ω ∈ A} ≤ ENNReal.ofReal q
    · obtain ⟨φ, h1, h2, h3, h4⟩ := h Ω x.val hx A hA i hi
      exact ⟨φ, h1, h2, fun _ => h3, h4⟩
    · refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl, fun h => absurd h hi, fun c _ _ B _ => ?_⟩
      rw [setLIntegral_one]
      exact measure_mono inter_subset_left
  choose Φ h1 h2 h3 h4 using hc
  exact ⟨Φ, h1, h2, h3, fun c hc B hB => h4 _ c hc rfl B hB⟩

/-- One member of a contrary sequence. -/
structure Contrary where
  Ω : Type
  m : MeasurableSpace Ω
  x : OrdinaryData Ω
  hx : IsOrdinaryExtraction x
  A : Set P546.Reading
  hA : MeasurableSet A
  i : ℤ

attribute [instance] Contrary.m

theorem proto_class (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : BothColours) {Ω : Type} [MeasurableSpace Ω]
    {y : RawSurfaceData Ω} (hy : IsSurface .free y) :
    prototypePairLaw trialWindow 6 ≪ (P701.fieldsLaw y).map proto := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6)
  obtain ⟨-, c2⟩ := P701.fieldsLaw_class hC h6 hi hB hy
  rw [P701.realLaw_free, P1604.real_eq] at c2
  exact proto_ac.trans (c2.map proto_measurable)

/-- The last step, for the two entries E0 (the extraction D at its label) and E1 (D at offset 0) of the family. -/
theorem last_step (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hconv : I01.U8_2_conversion_actual) (h87 : I01.P8_7_actual)
    {ξ ε : ℝ} {D E0 E1 : Contrary} (h0 : E0 = D) (h1 : E1 = D) {i0 i1 : ℤ} (hi0 : i0 = D.i) (hi1 : i1 = 0)
    [IsFiniteMeasure (ordinaryFieldLaw D.x)] {Ω' : Type} [MeasurableSpace Ω'] {yi ym : RawSurfaceData Ω'}
    [IsFiniteMeasure (surfaceLaw .marks yi)] [IsFiniteMeasure (surfaceLaw .marks ym)] {r : ℕ → ℕ} (hr : StrictMono r)
    {w : MarkedTarget → ℝ≥0∞} (hw : Measurable w)
    (hyi : IsSurface .free yi) (hT : (ordinaryUnits E0.x ξ i0 r).Positive) (hli : HasSurfaceLimits yi (ordinaryUnits E0.x ξ i0 r))
    (hym : IsSurface .free ym) (hlm : HasSurfaceLimits ym (ordinaryUnits E1.x ξ i1 r))
    (hsi : yi.primary.scale = E0.x.perimeter i0 ∘ r) (his : IsSharedInput (inputLaw yi)) (hidi : IsCompanion E0.x ξ i0 r yi w)
    (hsm : ym.primary.scale = E1.x.perimeter i1 ∘ r) (hms : IsSharedInput (inputLaw ym)) (hidm : IsCompanion E1.x ξ i1 r ym w)
    {ν μ : Measure (PlaneField × S10.AuxiliaryField)} (hν : (ordinaryFieldLaw E0.x).map (ordinaryFields E0.x) = ν)
    (hμ : P701.fieldsLaw yi = μ) {η q τ : ℝ≥0∞}
    (H1 : ∀ f : LocalPair trialWindow → ℝ≥0∞, Measurable f → (∀ t, f t ≤ 1) → ∫⁻ t, f t ∂μ.map proto ≤ η →
      ∫⁻ t, f t ∂prototypePairLaw trialWindow 6 ≤ ENNReal.ofReal ε)
    (H2 : ∃ φ : LocalPair trialWindow → ℝ≥0∞, Measurable φ ∧ (∀ t, φ t ≤ 1) ∧
        (∀ᵐ F ∂P701.fieldsLaw yi, protoValue yi (ordinaryUnits E0.x ξ i0 r) D.A F ≤ φ (proto F)) ∧
        (∫⁻ F, protoValue yi (ordinaryUnits E0.x ξ i0 r) D.A F ∂P701.fieldsLaw yi ≤ q →
          ∫⁻ F, φ (proto F) ∂P701.fieldsLaw yi ≤ η))
    (H3 : ∀ f : PlaneField × S10.AuxiliaryField → ℝ≥0∞, Measurable f → (∀ t, f t ≤ 1) → ∫⁻ t, f t ∂ν ≤ τ →
      ∫⁻ t, f t ∂μ ≤ q)
    (hD : ordinaryFieldLaw D.x {ω | prototypeReading D.x ξ D.i ω ∈ D.A} ≤ τ) : GoodLabel D.x ξ ε D.A D.i := by
  subst h0; subst h1; subst hi0; subst hi1; subst hν; subst hμ
  obtain ⟨φ, f1, f2, f3, f4⟩ := H2
  have hm := proto_mean h87 hU hC E1.hx hw hyi his hT hli hidi E1.hA
  have h5 := H3 _ (protoValue_measurable yi (ordinaryUnits E1.x ξ E1.i r) E1.hA) (fun F => (prob_le_one :
    condDistrib (fun s : Ω' × S10.WallSample => readTests trialBand (surfacePassage .marks yi
      (ordinaryUnits E1.x ξ E1.i r) s.1)) (surfaceFields yi) (surfaceLaw .marks yi) F _ ≤ 1)) (hm.trans_le hD)
  refine ⟨φ, f1, f2, H1 φ f1 f2 ?_, fun c hc hl B hB => ?_⟩
  · rw [lintegral_map f1 proto_measurable]
    exact f4 h5
  · exact shell_bound hconv h87 hU hC E1.hx hc hl hr hw hym hyi hms his hT hlm hli hsm hsi hidm E1.hA f1 f3 hB

/-- **`P546.Gap5`.** -/
theorem Gap5_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h724 : CriticalFK.I01.T7_24_family_actual) (hconv : CriticalFK.I01.U8_2_conversion_actual)
    (h87 : CriticalFK.I01.P8_7_actual) : CriticalFK.P546.Gap5 := by
  intro ξ _ ε hε
  by_contra hno
  have hB := BothColours_of hC h9 h6 hX
  have hU := h6.1
  have hK := P513.FieldCompanionExtension_of hC hU
  have hi := P589.FieldInputMeasurable_of hK
  have hseq : ∀ n : ℕ, ∃ D : Contrary, ordinaryFieldLaw D.x {ω | prototypeReading D.x ξ D.i ω ∈ D.A} ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ ¬ GoodLabel D.x ξ ε D.A D.i := by
    intro n
    by_contra h
    refine hno ⟨1 / ((n : ℝ) + 1), by positivity, domination_of_labels fun Ω m x hx A hA i hp => ?_⟩
    by_contra hg
    exact h ⟨⟨Ω, m, x, hx, A, hA, i⟩, hp, hg⟩
  choose D hD hbad using hseq
  let g : ℕ → Contrary := fun e => D (e / 2)
  let j : ℕ → ℤ := fun e => if e % 2 = 0 then (g e).i else 0
  obtain ⟨Ω', _, y, r, w, hr, hy, hw, hid⟩ := hcomp (fun e => (g e).Ω) (fun e => (g e).x) ξ j fun e => (g e).hx
  have hp : ∀ e, IsProbabilityMeasure (surfaceLaw .marks (y e)) := fun e => (hi .free Ω' (y e) (hy e).1 .marks marks_ne).1
  have hfin : ∀ e, IsProbabilityMeasure (P701.fieldsLaw (y e)) := fun e => by
    have h := hi .free Ω' (y e) (hy e).1 .marks marks_ne
    have : IsProbabilityMeasure (fieldInputLaw .marks (y e)) :=
      (Measure.isProbabilityMeasure_map_iff h.2.2.1).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff inputFields_marks_measurable.aemeasurable).2 this
  have hsame : ∀ e, P701.fieldsLaw (y e) = P701.fieldsLaw (y 0) := fun e =>
    congrArg (Measure.map (inputFields .marks)) (P557.family_input hy hi e)
  -- the law of the fields of all extractions is one law
  have hx0 : ∀ n, IsProbabilityMeasure (D n).x.law := fun n => (D n).hx.2.1
  have hO : ∀ n, IsFiniteMeasure (ordinaryFieldLaw (D n).x) := fun n => P513.fieldLaw_finite _ (D n).hx.2.2.2.1
  have hgo : ∀ e, IsFiniteMeasure (ordinaryFieldLaw (g e).x) := fun e => hO _
  let ν : Measure (PlaneField × S10.AuxiliaryField) := (((y 0).primary.law.map fun ω =>
    markedTarget ((y 0).sphere ω) ((y 0).height ω)).withDensity w ⊗ₘ targetKernel).map targetFields
  have hν : ∀ e, (ordinaryFieldLaw (g e).x).map (ordinaryFields (g e).x) = ν := fun e => by
    rw [fields_from_target hU hC (g e).hx (hy e).1 hw (hy e).2.2.1 (hid e).2.2]
    have : (y e).primary.law.map (fun ω => markedTarget ((y e).sphere ω) ((y e).height ω)) =
        (y 0).primary.law.map fun ω => markedTarget ((y 0).sphere ω) ((y 0).height ω) := by
      rw [(hy e).2.2.2.1]
      refine Measure.map_congr ?_
      filter_upwards [(hy e).2.2.2.2] with ω hω
      exact congrArg (fun v : SurfaceInput => markedTarget v.2.1.1 v.2.1.2) hω
    rw [this]
  have hνf : IsFiniteMeasure ν := by rw [← hν 0]; infer_instance
  have hac : P701.fieldsLaw (y 0) ≪ ν := by
    have h1 := fields_ac hC hU hB (g 0).hx (hy 0).1
    rw [hν 0, ← AEMeasurable.map_map_of_aemeasurable inputFields_marks_measurable.aemeasurable
      (fieldInput_aemeasurable hK (hy 0).1)] at h1
    exact h1
  -- the constants
  have : IsProbabilityMeasure (exteriorGauge 6) := P342.exterior_prob 6
  have hP6 : IsProbabilityMeasure (prototypePairLaw trialWindow 6) :=
    (Measure.isProbabilityMeasure_map_iff (P342.measurable_gaugePair trialWindow).aemeasurable).2 inferInstance
  obtain ⟨η, hη, H1⟩ := P557.small_mean prob_le_one (proto_class hC hU hB (hy 0).1) (ENNReal.ofReal_pos.2 hε)
    ENNReal.ofReal_ne_top
  obtain ⟨q, hq, hq', H2⟩ := family_bound hK h87 h724 hy (fun e => (hid e).2.1) (η := min η 1) (lt_min hη one_pos)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨τ, hτ, H3⟩ := P557.small_mean prob_le_one hac hq hq'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ τ := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ((h1.eventually (gt_mem_nhds hτ)).exists).imp fun n h => h.le
  -- the entries of the n-th extraction
  have g0 : g (2 * n) = D n := congrArg D (by omega)
  have g1 : g (2 * n + 1) = D n := congrArg D (by omega)
  have j0 : j (2 * n) = (D n).i := by
    change (if 2 * n % 2 = 0 then (g (2 * n)).i else 0) = _
    rw [ite_eq_left (by omega), g0]
  have j1 : j (2 * n + 1) = 0 := ite_eq_right (by omega)
  obtain ⟨a1, a2, a3, -⟩ := hy (2 * n)
  obtain ⟨b1, -, b3, -⟩ := hy (2 * n + 1)
  obtain ⟨c1, c2, c3⟩ := hid (2 * n)
  obtain ⟨d1, d2, d3⟩ := hid (2 * n + 1)
  exact hbad n (last_step hC hU hconv h87 g0 g1 j0 j1 hr hw a1 a2 a3 b1 b3 c1 c2 c3 d1 d2 d3 (hν (2 * n)) (hsame (2 * n))
    (fun f h1 h2 h3 => H1 f h1 h2 (h3.trans (min_le_left _ _))) (H2 (2 * n) (D n).A (D n).hA) H3 ((hD n).trans hn))

end CriticalFK.P1747
#print axioms CriticalFK.P1747.Gap5_of
