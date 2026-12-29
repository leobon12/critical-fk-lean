import CriticalFK.P1747Gen
import CriticalFK.P1747Place
import CriticalFK.P557Family
import CriticalFK.P705Conversion
import CriticalFK.P701Area
import CriticalFK.P701Kernel

/-! P1747: for a family of surfaces over one input, one function of the local fields bounds the conditional probability of
every event of readings at the prototype, for each member. The bound of its mean is uniform in the member. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1747
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705
open CriticalFK.P546

theorem fromPlace_measurable : Measurable fromPlace :=
  ((MoT.S03F1.measurable_comp in_conf).comp measurable_fst).prodMk
    ((P348.measurable_pull trial_ne in_conf).comp measurable_snd)

/-- Passage profiles of the first cost unit. -/
def passagePart (v : LocalProfiles) : PassageProfiles := (fun q => (v q).1.1,fun q => (v q).1.2)

theorem passagePart_measurable : Measurable passagePart :=
  (Measurable.of_eval fun q => (measurable_pi_apply q).fst.fst).prodMk
    (Measurable.of_eval fun q => (measurable_pi_apply q).fst.snd)

abbrev Vectors := ℕ → S14.KernelVector ℕ (fun _ => LocalProfiles)

/-- The probability of A for the entry e of a vector of kernels, at the local fields l. -/
def entryValue (A : Set P546.Reading) (e : ℕ) (l : LocalPair tenWindow) (y : Vectors) : ℝ≥0∞ :=
  (y e 0 : Measure LocalProfiles) {v | (fromPlace l,passagePart v) ∈ A}

theorem entryValue_le (A : Set P546.Reading) (e : ℕ) (l : LocalPair tenWindow) (y : Vectors) : entryValue A e l y ≤ 1 :=
  prob_le_one

theorem entryValue_measurable {A : Set P546.Reading} (hA : MeasurableSet A) (e : ℕ) :
    Measurable (Function.uncurry (entryValue A e)) := by
  let k : Kernel (LocalPair tenWindow × Vectors) LocalProfiles :=
    ⟨fun p => (p.2 e 0 : Measure LocalProfiles), measurable_subtype_coe.comp
      ((measurable_pi_apply 0).comp ((measurable_pi_apply e).comp measurable_snd))⟩
  have : IsMarkovKernel k := ⟨fun p => by change IsProbabilityMeasure (p.2 e 0 : Measure LocalProfiles); infer_instance⟩
  have hs : MeasurableSet {q : (LocalPair tenWindow × Vectors) × LocalProfiles | (fromPlace q.1.1,passagePart q.2) ∈ A} :=
    ((fromPlace_measurable.comp measurable_fst.fst).prodMk (passagePart_measurable.comp measurable_snd)) hA
  exact Kernel.measurable_kernel_prodMk_left (κ := k) hs

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The conditional probability of A at the prototype, given the fields. -/
def protoValue (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)] (T : CostUnits) (A : Set P546.Reading)
    (F : PlaneField × S10.AuxiliaryField) : ℝ≥0∞ := readKernel y T (readTests trialBand) F {p | (proto F,p) ∈ A}

theorem protoValue_measurable (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)] (T : CostUnits)
    {A : Set P546.Reading} (hA : MeasurableSet A) : Measurable (protoValue y T A) :=
  section_measurable _ proto_measurable hA

theorem proto_reads (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive) (hl : HasSurfaceLimits y T)
    [IsFiniteMeasure (surfaceLaw .marks y)] : ReadsKernel y T (readTests trialBand)
      (fun s => restrictProfiles trialBand (surfaceProfiles .marks y T s.1)) :=
  readsKernel_of hK h87 hy hs hT hl band_compact measurable_id rfl rfl

theorem value_entry (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits}
    (hy : IsSurfaceFamily y T) (hs : ∀ e, IsSharedInput (inputLaw (y e))) [∀ e, IsFiniteMeasure (surfaceLaw .marks (y e))]
    {A : Set P546.Reading} (hA : MeasurableSet A) (e : ℕ) :
    ∀ᵐ v ∂fieldInputLaw .marks (y e), protoValue (y e) (T e) A (inputFields .marks v) =
      entryValue A e (S16.localFields tenWindow (inputFields .marks v))
        (familyVector .marks y T trialBand tenWindow v) := by
  have hi := P589.FieldInputMeasurable_of hK
  filter_upwards [(proto_reads hK h87 (hy e).1 (hs e) (hy e).2.1 (hy e).2.2.1).2,
    P701.fullKernel_ae hi (hy e).1 (hy e).2.2.1 trialBand tenWindow] with v h1 h2
  have hm : MeasurableSet {p : PassageProfiles | (proto (inputFields .marks v),p) ∈ A} := measurable_prodMk_left hA
  have hm' : MeasurableSet {w : LocalProfiles |
      (fromPlace (S16.localFields tenWindow (inputFields .marks v)),passagePart w) ∈ A} :=
    (measurable_const.prodMk passagePart_measurable) hA
  rw [protoValue, ← h1, Measure.map_apply firstPassage_measurable hm]
  change _ = (profileExperiment .marks (y e) (T e) trialBand tenWindow).fullKernel 0 v _
  rw [h2 0, Measure.map_apply (measurable_pi_apply 0) hm', ← proto_place]
  rfl

theorem family_bound (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) (h724 : I01.T7_24_family_actual)
    {y : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits}
    (hy : IsSurfaceFamily y T) (hs : ∀ e, IsSharedInput (inputLaw (y e))) [∀ e, IsFiniteMeasure (surfaceLaw .marks (y e))]
    {η : ℝ≥0∞} (hη : 0 < η) (hη' : η ≠ ∞) : ∃ q : ℝ≥0∞, 0 < q ∧ q ≠ ∞ ∧ ∀ (e : ℕ) (A : Set P546.Reading), MeasurableSet A →
      ∃ φ : LocalPair trialWindow → ℝ≥0∞, Measurable φ ∧ (∀ t, φ t ≤ 1) ∧
        (∀ᵐ F ∂P701.fieldsLaw (y e), protoValue (y e) (T e) A F ≤ φ (proto F)) ∧
        (∫⁻ F, protoValue (y e) (T e) A F ∂P701.fieldsLaw (y e) ≤ q →
          ∫⁻ F, φ (proto F) ∂P701.fieldsLaw (y e) ≤ η) := by
  have hi := P589.FieldInputMeasurable_of hK
  obtain ⟨κ, hκ, hC⟩ := h724 Ω y T hy (hs 0).2.2.2 1 (fun _ => trialBand) (fun _ => tenWindow) band_patches
  obtain ⟨C, hC⟩ := hC 0
  obtain ⟨hκm, hκi⟩ := hκ
  have h0 := hi .free Ω (y 0) (hy 0).1 .marks marks_ne
  have := h0.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks (y 0)) := (Measure.isProbabilityMeasure_map_iff h0.2.2.1).2 inferInstance
  have hsame : ∀ e, fieldInputLaw .marks (y e) = fieldInputLaw .marks (y 0) := fun e => P557.family_input hy hi e
  have hf := inputFields_marks_measurable
  have hloc := P589.localFields_measurable tenWindow
  have hY : Measurable (familyVector .marks y T trialBand tenWindow) :=
    measurable_pi_iff.2 fun e => P701.vector_measurable _
  have m0 : Measurable fun p : Fin 1 → Seeds => p 0 := measurable_pi_apply 0
  have hκ0 : IsMarkovKernel (patchPool κ 0) := Kernel.IsMarkovKernel.map _ m0
  have hind : ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0).map (fun v => (inputFields .marks v.1,v.2)) =
      ((fieldInputLaw .marks (y 0)).map (inputFields .marks)).prod seedsLaw := by
    have a1 := congrArg (Measure.map (Prod.map (id : PlaneField × S10.AuxiliaryField → _) fun p : Fin 1 → Seeds => p 0)) hκi
    have a2 := Measure.map_prod_map ((fieldInputLaw .marks (y 0)).map (inputFields .marks))
      (Measure.pi fun _ : Fin 1 => seedsLaw) measurable_id m0
    have a3 : (Measure.pi fun _ : Fin 1 => seedsLaw).map (fun p => p 0) = seedsLaw :=
      (measurePreserving_eval (fun _ : Fin 1 => seedsLaw) 0).map_eq
    have m1 : Measurable fun v : FieldInput × (Fin 1 → Seeds) => (inputFields .marks v.1,v.2) :=
      (hf.comp measurable_fst).prodMk measurable_snd
    have m2 : Measurable fun v : FieldInput × Seeds => (inputFields .marks v.1,v.2) :=
      (hf.comp measurable_fst).prodMk measurable_snd
    rw [← a2, Measure.map_id, a3, Measure.map_map (measurable_id.prodMap m0) m1] at a1
    rw [← a1, patchPool, Measure.compProd_map m0, Measure.map_map m2 (measurable_id.prodMap m0)]
    rfl
  have hl : Measurable fun v : FieldInput × Seeds => (S16.localFields tenWindow (inputFields .marks v.1),v.2) :=
    ((hloc.comp hf).comp measurable_fst).prodMk measurable_snd
  -- one truncation, read on the inputs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0).map
      (fun v => (S16.localFields tenWindow (inputFields .marks v.1),v.2)) (C.truncationBad N ((N : ℝ≥0∞) + 1)⁻¹) < η / 2 := by
    let l := fun v : FieldInput × Seeds => (S16.localFields tenWindow (inputFields .marks v.1),v.2)
    let C' : S14.AtomCatalogue (FieldInput × Seeds) Vectors :=
      ⟨fun v => C.count (l v), fun v => C.value (l v), fun v => C.weight (l v)⟩
    obtain ⟨N, hN⟩ := P326.exists_truncation ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0) C'
      ⟨hC.1.1.comp hl, fun j => (hC.1.2.1 j).comp hl, fun j => (hC.1.2.2 j).comp hl⟩ hC.2.1 (ENNReal.half_pos hη.ne')
    refine ⟨N, ?_⟩
    rw [Measure.map_apply hl (P316.measurableSet_bad C hC.1.1 hC.1.2.2 N _)]
    exact hN
  set δ : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
  have d0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  have d1 : δ ≠ ∞ := ENNReal.inv_ne_top.2 (by positivity)
  refine ⟨δ * (η / 2), ENNReal.mul_pos d0 (ENNReal.half_pos hη.ne').ne',
    ENNReal.mul_ne_top d1 (ENNReal.div_ne_top hη' (by norm_num)), fun e A hA => ?_⟩
  have hv := value_entry hK h87 hy hs hA e
  rw [hsame e] at hv
  have hG := entryValue_measurable hA e
  obtain ⟨b1, b2⟩ := pool_bound hf hloc hind hY hC hG (entryValue_le A e) (protoValue_measurable (y e) (T e) hA) hv
  have ha := poolMean_measurable (π := seedsLaw) hC.1 hG
  have hlaw : P701.fieldsLaw (y e) = (fieldInputLaw .marks (y 0)).map (inputFields .marks) := by
    rw [P701.fieldsLaw, hsame e]
  refine ⟨fun t => poolMean seedsLaw C (entryValue A e) (toPlace t), ha.comp toPlace_measurable,
    fun t => poolMean_le_one _, ?_, fun h => ?_⟩
  · rw [hlaw]
    filter_upwards [b1] with F hF
    rwa [toPlace_proto]
  · rw [hlaw] at h ⊢
    simp only [toPlace_proto]
    refine (b2 N δ (pos_iff_ne_zero.2 d0) d1.lt_top).trans ?_
    calc _ ≤ η / 2 + δ⁻¹ * (δ * (η / 2)) := by gcongr
      _ = η := by rw [← mul_assoc, ENNReal.inv_mul_cancel d0 d1, one_mul, ENNReal.add_halves]

end
end CriticalFK.P1747
