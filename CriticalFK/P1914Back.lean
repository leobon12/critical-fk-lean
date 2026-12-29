import CriticalFK.P1914Place
import CriticalFK.P1914List

/-! P1914: from the place back to the prototype. The conversion of p. 139 is used for ONE surface and the inverse map, t = 1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1914
open I01 P705 P1874 S15

/-- `P557.small_mean` for a finite measure γ. -/
theorem small_mean' {L : Type} [MeasurableSpace L] {γ ρ : Measure L} [IsFiniteMeasure γ] [IsFiniteMeasure ρ]
    (h : γ ≪ ρ) {q : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ g : L → ℝ≥0∞, Measurable g → (∀ l, g l ≤ 1) → ∫⁻ l, g l ∂ρ ≤ η → ∫⁻ l, g l ∂γ ≤ q := by
  let c : ℝ≥0∞ := max 1 (γ univ)
  have c0 : c ≠ 0 := (lt_max_of_lt_left one_pos).ne'
  have c1 : c ≠ ∞ := (max_lt ENNReal.one_lt_top (measure_lt_top γ _)).ne
  have hf : IsFiniteMeasure (c⁻¹ • γ) := Measure.smul_finite γ (ENNReal.inv_ne_top.2 c0)
  have hu : (c⁻¹ • γ) univ ≤ 1 := by
    rw [Measure.smul_apply, smul_eq_mul]
    calc c⁻¹ * γ univ ≤ c⁻¹ * c := by gcongr; exact le_max_right _ _
      _ = 1 := ENNReal.inv_mul_cancel c0 c1
  obtain ⟨η, h1, h2⟩ := P557.small_mean hu ((Measure.smul_absolutelyContinuous).trans h)
    (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 c1) hq) (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 c0) hq')
  refine ⟨η, h1, fun g hg hg1 hm => ?_⟩
  have h3 := h2 g hg hg1 hm
  rw [lintegral_smul_measure, smul_eq_mul] at h3
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 c1) (ENNReal.inv_ne_top.2 c0)).1 h3

/-- The event E of the near read, with the fields given on the patch. -/
def patchEvent (z a : ℂ) (E : Set NearRead) : Set (LocalPair (patch z a) × PassageProfiles) := {p | (toNear z a p.1,p.2) ∈ E}

theorem patchEvent_measurable {z a : ℂ} (ha : a ≠ 0) {E : Set NearRead} (hE : MeasurableSet E) : MeasurableSet (patchEvent z a E) :=
  (((toNear_measurable ha).comp measurable_fst).prodMk measurable_snd) hE

/-- The fields on the patch, after the inverse map. -/
def backFields (z a : ℂ) (F : PlaneField × S10.AuxiliaryField) : LocalPair (patch z a) :=
  S16.localFields (patch z a) (zoomFields (-z / a) a⁻¹ 0 F)

theorem near_back {z a : ℂ} (ha : a ≠ 0) (F : PlaneField × S10.AuxiliaryField) :
    toNear z a (backFields z a F) = S16.localFields near F := by
  rw [backFields, toNear_local ha, zoom_back ha]

theorem backFields_measurable (h6 : S10.P6_1) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Measurable (backFields z a) :=
  (P589.localFields_measurable _).comp (zoomFields_measurable (WallsLocal_of h6) _ (inv_ne_zero ha) 0)

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

theorem place_reads (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive) (hl : HasSurfaceLimits y T)
    [IsFiniteMeasure (surfaceLaw .marks y)] (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    (∀ᵐ s ∂surfaceLaw .marks y,
      condDistrib (fun s : Ω × S10.WallSample => placeTests z a (surfacePassage .marks y T s.1)) (fieldInput y)
        (surfaceLaw .marks y) (fieldInput y s) = readKernel y T (placeTests z a) (inputFields .marks (fieldInput y s))) ∧
    ∀ᵐ v ∂fieldInputLaw .marks y, (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles (core z a)
      (surfaceProfiles .marks y T s.1)) (fieldInput y) (surfaceLaw .marks y) v).map (fun v => nearOf z a (v 0)) =
        readKernel y T (placeTests z a) (inputFields .marks v) :=
  reads_of hK h87 hy hs hT hl (core_compact z a) (H := id) measurable_id rfl
    (g := fun v => nearOf z a (v 0)) ((nearOf_measurable z a).comp (measurable_pi_apply 0))
    (funext fun s => (place_reading ha y T s.1).symm)

theorem near_reads (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {y : RawSurfaceData Ω} {T : CostUnits}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive) (hl : HasSurfaceLimits y T)
    [IsFiniteMeasure (surfaceLaw .marks y)] (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    (∀ᵐ s ∂surfaceLaw .marks y,
      condDistrib (fun s : Ω × S10.WallSample => readTests K4 (surfacePassage .marks y T s.1)) (fieldInput y)
        (surfaceLaw .marks y) (fieldInput y s) = readKernel y T (readTests K4) (inputFields .marks (fieldInput y s))) ∧
    ∀ᵐ v ∂fieldInputLaw .marks y, (condDistrib (fun s : Ω × S10.WallSample => movedProfiles (-z / a) a⁻¹ (core z a)
      (surfaceProfiles .marks y T s.1)) (fieldInput y) (surfaceLaw .marks y) v).map (fun v => nearOf z a (v 0)) =
        readKernel y T (readTests K4) (inputFields .marks v) := by
  obtain ⟨K', hK'c, hK'⟩ := MovedCompact_holds (-z / a) a⁻¹ (core z a) (inv_ne_zero ha) (core_compact z a)
  exact reads_of hK h87 hy hs hT hl hK'c (readCompact_measurable (-z / a) a⁻¹ (core z a) K')
    (funext fun s => compact_reading fun l q => hK' Ω y T .marks s.1 l q)
    (g := fun v => nearOf z a (v 0)) ((nearOf_measurable z a).comp (measurable_pi_apply 0))
    (funext fun s => (near_reading ha y T s.1).symm)

/-- The coupling of the surface with itself: the fields of q.2 on the patch are the moved fields of q.1, and the kernel of the
read at the place, at q.2, is the kernel of the near read, at q.1. -/
theorem back_coupling (hK : FieldCompanionExtension) (hconv : I01.U8_2_conversion_actual) (h87 : I01.P8_7_actual)
    {y : RawSurfaceData Ω} {T : CostUnits} (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive)
    (hl : HasSurfaceLimits y T) [IsFiniteMeasure (surfaceLaw .marks y)]
    (hr : Tendsto (fun j => y.primary.scale j / y.primary.scale j) atTop (𝓝 1))
    {z a : ℂ} (ha : a ≠ 0) (hfree : FreeDisk z a 10 5) :
    ∃ Q : Measure (FieldInput × FieldInput), fieldInputLaw .marks y ≪ Q.map Prod.fst ∧ Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
      ∀ᵐ q ∂Q, S16.localFields (patch z a) (inputFields .marks q.2) = backFields z a (inputFields .marks q.1) ∧
        readKernel y T (placeTests z a) (inputFields .marks q.2) = readKernel y T (readTests K4) (inputFields .marks q.1) := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := hconv Ω Ω y y T 1 hy hy hT hl hl one_pos hr (-z / a) a⁻¹ (core z a) (z + a * 10) (5 * ‖a‖)
    (inv_ne_zero ha) (core_compact z a) (core_patch ha) (back_free ha hfree)
  rw [Real.log_one, neg_zero] at q4
  refine ⟨Q, q2, q3, ?_⟩
  filter_upwards [q4, ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le (place_reads hK h87 hy hs hT hl z ha).2),
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le (near_reads hK h87 hy hs hT hl z ha).2)] with q d1 d3 d4
  refine ⟨d1.1, ?_⟩
  rw [← d3, ← d4]
  exact congrArg _ d1.2

/-- What holds at almost every q.1 holds for almost all fields. -/
theorem up_ae {y : RawSurfaceData Ω} {Q : Measure (FieldInput × FieldInput)} (q2 : fieldInputLaw .marks y ≪ Q.map Prod.fst)
    {p : PlaneField × S10.AuxiliaryField → Prop} (hp : MeasurableSet {F | p F})
    (h : ∀ᵐ q ∂Q, p (inputFields .marks q.1)) : ∀ᵐ F ∂P701.fieldsLaw y, p F :=
  (ae_map_iff inputFields_marks_measurable.aemeasurable hp).2 (ae_of_coupling q2 (inputFields_marks_measurable hp) h)

theorem down_ae {y : RawSurfaceData Ω} {Q : Measure (FieldInput × FieldInput)} (q3 : Q.map Prod.snd ≪ fieldInputLaw .marks y)
    {p : PlaneField × S10.AuxiliaryField → Prop} (h : ∀ᵐ F ∂P701.fieldsLaw y, p F) : ∀ᵐ q ∂Q, p (inputFields .marks q.2) :=
  ae_of_ae_map measurable_snd.aemeasurable (q3.ae_le (ae_of_ae_map inputFields_marks_measurable.aemeasurable h))

/-- The moved fields have no new null sets. -/
theorem back_class (h6 : S10.P6_1) {y : RawSurfaceData Ω} {z a : ℂ} (ha : a ≠ 0) {Q : Measure (FieldInput × FieldInput)}
    (q2 : fieldInputLaw .marks y ≪ Q.map Prod.fst) (q3 : Q.map Prod.snd ≪ fieldInputLaw .marks y)
    (q4 : ∀ᵐ q ∂Q, S16.localFields (patch z a) (inputFields .marks q.2) = backFields z a (inputFields .marks q.1)) :
    (P701.fieldsLaw y).map (backFields z a) ≪ (P701.fieldsLaw y).map (S16.localFields (patch z a)) := by
  have hb := backFields_measurable h6 z ha
  have hU := P589.localFields_measurable (patch z a)
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.map_apply hU hB] at h0
  rw [Measure.map_apply hb hB]
  refine measure_eq_zero_iff_ae_notMem.2 (up_ae q2 (hb hB).compl ?_)
  filter_upwards [q4, down_ae q3 (measure_eq_zero_iff_ae_notMem.1 h0)] with q d1 d2 h
  refine d2 ?_
  rw [mem_preimage, d1]; exact h

/-- A bound at the place is a bound at the prototype, read at the fields moved by the inverse map. -/
theorem back_bound (h6 : S10.P6_1) {y : RawSurfaceData Ω} [IsFiniteMeasure (surfaceLaw .marks y)] {T : CostUnits} {z a : ℂ}
    (ha : a ≠ 0) {Q : Measure (FieldInput × FieldInput)}
    (q2 : fieldInputLaw .marks y ≪ Q.map Prod.fst) (q3 : Q.map Prod.snd ≪ fieldInputLaw .marks y)
    (q4 : ∀ᵐ q ∂Q, S16.localFields (patch z a) (inputFields .marks q.2) = backFields z a (inputFields .marks q.1) ∧
        readKernel y T (placeTests z a) (inputFields .marks q.2) = readKernel y T (readTests K4) (inputFields .marks q.1))
    {E : Set NearRead} (hE : MeasurableSet E) {φ : LocalPair (patch z a) → ℝ≥0∞} (hφ : Measurable φ)
    (hbound : ∀ᵐ F ∂P701.fieldsLaw y, value (patch z a) (placeTests z a) y T (patchEvent z a E) F ≤
      φ (S16.localFields (patch z a) F)) :
    ∀ᵐ F ∂P701.fieldsLaw y, value near (readTests K4) y T E F ≤ φ (backFields z a F) := by
  refine up_ae q2 (measurableSet_le (value_measurable _ y T hE) (hφ.comp (backFields_measurable h6 z ha))) ?_
  filter_upwards [q4, down_ae q3 hbound] with q ⟨e, e1⟩ d5
  rw [value, e1, e] at d5
  refine le_trans (le_of_eq ?_) d5
  rw [value, ← near_back ha]
  rfl

theorem back_step (hK : FieldCompanionExtension) (h6 : S10.P6_1) (hconv : I01.U8_2_conversion_actual) (h87 : I01.P8_7_actual)
    {y : RawSurfaceData Ω} {T : CostUnits} (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) (hT : T.Positive)
    (hl : HasSurfaceLimits y T) [IsFiniteMeasure (surfaceLaw .marks y)]
    (hr : Tendsto (fun j => y.primary.scale j / y.primary.scale j) atTop (𝓝 1))
    {z a : ℂ} (ha : a ≠ 0) (hfree : FreeDisk z a 10 5) :
    (P701.fieldsLaw y).map (backFields z a) ≪ (P701.fieldsLaw y).map (S16.localFields (patch z a)) ∧
    ∀ (E : Set NearRead), MeasurableSet E → ∀ φ : LocalPair (patch z a) → ℝ≥0∞, Measurable φ →
      (∀ᵐ F ∂P701.fieldsLaw y, value (patch z a) (placeTests z a) y T (patchEvent z a E) F ≤ φ (S16.localFields (patch z a) F)) →
      ∀ᵐ F ∂P701.fieldsLaw y, value near (readTests K4) y T E F ≤ φ (backFields z a F) := by
  obtain ⟨Q, q2, q3, q4⟩ := back_coupling hK hconv h87 hy hs hT hl hr ha hfree
  exact ⟨back_class h6 ha q2 q3 (q4.mono fun _ h => h.1), fun E hE φ hφ h => back_bound h6 ha q2 q3 q4 hE hφ h⟩

end Surface

end CriticalFK.P1914
