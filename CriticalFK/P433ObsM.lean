import CriticalFK.P433Obs

/-! P433, part T2: the state seen from a real point is a Borel function of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η : ℝ}

attribute [local irreducible] dsk dskR affChart Real.exp chg

/-! ## Measurability -/

theorem measurable_medOf {T : Type} [MeasurableSpace T] {κ : T → Measure ℝ} (h : Measurable κ) : Measurable fun t => med (κ t) := by
  have mI : ∀ S : Set ℝ, MeasurableSet S → Measurable fun t => κ t S := fun S hS => (Measure.measurable_coe hS).comp h
  let Big : T → ℝ → Prop := fun t a => 0 < a ∧ κ t univ ≤ 2 * κ t (Icc (-a) a)
  refine measurable_of_Iio fun r => ?_
  have hB : ∀ q : ℚ, MeasurableSet {t | Big t q} := fun q =>
    (MeasurableSet.const _).inter (measurableSet_le (mI _ MeasurableSet.univ) ((mI _ measurableSet_Icc).const_mul 2))
  have mono : ∀ {t a b}, Big t a → a ≤ b → Big t b := fun {t a b} ha hab => ⟨ha.1.trans_le hab, ha.2.trans (mul_le_mul_right (icc_mono _ hab) _)⟩
  have e : (fun t => med (κ t)) ⁻¹' Iio r = (⋃ q : ℚ, {t | (q : ℝ) < r ∧ Big t q}) ∪ ({_t | 0 < r} ∩ (⋃ q : ℚ, {t | Big t q})ᶜ) := by
    ext t
    have hbd : BddBelow {a | Big t a} := ⟨0, fun a ha => ha.1.le⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    change sInf {a | Big t a} < r ↔ _
    constructor
    · intro H
      by_cases hne : {a | Big t a}.Nonempty
      · obtain ⟨a, ha, har⟩ := (csInf_lt_iff hbd hne).1 H
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn har
        exact Or.inl ⟨q, h2, mono ha h1.le⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, Real.sInf_empty] at H
        refine Or.inr ⟨H, ?_⟩
        rintro ⟨q, hq⟩
        exact (hne ▸ (show (q : ℝ) ∈ {a | Big t a} from hq) : (q : ℝ) ∈ (∅ : Set ℝ))
    · rintro (⟨q, h1, h2⟩ | ⟨h1, h2⟩)
      · exact (csInf_le hbd h2).trans_lt h1
      · have : {a | Big t a} = ∅ := by
          refine eq_empty_of_forall_notMem fun a ha => h2 ?_
          obtain ⟨q, hq⟩ := exists_rat_gt a
          exact ⟨q, mono ha hq.le⟩
        rw [this, Real.sInf_empty]; exact h1
  rw [e]
  exact (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (hB q)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion hB).compl)

theorem fv_fin {E : Type*} [MeasurableSpace E] (μ : Measure E) : IsFiniteMeasure (fv μ : Measure E) := inferInstance

theorem measurable_fvM {E T : Type} [MeasurableSpace E] [MeasurableSpace T] {κ : T → Measure E} (h : Measurable κ) :
    Measurable fun t => (fv (κ t) : Measure E) := by
  refine (congrArg Measurable (funext fun t => ?_)).mp (P435.measurable_fv h)
  by_cases ht : κ t univ < ⊤
  · rw [fv_coe ht, P435.fv_eq ht]
  · have h2 : ¬ IsFiniteMeasure (κ t) := fun h1 => ht h1.measure_univ_lt_top
    have e1 : fv (κ t) = 0 := dite_eq_right h2
    rw [e1]; exact ite_eq_right ht

theorem measurable_arM : Measurable (ar η) :=
  (Measure.measurable_map _ Complex.continuous_exp.measurable).comp ((P99.measurable_stripArea η).comp (measurable_chg η S06O2.conf_exp))

theorem meas_cen {T : Type} [MeasurableSpace T] {L : T → FiniteMeasure ℝ} (mL : Measurable fun t => (L t : Measure ℝ)) (p : ℝ) :
    Measurable fun t => cen p (L t) := by
  have mx : Measurable fun x : ℝ => x - p := by fun_prop
  refine measurable_const.prodMk (Real.measurable_log.comp ?_)
  simp only [FiniteMeasure.toMeasure_map]
  exact measurable_medOf ((Measure.measurable_map _ mx).comp mL)

theorem meas_fmap {T E : Type} [MeasurableSpace T] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace.CountablyGenerated E]
    {L : T → FiniteMeasure E} (mL : Measurable fun t => (L t : Measure E)) {φ : T → E → ℂ} (mφ : Measurable fun q : T × E => φ q.1 q.2) :
    Measurable fun t => (L t).map (φ t) := by
  refine (congrArg Measurable (funext fun t => ?_)).mp (P91.measurable_finiteVersion.comp (P88.measurable_map_family mL (fun t => inferInstance) mφ))
  refine Subtype.ext ?_
  exact (fv_coe (measure_lt_top _ _)).trans (FiniteMeasure.toMeasure_map _ _).symm

theorem meas_aff (η p : ℝ) : Measurable fun q : HField × ℝ => (chg η hWin (affChart (Real.exp q.2) p) q.1 : HField) :=
  S05M6.measurable_chg_family (Ω := ℝ) η (U := hWin) (V := hWin) (F := fun a => affChart (Real.exp a) p) (fun a => S24N15A.conf_aff _ p (Real.exp_pos a))
    fun z _ => by unfold affChart; fun_prop

theorem meas_dsk {T : Type} [MeasurableSpace T] {θ : T → ℝ × ℝ} (h : Measurable θ) : Measurable fun q : T × ℂ => dsk (θ q.1) q.2 := by
  have h1 : Measurable fun q : T × ℂ => (θ q.1, q.2) := (h.comp measurable_fst).prodMk measurable_snd
  exact Measurable.comp (g := Function.uncurry dsk) continuous_dsk.measurable h1

theorem meas_dskR {T : Type} [MeasurableSpace T] {θ : T → ℝ × ℝ} (h : Measurable θ) : Measurable fun q : T × ℝ => dskR (θ q.1) q.2 := by
  have h1 : Measurable fun q : T × ℝ => (θ q.1, q.2) := (h.comp measurable_fst).prodMk measurable_snd
  exact Measurable.comp (g := Function.uncurry dskR) continuous_dskR.measurable h1

theorem meas_field {T : Type} [MeasurableSpace T] {k : T → HField} (mk : Measurable k) {x : T → ℝ} (mx : Measurable x) (η p : ℝ) :
    Measurable fun t => (chg η quantumStrip Complex.exp (chg η hWin (affChart (Real.exp (x t)) p) (k t)) : S04.StripField) := by
  have h1 : Measurable fun t => (chg η hWin (affChart (Real.exp (x t)) p) (k t) : HField) :=
    Measurable.comp (g := fun q : HField × ℝ => (chg η hWin (affChart (Real.exp q.2) p) q.1 : HField)) (meas_aff η p) (mk.prodMk mx)
  exact (measurable_chg η S06O2.conf_exp).comp h1

theorem meas_geoC {T : Type} [MeasurableSpace T] {k : T → HField} (mk : Measurable k) {L : T → FiniteMeasure ℝ}
    (mL : Measurable fun t => (L t : Measure ℝ)) {A : T → FiniteMeasure ℂ} (mA : Measurable fun t => (A t : Measure ℂ)) (η p : ℝ) :
    Measurable fun t => GeoC η p (k t) (L t) (A t) := by
  have mθ := meas_cen mL p
  have m1 := meas_field mk (x := fun t => (cen p (L t)).2) mθ.snd η p
  have m2 := meas_fmap mA (φ := fun t => dsk (cen p (L t))) (meas_dsk mθ)
  have m3 := meas_fmap mL (φ := fun t => dskR (cen p (L t))) (meas_dskR mθ)
  exact m1.prodMk (m2.prodMk m3)

/-- **The state is a Borel function of the field.** -/
theorem measurable_Sta (η p : ℝ) : Measurable (Sta η p) :=
  meas_geoC measurable_id (measurable_fvM (P285.measurable_lenM η)) (measurable_fvM measurable_arM) η p

end CriticalFK.P433
