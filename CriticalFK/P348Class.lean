import CriticalFK.P348Shift
import CriticalFK.P342Main
import CriticalFK.P40Reference
import IGBlueprint.Lib.N43_3FinMirFld

/-! P348: well inside a disk the zero boundary field has the null sets of the gauge field; the same for the class modulo the
period; so the pair of the gauge has the null sets of two independent zero boundary fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 LQGMetric S10 S15

section One
variable {r : ℝ} {V : Window}

/-- Constants do not change the null sets. -/
theorem const_null (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r)) (c : ℝ)
    {F : Set (Fld V)} (hF : MeasurableSet F) :
    (∀ᵐ h ∂S01.diskLaw 0 r, shift (restrictField V h) c ∉ F) ↔ ∀ᵐ h ∂S01.diskLaw 0 r, restrictField V h ∉ F := by
  have key : ∀ (c : ℝ) {F : Set (Fld V)}, MeasurableSet F → (∀ᵐ h ∂S01.diskLaw 0 r, restrictField V h ∉ F) →
      ∀ᵐ h ∂S01.diskLaw 0 r, shift (restrictField V h) c ∉ F := fun c F hF h => by
    obtain ⟨κ, -, -, H0⟩ := shift_set hr hV hVr
    obtain ⟨B, hB, H⟩ := H0 |c|
    have h1 := H (fun _ => c) (fun z _ => InnerProductSpace.harmonicAt_const c) (fun _ _ => le_rfl) F hF
    rw [ae_iff] at h ⊢
    simp only [not_not] at h ⊢
    rw [h, mul_zero, nonpos_iff_eq_zero, sq_eq_zero_iff] at h1
    exact h1
  refine ⟨fun h => ?_, key c hF⟩
  have mS : Measurable fun k : Fld V => shift k c := Lib.N25_2.measurable_add_fld _
  have h1 := key (-c) (F := (fun k : Fld V => shift k c) ⁻¹' F) (mS hF) h
  refine h1.mono fun k hk hkF => hk ?_
  have e : shift (shift (restrictField V k) (-c)) c = restrictField V k := by
    refine fext fun φ => ?_
    rw [P50.shift_apply, P50.shift_apply]; ring
  change shift (shift (restrictField V k) (-c)) c ∈ F
  rwa [e]

theorem free_null (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    {F : Set (Fld V)} (hF : MeasurableSet F) :
    (∀ᵐ h ∂S01.diskLaw 0 r, restrictField V h ∈ P35.freeNull F) ↔ ∀ᵐ h ∂S01.diskLaw 0 r, restrictField V h ∉ F := by
  have hP := P53.disk_probability 0 hr
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have mS : Measurable fun p : Fld V × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have h1 : MeasurableSet {p : Fld (Dk r) × ℝ | shift (restrictField V p.1) p.2 ∉ F} :=
    (mS.comp ((mR.comp measurable_fst).prodMk measurable_snd)) hF.compl
  have h2 := Measure.ae_ae_comm (μ := S01.diskLaw 0 r) (ν := (volume : Measure ℝ))
    (p := fun h c => shift (restrictField V h) c ∉ F) h1
  change (∀ᵐ h ∂S01.diskLaw 0 r, ∀ᵐ c : ℝ, shift (restrictField V h) c ∉ F) ↔ _
  rw [h2, eventually_congr (ae_of_all _ fun c => const_null hr hV hVr c hF)]
  exact eventually_const

theorem pinned_null (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    (hne : (points V).Nonempty) (ρ : Test V) (hρ : (∫ z, ρ z) = 1) {F : Set (Fld V)} (hF : MeasurableSet F) :
    (∀ᵐ k ∂S01.pinnedReference V ρ, k ∈ P35.freeNull F) ↔ ∀ᵐ h ∂S01.diskLaw 0 r, restrictField V h ∉ F := by
  rw [← free_null hr hV hVr hF]
  exact P342.gff_null (P53.disk_greenian 0 hr) ⟨hV, hVr⟩ hne ρ hρ (P35.measurableSet_freeNull hF) (P35.pin_absorb ρ F)

/-- The ordinary field with a free height. -/
theorem height_class (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    (hne : (points V).Nonempty) (ρ : Test V) (hρ : (∫ z, ρ z) = 1) :
    S14.SameFieldClass (ordinaryHeightLaw V ρ) ((S01.diskLaw 0 r).map (restrictField V)) := by
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have key : ∀ F : Set (Fld V), MeasurableSet F → (ordinaryHeightLaw V ρ F = 0 ↔ (S01.diskLaw 0 r).map (restrictField V) F = 0) := by
    intro F hF
    rw [P35.ordinary_free ρ hF, pinned_null hr hV hVr hne ρ hρ hF, P35.ae_not_mem_map mR hF]
  exact ⟨Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).2 h,
    Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).1 h⟩

/-- A periodic property for almost every phase holds for almost every constant. -/
theorem phase_real {p : ℝ → Prop} (hp : ∀ (c : ℝ) (n : ℤ), p (c + n * commonPeriod) ↔ p c) :
    (∀ᵐ u ∂phaseLaw, p (commonPeriod * u)) ↔ ∀ᵐ c : ℝ, p c := by
  have h0 := commonPeriod_pos
  constructor
  · intro h
    rw [phaseLaw, ae_restrict_iff' measurableSet_Icc] at h
    have h1 : ∀ᵐ u : ℝ, ∀ n : ℤ, u + n ∈ Icc (0 : ℝ) 1 → p (commonPeriod * (u + n)) :=
      ae_all_iff.2 fun n => (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving.ae h
    have h2 : ∀ᵐ u : ℝ, p (commonPeriod * u) := by
      filter_upwards [h1] with u hu
      have h3 := hu (-⌊u⌋) ⟨by push_cast; linarith [Int.floor_le u], by push_cast; linarith [Int.lt_floor_add_one u]⟩
      rw [show commonPeriod * (u + ((-⌊u⌋ : ℤ) : ℝ)) = commonPeriod * u + ((-⌊u⌋ : ℤ) : ℝ) * commonPeriod by ring] at h3
      exact (hp _ _).1 h3
    have h4 := (P35.ae_affine (p := p) h0.ne' 0)
    simp only [zero_add] at h4
    refine h4.1 (h2.mono fun u hu => ?_)
    rwa [mul_comm] at hu
  · intro h
    have h4 := (P35.ae_affine (p := p) h0.ne' 0).2 h
    refine ae_restrict_of_ae (h4.mono fun u hu => ?_)
    rwa [zero_add, mul_comm] at hu

/-- The class modulo the period. -/
theorem aux_class (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    (hne : (points V).Nonempty) :
    S14.SameFieldClass (auxiliaryLaw.map (localField V))
      ((S01.diskLaw 0 r).map fun h => reduceField commonPeriod (restrictField V h)) := by
  have hW : IsProbabilityMeasure S01.wholePlaneLaw := P53.wholePlane_probability
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have mR' : Measurable (restrictField (U := ⊤) V) := Lib.N2_3R.measurable_restrictField le_top
  have mr : Measurable (reduceField (U := V) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have mS : Measurable fun p : Fld V × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have mL := P200.Aux.measurable_part V
  have hρ : (∫ z, unitTest V z) = 1 := Lib.N25_2Pin.mass_unitTest hne
  have mA : Measurable fun x : PlaneField × ℝ => addPhase x.1 x.2 := by
    have : (fun x : PlaneField × ℝ => addPhase x.1 x.2) =
        fun x => reduceField commonPeriod (shift x.1 (commonPeriod * x.2)) := funext fun x => by
      rw [MoT.S03F1.shift_eq_addConst]; rfl
    rw [this]
    exact (Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_shiftMap.comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  have key : ∀ A : Set (LocalAuxiliaryField V), MeasurableSet A → (auxiliaryLaw.map (localField V) A = 0 ↔
      (S01.diskLaw 0 r).map (fun h => reduceField commonPeriod (restrictField V h)) A = 0) := by
    intro A hA
    set F : Set (Fld V) := reduceField commonPeriod ⁻¹' A with hFd
    have hF : MeasurableSet F := mr hA
    rw [P35.ae_not_mem_map mL hA, P35.ae_not_mem_map (show Measurable fun h : Fld (Dk r) => reduceField commonPeriod (restrictField V h) from mr.comp mR) hA, ← phaseMixture_eq _ P40.wholePlaneLaw_normalized.1, phaseMixture,
      ae_map_iff (p := fun J => localField V J ∉ A) mA.aemeasurable (mL hA.compl)]
    have e1 : ∀ x : PlaneField × ℝ, localField V (addPhase x.1 x.2) ∉ A ↔
        shift (restrictField V x.1) (commonPeriod * x.2) ∉ F := fun x => by
      have h1 : localField V (addPhase x.1 x.2) = reduceField commonPeriod (shift (restrictField V x.1) (commonPeriod * x.2)) := by
        change (reduceField commonPeriod (LQGMetric.addConst x.1 (commonPeriod * x.2))).part V = _
        rw [← MoT.S03F1.shift_eq_addConst, Lib.N43_3Fin.Mir.part_red commonPeriod_pos, Lib.N21_2.restrict_shift le_top]
      rw [h1]; rfl
    rw [eventually_congr (ae_of_all _ e1)]
    have h2 := Measure.ae_prod_iff_ae_ae (μ := S01.wholePlaneLaw) (ν := phaseLaw)
      (p := fun x : PlaneField × ℝ => shift (restrictField V x.1) (commonPeriod * x.2) ∉ F)
      ((mS.comp ((mR'.comp measurable_fst).prodMk (measurable_const.mul measurable_snd))) hF.compl)
    have h3 : ∀ k : Fld V, (∀ᵐ u ∂phaseLaw, shift k (commonPeriod * u) ∉ F) ↔ k ∈ P35.freeNull F := fun k =>
      phase_real (p := fun c => shift k c ∉ F) fun c n => by
        have e : shift k (c + n * commonPeriod) = shift (shift k c) (n * commonPeriod) := by
          refine fext fun φ => ?_
          rw [P50.shift_apply, P50.shift_apply, P50.shift_apply]; ring
        rw [e]
        change ¬ reduceField commonPeriod _ ∈ A ↔ ¬ reduceField commonPeriod _ ∈ A
        rw [show reduceField commonPeriod (shift (shift k c) (n * commonPeriod)) = reduceField commonPeriod (shift k c) from
          (Quot.sound ⟨n, rfl⟩).symm]
    rw [h2, eventually_congr (ae_of_all _ fun x => h3 _)]
    have h4 := pinned_null hr hV hVr hne (unitTest V) hρ hF
    rw [S01.pinnedReference, ae_map_iff (p := fun k => k ∈ P35.freeNull F) ((P50.measurable_pin_restrict le_top _).aemeasurable) (P35.measurableSet_freeNull hF),
      eventually_congr (ae_of_all _ fun x => P35.pin_absorb _ F (restrictField V x))] at h4
    exact h4
  exact ⟨Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).2 h,
    Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).1 h⟩

end One

/-- A pair of fields read in a window. -/
def readPair (V : Window) {D : Window} (p : Fld D × Fld D) : LocalPair V :=
  (restrictField V p.1, reduceField commonPeriod (restrictField V p.2))

/-- **Two independent zero boundary fields have the class of the gauge pair.** -/
theorem pair_class {r R : ℝ} {V : Window} (hr : 0 < r) (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    (hVR : closure (points V) ⊆ Metric.ball 0 R) (hne : (points V).Nonempty) :
    S14.SameFieldClass (prototypePairLaw V R) (((S01.diskLaw 0 r).prod (S01.diskLaw 0 r)).map (readPair V)) := by
  have hP := P53.disk_probability 0 hr
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have mr : Measurable (reduceField (U := V) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have hρ : (∫ z, unitTest V z) = 1 := Lib.N25_2Pin.mass_unitTest hne
  have h1 := (P342.localclass V R (unitTest V) hV hVR hρ).2.2
  have h2 := height_class hr hV hVr hne (unitTest V) hρ
  have h3 := aux_class hr hV hVr hne
  have e : ((S01.diskLaw 0 r).prod (S01.diskLaw 0 r)).map (readPair V) = ((S01.diskLaw 0 r).map (restrictField V)).prod
      ((S01.diskLaw 0 r).map fun h => reduceField commonPeriod (restrictField V h)) :=
    (Measure.map_prod_map _ _ mR (mr.comp mR)).symm
  have hf3 : SFinite S01.wholePlaneLaw := by unfold S01.wholePlaneLaw; infer_instance
  have hf4 : SFinite (ordinaryHeightLaw V (unitTest V)) := by unfold ordinaryHeightLaw S01.pinnedReference; infer_instance
  rw [e]
  exact ⟨h1.1.trans (h2.1.prod h3.1), (h2.2.prod h3.2).trans h1.2⟩

end CriticalFK.P348
