import CriticalFK.P50FieldBasics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S03S2 MoT.Pf.S24_N7
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open S01

theorem translated_path_lateral_ae (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {E : Set CylinderField} (hE : MeasurableSet E)
    (hloc : ∀ (X X' : C(ℝ, ℝ)) (Y : PlaneField),
      (∀ t ∈ Icc (-T) T, X t = X' t) → (fieldOf X Y ∈ E ↔ fieldOf X' Y ∈ E))
    (hconst : ∀ (h : CylinderField) (c : ℝ), shift h c ∈ E ↔ h ∈ E)
    (h : ∀ᵐ h ∂wholePlaneLaw, restrictField deletedPlane h ∈ E) :
    ∀ᵐ p ∂twoSided.prod (volume : Measure ℝ), ∀ᵐ Y ∂lateralLaw,
      fieldOf (shiftC p.2 (shapePath a p.1)) Y ∈ E := by
  have hb : ∀ᵐ p ∂muW.prod lateralLaw, fieldOf p.1 p.2 ∈ E := by
    have he : ∀ᵐ h ∂wholePlaneLaw.map (restrictField deletedPlane), h ∈ E :=
      (ae_map_iff (Lib.N2_3R.measurable_restrictField le_top).aemeasurable hE).2 h
    rw [← reference_fieldOf] at he
    exact (ae_map_iff measurable_fieldOf.aemeasurable hE).1 he
  have hb' : ∀ᵐ Y ∂lateralLaw, ∀ᵐ X ∂muW, fieldOf X Y ∈ E :=
    (Measure.ae_ae_comm (p := fun X Y => fieldOf X Y ∈ E)
      (hE.preimage measurable_fieldOf)).1
      (Measure.ae_ae_of_ae_prod hb)
  have hm : Measurable (fun p : TwoSided × ℝ => shiftC p.2 (shapePath a p.1)) :=
    S24N8A.measurable_shift2.comp
      ((measurable_shapePath a).comp measurable_fst |>.prodMk measurable_snd)
  have hp : ∀ᵐ Y ∂lateralLaw, ∀ᵐ p ∂twoSided.prod (volume : Measure ℝ),
      fieldOf (shiftC p.2 (shapePath a p.1)) Y ∈ E := by
    filter_upwards [hb'] with Y hY
    apply translated_shapePath_ae a hT
      (hE.preimage (measurable_fieldOf.comp (measurable_id.prodMk measurable_const)))
    · exact fun X X' hXX' => hloc X X' Y hXX'
    · intro X c
      change fieldOf (X + ContinuousMap.const ℝ c) Y ∈ E ↔ fieldOf X Y ∈ E
      rw [fieldOf_add_const]
      exact hconst _ _
    · exact hY
  have hp' : ∀ᵐ p ∂twoSided.prod (volume : Measure ℝ), ∀ᵐ Y ∂lateralLaw,
      fieldOf (shiftC p.2 (shapePath a p.1)) Y ∈ E :=
    (Measure.ae_ae_comm (p := fun (Y : PlaneField) (p : TwoSided × ℝ) =>
      fieldOf (shiftC p.2 (shapePath a p.1)) Y ∈ E)
      (hE.preimage (measurable_fieldOf.comp
      ((hm.comp measurable_snd).prodMk measurable_fst)))).1 hp
  exact hp'

theorem measurable_seenPair (a : ℝ) : Measurable
    (fun q : (TwoSided × ℝ) × PlaneField =>
      fieldOf (shiftC (-q.1.2) (shapePath a q.1.1)) (S04L4.dil ⊤ (-q.1.2) q.2)) := by
  have hm : Measurable (fun q : (TwoSided × ℝ) × PlaneField =>
      fieldOf (shapePath a q.1.1) q.2) :=
    measurable_fieldOf.comp
      (((measurable_shapePath a).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have ht := measurable_translate.comp (hm.prodMk (measurable_snd.comp measurable_fst))
  simpa only [Function.comp_def, translate_fieldOf] using ht

theorem translated_fieldOf_ae (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {E : Set CylinderField} (hE : MeasurableSet E)
    (hloc : ∀ (X X' : C(ℝ, ℝ)) (Y : PlaneField),
      (∀ t ∈ Icc (-T) T, X t = X' t) → (fieldOf X Y ∈ E ↔ fieldOf X' Y ∈ E))
    (hconst : ∀ (h : CylinderField) (c : ℝ), shift h c ∈ E ↔ h ∈ E)
    (h : ∀ᵐ h ∂wholePlaneLaw, restrictField deletedPlane h ∈ E) :
    ∀ᵐ q ∂(twoSided.prod lateralLaw).prod (volume : Measure ℝ),
      translateCylinder q.2 (fieldOf (shapePath a q.1.1) q.1.2) ∈ E := by
  have hp' := translated_path_lateral_ae a hT hE hloc hconst h
  have hn := ((MeasurePreserving.id twoSided).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).quasiMeasurePreserving.ae hp'
  have hs : ∀ᵐ p ∂twoSided.prod (volume : Measure ℝ), ∀ᵐ Y ∂lateralLaw,
      fieldOf (shiftC (-p.2) (shapePath a p.1)) (S04L4.dil ⊤ (-p.2) Y) ∈ E := by
    filter_upwards [hn] with p hp
    exact (S04L4.mp_dil .cylinder (-p.2)).quasiMeasurePreserving.ae hp
  have hs' := (Measure.ae_prod_iff_ae_ae (hE.preimage (measurable_seenPair a))).2 hs
  have hperm : MeasurePreserving
      (fun q : (TwoSided × PlaneField) × ℝ => ((q.1.1, q.2), q.1.2))
      ((twoSided.prod lateralLaw).prod (volume : Measure ℝ))
      ((twoSided.prod (volume : Measure ℝ)).prod lateralLaw) :=
    ((measurePreserving_prodAssoc twoSided volume lateralLaw).symm _).comp
      (((MeasurePreserving.id twoSided).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc twoSided lateralLaw volume))
  filter_upwards [hperm.quasiMeasurePreserving.ae hs'] with q hq
  rwa [translate_fieldOf]

def sampleOf (p : TwoSided × PlaneField) : ShapeSample := (p.1.2.2, p.1.2.1, p.2)

theorem mp_sampleOf : MeasurePreserving sampleOf (twoSided.prod lateralLaw) shapeLaw :=
  (measurePreserving_prodAssoc vectorWiener vectorWiener lateralLaw).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id lateralLaw)).comp
      (measurePreserving_snd.prod (MeasurePreserving.id lateralLaw)))

theorem condPos_zero_ae (a : ℝ) : ∀ᵐ b ∂vectorWiener, condPos 1 a b 0 = 0 := by
  have h0 (i : Fin 3) : ∀ᵐ b ∂vectorWiener, b i 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae zero_ae
  filter_upwards [h0 0, h0 1, h0 2] with b hb0 hb1 hb2
  simp [condPos, hb0, hb1, hb2]

theorem shape_fieldOf_ae (a : ℝ) :
    ∀ᵐ p ∂twoSided.prod lateralLaw, cylinderShape a (sampleOf p) = fieldOf (shapePath a p.1) p.2 := by
  have hpair : ∀ᵐ p ∂vectorWiener.prod vectorWiener,
      condPos 1 a p.1 0 = 0 ∧ condPos 1 a p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_fst.ae (condPos_zero_ae a)).and
      (Measure.quasiMeasurePreserving_snd.ae (condPos_zero_ae a))
  have hz : ∀ᵐ b ∂twoSided, condPos 1 a b.2.1 0 = 0 ∧ condPos 1 a b.2.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hpair
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with p hp
  have he (t : ℝ) : radialDeficit a (sampleOf p) t = -shapePath a p.1 t := by
    rw [shapePath_apply]
    unfold radialDeficit sampleOf
    by_cases ht : 0 ≤ t
    · simp [ht, Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr ht), hp.1]
    · simp [ht, Real.toNNReal_eq_zero.mpr (not_le.mp ht).le, hp.2]
  unfold cylinderShape lateralField fieldOf S03F3.radFld
  simp only [he, reg_neg (loc_cont (log_cont_deleted _)), sub_neg_eq_add]
  rfl

/-- Transfer of any measurable finite-window event invariant under additive constants. -/
theorem translated_shape_ae (a : ℝ) (hma : Measurable (cylinderShape a))
    {T : ℝ} (hT : 0 ≤ T) {E : Set CylinderField} (hE : MeasurableSet E)
    (hloc : ∀ (X X' : C(ℝ, ℝ)) (Y : PlaneField),
      (∀ t ∈ Icc (-T) T, X t = X' t) → (fieldOf X Y ∈ E ↔ fieldOf X' Y ∈ E))
    (hconst : ∀ (h : CylinderField) (c : ℝ), shift h c ∈ E ↔ h ∈ E)
    (h : ∀ᵐ h ∂wholePlaneLaw, restrictField deletedPlane h ∈ E) :
    ∀ᵐ q ∂shapeLaw.prod (volume : Measure ℝ), translateCylinder q.2 (cylinderShape a q.1) ∈ E := by
  have hp := mp_sampleOf.prod (MeasurePreserving.id (volume : Measure ℝ))
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable
    (hE.preimage (measurable_translate.comp
      ((hma.comp measurable_fst).prodMk measurable_snd)))).2
  filter_upwards [translated_fieldOf_ae a hT hE hloc hconst h,
    Measure.quasiMeasurePreserving_fst.ae (shape_fieldOf_ae a)] with p hp he
  change translateCylinder p.2 (cylinderShape a (sampleOf p.1)) ∈ E
  rwa [he]

end CriticalFK.P50
