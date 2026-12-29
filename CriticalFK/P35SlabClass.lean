import CriticalFK.P35FieldNull
import CriticalFK.P50Pins
import CriticalFK.S15DefsFields

/-! P35: **patches away from the two ends** (page 139): with a randomized height and position of the maximum the restricted
field has the null sets of the ordinary field with a free height. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- A path on the window `[-T,T]` from its values on `[0,2T]`. -/
def flat (T : ℝ≥0) (x : MoT.HalfPath) : C(ℝ, ℝ) := glue T (0, x, 0)

theorem measurable_flat (T : ℝ≥0) : Measurable (flat T) :=
  (measurable_glue T).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem flat_apply (T : ℝ≥0) (x : MoT.HalfPath) {t : ℝ} (h : t ∈ Icc (-(T : ℝ)) T) : flat T x t = x (t + T).toNNReal :=
  glue_mid T _ h.1 h.2

variable {T : ℝ≥0} {N : Set C(ℝ, ℝ)}

/-- For events of the window the tails do not matter. -/
theorem Good_local (hloc : ∀ X X' : C(ℝ, ℝ), (∀ t ∈ Icc (-(T : ℝ)) T, X t = X' t) → (X ∈ N ↔ X' ∈ N)) (B : ℝ) (x : MoT.HalfPath) :
    x ∈ Good B T N ↔ flat T x ∉ N := by
  have h : ∀ z, glued B T (x, z) ∈ N ↔ flat T x ∈ N := fun z => hloc _ _ fun t ht => by
    rw [flat_apply T x ht]; exact glue_mid T _ ht.1 ht.2
  change (∀ᵐ z ∂V3.prod V3, glued B T (x, z) ∉ N) ↔ _
  simp only [h]
  exact ⟨fun h' => h'.exists.choose_spec, fun h' => ae_of_all _ fun _ => h'⟩

/-- In the window: Brownian motion from a Lebesgue point. -/
theorem nullAll_local (hN : MeasurableSet N)
    (hloc : ∀ X X' : C(ℝ, ℝ), (∀ t ∈ Icc (-(T : ℝ)) T, X t = X' t) → (X ∈ N ↔ X' ∈ N)) :
    NullAll N ↔ ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, flat T (up x w) ∉ N := by
  rw [nullAll_iff]
  simp only [fun n : ℕ => null_window ((n : ℝ) + 1) T hN, Good_local hloc]
  constructor
  · intro h
    filter_upwards [ae_all_iff.2 h] with x hx
    filter_upwards [ae_all_iff.2 hx, zero_ae] with w hw w0
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2 * T)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ (up x w).continuous.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (up x w t₀)
    have hall : ∀ t ≤ 2 * T, up x w t < (n : ℝ) + 1 := fun t ht => by
      have h1 : up x w t ≤ up x w t₀ := hmax ⟨zero_le, ht⟩
      linarith
    refine hw n ?_ (fun t ht => (hall t ht).le) (hall _ le_rfl)
    have h0 := hall 0 zero_le
    change x + w 0 < _ at h0
    rwa [w0, add_zero] at h0
  · exact fun h n => h.mono fun x hx => hx.mono fun w hw _ _ _ => hw

theorem measurable_addConst : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 + ContinuousMap.const ℝ p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun t => ((continuous_eval_const t).measurable.comp measurable_fst).add measurable_snd

theorem ae_add_iff (c : ℝ) {p : ℝ → Prop} : (∀ᵐ s : ℝ, p (c + s)) ↔ ∀ᵐ s : ℝ, p s := by
  have h := ae_affine (p := p) one_ne_zero c
  simpa only [mul_one] using h

/-- Brownian motion on the line with a Lebesgue height, in the window. -/
theorem line_local (hN : MeasurableSet N)
    (hloc : ∀ X X' : C(ℝ, ℝ), (∀ t ∈ Icc (-(T : ℝ)) T, X t = X' t) → (X ∈ N ↔ X' ∈ N)) :
    (∀ᵐ X ∂muW, ∀ᵐ c : ℝ, X + ContinuousMap.const ℝ c ∉ N) ↔ ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, flat T (up x w) ∉ N := by
  have m1 : Measurable fun p : C(ℝ, ℝ) × ℝ => shiftC T (p.1 + ContinuousMap.const ℝ p.2) :=
    (measurable_shiftR T).comp measurable_addConst
  have mA : MeasurableSet {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N} := by
    have h := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (m1 hN)
    have e : {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N} =
        (fun X => (volume : Measure ℝ) (Prod.mk X ⁻¹' ((fun p : C(ℝ, ℝ) × ℝ => shiftC T (p.1 + ContinuousMap.const ℝ p.2)) ⁻¹' N))) ⁻¹' {0} := by
      ext X
      change (∀ᵐ c : ℝ, _) ↔ volume _ = 0
      rw [ae_iff]
      simp only [not_not]
      rfl
    rw [e]; exact h (measurableSet_singleton 0)
  -- the path seen from `-T`
  have s1 : ∀ X : C(ℝ, ℝ), (∀ᵐ c : ℝ, X + ContinuousMap.const ℝ c ∉ N) ↔
      MoT.Pf.S24_N7.incr (-T) X ∈ {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N} := by
    intro X
    change _ ↔ ∀ᵐ c : ℝ, shiftC T (MoT.Pf.S24_N7.incr (-T) X + ContinuousMap.const ℝ c) ∉ N
    rw [← ae_add_iff (X (-T)) (p := fun c => shiftC T (MoT.Pf.S24_N7.incr (-T) X + ContinuousMap.const ℝ c) ∉ N)]
    refine eventually_congr (ae_of_all _ fun c => ?_)
    have e : shiftC T (MoT.Pf.S24_N7.incr (-T) X + ContinuousMap.const ℝ (X (-T) + c)) = X + ContinuousMap.const ℝ c := by
      ext t
      change X (t + T + -T) - X (-T) + (X (-T) + c) = X t + c
      rw [add_neg_cancel_right]; ring
    rw [e]
  have s2 : (∀ᵐ X ∂muW, ∀ᵐ c : ℝ, X + ContinuousMap.const ℝ c ∉ N) ↔
      ∀ᵐ X ∂muW, X ∈ {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N} := by
    simp only [s1]
    conv_rhs => rw [← muW_incr (-(T : ℝ))]
    exact (ae_map_iff (meas_incr _).aemeasurable mA).symm
  have m2 : Measurable fun p : ℝ × MoT.HalfPath => flat T (up p.1 p.2) := (measurable_flat T).comp measurable_up2
  have s2' := ae_map_iff (μ := W2) (p := fun X => X ∈ {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N})
    meas_gc.aemeasurable mA
  rw [s2, muW, s2']
  have s3 : (∀ᵐ z ∂W2, gc z ∈ {X : C(ℝ, ℝ) | ∀ᵐ c : ℝ, shiftC T (X + ContinuousMap.const ℝ c) ∉ N}) ↔
      ∀ᵐ z ∂W2, z.1 ∈ {w : MoT.HalfPath | ∀ᵐ c : ℝ, flat T (up c w) ∉ N} := by
    refine eventually_congr ?_
    filter_upwards [W2_zero] with z hz
    refine eventually_congr (ae_of_all _ fun c => not_congr (hloc _ _ fun t ht => ?_))
    rw [flat_apply T _ ht]
    change gc z (t + T) + c = c + z.1 (t + T).toNNReal
    rw [gc_apply (hz.1.trans hz.2.symm), val, if_pos (by linarith [ht.1]), add_comm]
  have mB : MeasurableSet {w : MoT.HalfPath | ∀ᵐ c : ℝ, flat T (up c w) ∉ N} := by
    have h := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (m2 hN)
    have e : {w : MoT.HalfPath | ∀ᵐ c : ℝ, flat T (up c w) ∉ N} =
        (fun w => (volume : Measure ℝ) ((fun c => (c, w)) ⁻¹' ((fun p : ℝ × MoT.HalfPath => flat T (up p.1 p.2)) ⁻¹' N))) ⁻¹' {0} := by
      ext w
      change (∀ᵐ c : ℝ, _) ↔ volume _ = 0
      rw [ae_iff]
      simp only [not_not]
      rfl
    rw [e]; exact h (measurableSet_singleton 0)
  have s4 : (∀ᵐ z ∂W2, z.1 ∈ {w : MoT.HalfPath | ∀ᵐ c : ℝ, flat T (up c w) ∉ N}) ↔
      ∀ᵐ w ∂MoT.wiener, w ∈ {w : MoT.HalfPath | ∀ᵐ c : ℝ, flat T (up c w) ∉ N} := by
    have hf : MeasurePreserving (Prod.fst : MoT.HalfPath × MoT.HalfPath → MoT.HalfPath) W2 MoT.wiener := measurePreserving_fst
    conv_rhs => rw [← hf.map_eq]
    exact (ae_map_iff hf.measurable.aemeasurable mB).symm
  rw [s3, s4]
  exact (Measure.ae_ae_comm (p := fun (c : ℝ) (w : MoT.HalfPath) => flat T (up c w) ∉ N) (m2 hN.compl)).symm

/-- The set of points whose fibre is almost surely outside of `F` is measurable. -/
theorem measurableSet_fibre {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : Measurable f) {F : Set γ} (hF : MeasurableSet F) : MeasurableSet {a | ∀ᵐ b ∂ν, f (a, b) ∉ F} := by
  have h := measurable_measure_prodMk_left (ν := ν) (hf hF)
  have e : {a | ∀ᵐ b ∂ν, f (a, b) ∉ F} = (fun a => ν (Prod.mk a ⁻¹' (f ⁻¹' F))) ⁻¹' {0} := by
    ext a
    change (∀ᵐ b ∂ν, _) ↔ ν _ = 0
    rw [ae_iff]
    simp only [not_not]
    rfl
  rw [e]; exact h (measurableSet_singleton 0)

/-- The fields which are outside of `F` for almost every height. -/
def freeNull {U : Window} (F : Set (Fld U)) : Set (Fld U) := {k | ∀ᵐ c : ℝ, shift k c ∉ F}

theorem measurableSet_freeNull {U : Window} {F : Set (Fld U)} (hF : MeasurableSet F) : MeasurableSet (freeNull F) := by
  have mS : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  exact measurableSet_fibre (volume : Measure ℝ) mS hF

/-- The pin is absorbed by the free height. -/
theorem pin_absorb {U : Window} (ρ : Test U) (F : Set (Fld U)) (k : Fld U) : S01.pin ρ k ∈ freeNull F ↔ k ∈ freeNull F := by
  change (∀ᵐ c : ℝ, shift (S01.pin ρ k) c ∉ F) ↔ ∀ᵐ c : ℝ, shift k c ∉ F
  rw [← ae_add_iff (k ρ) (p := fun c => shift (S01.pin ρ k) c ∉ F)]
  refine eventually_congr (ae_of_all _ fun c => ?_)
  have e : shift (S01.pin ρ k) (k ρ + c) = shift k c := by
    apply MoT.S03S2.fext
    intro φ
    have e1 : S01.pin ρ k = shift k (-(k ρ)) := rfl
    rw [e1, P50.shift_apply, P50.shift_apply, P50.shift_apply]
    ring
  rw [e]

/-- The pinned field, tested with a set which does not see the height. -/
theorem pinned_null {U : Window} (hU : U ≤ deletedPlane) (ρ : Test U) {A : Set (Fld U)} (hA : MeasurableSet A)
    (hpin : ∀ k, S01.pin ρ k ∈ A ↔ k ∈ A) :
    (∀ᵐ k ∂S01.pinnedReference U ρ, k ∈ A) ↔
      ∀ᵐ h ∂S01.wholePlaneLaw.map (restrictField deletedPlane), restrictField (U := deletedPlane) U h ∈ A := by
  have mR : Measurable (restrictField (U := deletedPlane) U) := Lib.N2_3R.measurable_restrictField hU
  have mP : Measurable (fun h : PlaneField => S01.pin ρ (restrictField U h)) := P50.measurable_pin_restrict le_top ρ
  have mD : Measurable (restrictField (U := ⊤) deletedPlane) := Lib.N2_3R.measurable_restrictField le_top
  have s1 := ae_map_iff (μ := S01.wholePlaneLaw) (p := fun k => k ∈ A) mP.aemeasurable hA
  have s2 := ae_map_iff (μ := S01.wholePlaneLaw) (p := fun h => restrictField (U := deletedPlane) U h ∈ A) mD.aemeasurable (mR hA)
  refine Iff.trans s1 (Iff.trans ?_ s2.symm)
  refine eventually_congr (ae_of_all _ fun h => ?_)
  rw [hpin, MoT.S03S2.rest_rest hU le_top h]

/-- Exchange of the lateral field and the height for a fixed radial path. -/
theorem path_null {U : Window} (hU : U ≤ deletedPlane) {F : Set (Fld U)} (hF : MeasurableSet F) (X : C(ℝ, ℝ)) :
    (∀ᵐ Y ∂S01.lateralLaw, restrictField (U := deletedPlane) U (P50.fieldOf X Y) ∈ freeNull F) ↔
      ∀ᵐ c : ℝ, X + ContinuousMap.const ℝ c ∉ pathNull (restrictField (U := deletedPlane) U ⁻¹' F) := by
  have mR : Measurable (restrictField (U := deletedPlane) U) := Lib.N2_3R.measurable_restrictField hU
  let f : PlaneField × ℝ → Fld U := fun q => restrictField (U := deletedPlane) U (P50.fieldOf (X + ContinuousMap.const ℝ q.2) q.1)
  have g1 : Measurable fun q : PlaneField × ℝ => X + ContinuousMap.const ℝ q.2 := by
    have h : Measurable fun q : PlaneField × ℝ => (X, q.2) := measurable_const.prodMk measurable_snd
    exact measurable_addConst.comp h
  have g2 := P50.measurable_fieldOf.comp (g1.prodMk measurable_fst)
  have mf : Measurable f := mR.comp g2
  have s5 := Measure.ae_ae_comm (μ := S01.lateralLaw) (ν := (volume : Measure ℝ)) (p := fun Y c => f (Y, c) ∉ F) (mf hF.compl)
  have s6 (Y : PlaneField) : restrictField (U := deletedPlane) U (P50.fieldOf X Y) ∈ freeNull F ↔ ∀ᵐ c : ℝ, f (Y, c) ∉ F := by
    refine eventually_congr (ae_of_all _ fun c => ?_)
    have e : shift (restrictField (U := deletedPlane) U (P50.fieldOf X Y)) c = f (Y, c) := by
      change _ = restrictField (U := deletedPlane) U (P50.fieldOf (X + ContinuousMap.const ℝ c) Y)
      rw [P50.fieldOf_add_const, P50.restrict_shift hU]
    rw [e]
  have s7 (c : ℝ) : (∀ᵐ Y ∂S01.lateralLaw, f (Y, c) ∉ F) ↔
      X + ContinuousMap.const ℝ c ∉ pathNull (restrictField (U := deletedPlane) U ⁻¹' F) := by
    rw [notMem_pathNull]; rfl
  exact (eventually_congr (ae_of_all _ s6)).trans (s5.trans (eventually_congr (ae_of_all _ s7)))

theorem reference_null {A : Set S01.CylinderField} (hA : MeasurableSet A) :
    (∀ᵐ h ∂S01.wholePlaneLaw.map (restrictField deletedPlane), h ∈ A) ↔ ∀ᵐ X ∂muW, ∀ᵐ Y ∂S01.lateralLaw, P50.fieldOf X Y ∈ A := by
  rw [← P50.reference_fieldOf]
  have h1 := ae_map_iff (μ := muW.prod S01.lateralLaw) (p := fun h => h ∈ A) P50.measurable_fieldOf.aemeasurable hA
  have h2 := Measure.ae_prod_iff_ae_ae (μ := muW) (ν := S01.lateralLaw) (p := fun x => Function.uncurry P50.fieldOf x ∈ A)
    (P50.measurable_fieldOf hA)
  exact h1.trans h2

theorem ordinary_free {U : Window} (ρ : Test U) {F : Set (Fld U)} (hF : MeasurableSet F) :
    S15.ordinaryHeightLaw U ρ F = 0 ↔ ∀ᵐ k ∂S01.pinnedReference U ρ, k ∈ freeNull F := by
  have mS : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hcl : S14.SameFieldClass (gaussianReal 0 1) (volume : Measure ℝ) :=
    ⟨gaussianReal_absolutelyContinuous _ one_ne_zero, gaussianReal_absolutelyContinuous' _ one_ne_zero⟩
  have hw : SFinite S01.wholePlaneLaw := by unfold S01.wholePlaneLaw; infer_instance
  have hw0 : SFinite (S01.pinnedReference U ρ) := by unfold S01.pinnedReference; infer_instance
  have h2 := Measure.ae_prod_iff_ae_ae (μ := S01.pinnedReference U ρ) (ν := gaussianReal 0 1)
    (p := fun p : Fld U × ℝ => shift p.1 p.2 ∉ F) (mS hF.compl)
  rw [S15.ordinaryHeightLaw, ae_not_mem_map mS hF, h2]
  exact eventually_congr (ae_of_all _ fun k => ae_congr_class hcl)

/-- The null sets of the ordinary field with a free height. -/
theorem ordinary_null {U : Window} (hU : U ≤ deletedPlane) (ρ : Test U) {F : Set (Fld U)}
    (hF : MeasurableSet F) : S15.ordinaryHeightLaw U ρ F = 0 ↔
      ∀ᵐ X ∂muW, ∀ᵐ c : ℝ, X + ContinuousMap.const ℝ c ∉ pathNull (restrictField (U := deletedPlane) U ⁻¹' F) := by
  have mR : Measurable (restrictField (U := deletedPlane) U) := Lib.N2_3R.measurable_restrictField hU
  have h2 := pinned_null hU ρ (measurableSet_freeNull hF) (pin_absorb ρ F)
  have h3 := reference_null (mR (measurableSet_freeNull hF))
  exact (ordinary_free ρ hF).trans (h2.trans (h3.trans (eventually_congr (ae_of_all _ fun X => path_null hU hF X))))

/-- **Page 139.** -/
theorem slab_class : ∀ (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position],
    S14.SameFieldClass height volume → S14.SameFieldClass position volume →
    ∀ (U : Window) (ρ : Test U), IsCompact (closure (points U)) →
      closure (points U) ⊆ points deletedPlane → (∫ z : ℂ, ρ z) = 1 →
      Measurable (restrictField (U := deletedPlane) U) ∧
      IsProbabilityMeasure (S16.maximumSampler height position) ∧
      S14.SameFieldClass ((S16.maximumSampler height position).map (restrictField U)) (S15.ordinaryHeightLaw U ρ) := by
  intro height position _ _ hh hp U ρ hK hcl hρ
  have hU : U ≤ deletedPlane := subset_closure.trans hcl
  have mR : Measurable (restrictField (U := deletedPlane) U) := Lib.N2_3R.measurable_restrictField hU
  obtain ⟨T', hT', hb⟩ := P50.compact_log_bound (m := 1) (fun _ => U) (fun _ => hK) fun _ => hcl
  lift T' to ℝ≥0 using hT'
  have key : ∀ F : Set (Fld U), MeasurableSet F →
      ((S16.maximumSampler height position).map (restrictField U) F = 0 ↔ S15.ordinaryHeightLaw U ρ F = 0) := by
    intro F hF
    have hN := mR hF
    have hP := measurableSet_pathNull hN
    have hloc : ∀ X X' : C(ℝ, ℝ), (∀ t ∈ Icc (-(T' : ℝ)) T', X t = X' t) →
        (X ∈ pathNull (restrictField (U := deletedPlane) U ⁻¹' F) ↔ X' ∈ pathNull (restrictField (U := deletedPlane) U ⁻¹' F)) := by
      intro X X' h
      refine not_congr (eventually_congr (ae_of_all _ fun Y => ?_))
      change ¬ restrictField U (P50.fieldOf X Y) ∈ F ↔ ¬ restrictField U (P50.fieldOf X' Y) ∈ F
      rw [P50.fieldOf_local hU (hb 0) h Y]
    rw [Measure.map_apply mR hF, maximum_null hh hp hN, nullAll_local hP hloc, ordinary_null hU ρ hF, line_local hP hloc]
  exact ⟨mR, inferInstance, Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).2 h,
    Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).1 h⟩

end CriticalFK.P35
