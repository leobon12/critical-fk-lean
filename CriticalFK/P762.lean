import CriticalFK.P621Plan
import CriticalFK.P230Law
import CriticalFK.P601Geometry
import CriticalFK.P602Base
import CriticalFK.P170Cut

/-! P762: normalizing the total area of an unnormalized pair coupling (`P621.Gap5`).

The map `(r, x) ↦ (r, normalizePair x)` has a Borel left inverse on the support, because the
total area is read from the retained record `r`. So the relation `RawOf` can be pulled back along
the inverse, and no measurability of the existential relation `PairOf` is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P762
open S49 P621
open ST3 (LoopCollection)

/-! ## Scaling a disk state -/

/-- `S08.scaleDiskAt 2`, without `finiteVersion`. -/
def sc (a : ℝ) (d : S04.DiskState) : S04.DiskState :=
  (shift d.1 (Real.log a / 2), a.toNNReal • d.2.1, (Real.sqrt a).toNNReal • d.2.2)

theorem finiteVersion_smul (c : ℝ) (μ : FiniteMeasure ℂ) :
    S04.finiteVersion (ENNReal.ofReal c • (μ : Measure ℂ)) = c.toNNReal • μ := by
  apply Subtype.ext
  have h : ENNReal.ofReal c • (μ : Measure ℂ) = ((c.toNNReal • μ : FiniteMeasure ℂ) : Measure ℂ) :=
    (FiniteMeasure.toMeasure_smul c.toNNReal μ).symm
  rw [h]
  exact S04.finiteVersion_eq _

theorem scaleDiskAt_eq (a : ℝ) (d : S04.DiskState) : S08.scaleDiskAt 2 a d = sc a d :=
  Prod.ext rfl (Prod.ext (finiteVersion_smul _ _) (finiteVersion_smul _ _))

theorem sc_eq_resc {a : ℝ} (ha : 0 < a) (d : S04.DiskState) :
    sc a d = P230.resc (Real.log a / 2) d := by
  have h1 : a.toNNReal = P230.fac (2 * (Real.log a / 2)) := by
    unfold P230.fac
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log ha]
  have h2 : (Real.sqrt a).toNNReal = P230.fac (Real.log a / 2) := by
    unfold P230.fac
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
    congr 2; ring
  unfold sc P230.resc
  rw [h1, h2]

theorem sc_inv {a : ℝ} (ha : 0 < a) (d : S04.DiskState) : sc a⁻¹ (sc a d) = d := by
  rw [sc_eq_resc ha, sc_eq_resc (inv_pos.2 ha), P230.resc_resc, Real.log_inv,
    show Real.log a / 2 + -Real.log a / 2 = 0 by ring, P230.resc_zero]

theorem sc_inv' {a : ℝ} (ha : 0 < a) (d : S04.DiskState) : sc a (sc a⁻¹ d) = d := by
  have h := sc_inv (inv_pos.2 ha) d
  rwa [inv_inv] at h

theorem diskArea_sc {a : ℝ} (ha : 0 ≤ a) (d : S04.DiskState) :
    S08.diskArea (sc a d) = a * S08.diskArea d := by
  show (((a.toNNReal • d.2.1 : FiniteMeasure ℂ) : Measure ℂ) univ).toReal = _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal a ha]
  rfl

theorem measurable_smul_finite :
    Measurable fun p : ℝ≥0 × FiniteMeasure ℂ => p.1 • p.2 := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  exact (measurable_fst.coe_nnreal_ennreal).mul
    (((Measure.measurable_coe hA).comp measurable_subtype_coe).comp measurable_snd)

theorem measurable_sc {X : Type*} [MeasurableSpace X] {a : X → ℝ} {d : X → S04.DiskState}
    (ha : Measurable a) (hd : Measurable d) : Measurable fun x => sc (a x) (d x) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact IGBlueprint.Lib.N25_2.measurable_shiftMap.comp
      (hd.fst.prodMk ((Real.measurable_log.comp ha).div_const 2))
  · exact measurable_smul_finite.comp (ha.real_toNNReal.prodMk hd.snd.fst)
  · exact measurable_smul_finite.comp
      ((Real.continuous_sqrt.measurable.comp ha).real_toNNReal.prodMk hd.snd.snd)

/-! ## One side at the new area -/

theorem sideOf_sc {A : ℝ} (hA : 0 < A) {I : Core} {d : S04.DiskState} {Δ : LoopCollection}
    {z : ℂ} {u : ℝ} (h : SideOf 1 I d Δ z u) : SideOf A I (sc A⁻¹ d) Δ z u := by
  have hs : sc A⁻¹ d = P230.resc (Real.log A⁻¹ / 2) d := sc_eq_resc (inv_pos.2 hA) d
  refine ⟨h.mem, ?_, ?_, ?_, ?_, h.loops⟩
  · rw [hs]
    show P230.resc _ d = S04.diskState 2 (shift d.1 _)
    rw [P230.diskState_shift, ← h.state]
  · have hf := h.field
    rw [Real.log_one, zero_div, neg_zero, P130.shift_zero] at hf
    rw [← hf]
    show chg 2 pWin _ (shift d.1 (Real.log A⁻¹ / 2)) = _
    rw [S08J.chg_shift (P601.conf_discChart ⟨z, h.mem⟩), Real.log_inv, neg_div]
    rfl
  · have ha := h.area
    rw [inv_one, ENNReal.ofReal_one, one_smul] at ha
    rw [← ha]
    exact FiniteMeasure.toMeasure_smul _ _
  · have hl := h.len
    rw [Real.sqrt_one, inv_one, ENNReal.ofReal_one, one_smul] at hl
    rw [← hl, ← Real.sqrt_inv]
    exact FiniteMeasure.toMeasure_smul _ _

/-! ## The normalization and its inverse, with the record retained -/

abbrev Raw := Rec deletedPlane × RawPair
abbrev Nor := Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection)

def fwd (y : Raw) : Nor := (y.1, normalizePair y.2)

def back (x : Nor) : Raw :=
  (x.1, x.2.1.1.1 * Real.sqrt (areaOf x.1),
    (sc (areaOf x.1) x.2.1.2.1.1, sc (areaOf x.1) x.2.1.2.1.2), x.2.1.2.2, x.2.2)

theorem normalizePair_eq (x : RawPair) : normalizePair x =
    (((x.1 / Real.sqrt (rawArea x), S08.diskArea x.2.1.1 / rawArea x),
      (sc (rawArea x)⁻¹ x.2.1.1, sc (rawArea x)⁻¹ x.2.1.2), x.2.2.1), x.2.2.2) := by
  unfold normalizePair
  rw [scaleDiskAt_eq, scaleDiskAt_eq]

theorem measurable_rawArea : Measurable rawArea :=
  (P170.measurable_diskArea.comp measurable_snd.fst.fst).add
    (P170.measurable_diskArea.comp measurable_snd.fst.snd)

theorem measurable_areaOf : Measurable areaOf :=
  P602.measurable_massReal.comp measurable_fst.fst.fst

theorem measurable_normalizePair : Measurable normalizePair := by
  rw [show normalizePair = _ from funext normalizePair_eq]
  have hA := measurable_rawArea
  refine Measurable.prodMk (Measurable.prodMk (Measurable.prodMk ?_ ?_)
    (Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd.snd.fst)) measurable_snd.snd.snd
  · exact measurable_fst.div (Real.continuous_sqrt.measurable.comp hA)
  · exact (P170.measurable_diskArea.comp measurable_snd.fst.fst).div hA
  · exact measurable_sc hA.inv measurable_snd.fst.fst
  · exact measurable_sc hA.inv measurable_snd.fst.snd

theorem measurable_fwd : Measurable fwd :=
  measurable_fst.prodMk (measurable_normalizePair.comp measurable_snd)

theorem measurable_back : Measurable back := by
  have hA : Measurable fun x : Nor => areaOf x.1 := measurable_areaOf.comp measurable_fst
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (Measurable.prodMk (Measurable.prodMk ?_ ?_)
    (Measurable.prodMk measurable_snd.fst.snd.snd measurable_snd.snd)))
  · exact measurable_snd.fst.fst.fst.mul (Real.continuous_sqrt.measurable.comp hA)
  · exact measurable_sc hA measurable_snd.fst.snd.fst.fst
  · exact measurable_sc hA measurable_snd.fst.snd.fst.snd

theorem back_fwd {y : Raw} (h : RawOf y.1 y.2) : back (fwd y) = y := by
  obtain ⟨r, l, ⟨d₁, d₂⟩, t, Δ⟩ := y
  obtain ⟨h0, h1, -⟩ := h
  have hs := (Real.sqrt_pos.2 h0).ne'
  unfold back fwd
  rw [normalizePair_eq]
  dsimp only at h0 h1 hs ⊢
  rw [← h1, div_mul_cancel₀ _ hs, sc_inv' h0, sc_inv' h0]

theorem fraction_fwd {y : Raw} (h : RawOf y.1 y.2) :
    (fwd y).2.1.1.2 = S08.diskArea (fwd y).2.1.2.1.1 := by
  unfold fwd
  rw [normalizePair_eq]
  dsimp only
  rw [diskArea_sc (inv_pos.2 h.1).le, div_eq_inv_mul]

/-- The relation at the normalized pair, read from the recovered raw pair. -/
theorem pairOf_of_back {x : Nor} (hq : x.2.1.1.2 = S08.diskArea x.2.1.2.1.1)
    (h : RawOf (back x).1 (back x).2) : PairOf x.1 x.2.1 x.2.2 := by
  obtain ⟨r, ⟨⟨s, v⟩, ⟨d₁, d₂⟩, t⟩, Δ⟩ := x
  obtain ⟨h0, h1, h2, h3, -, z₁, z₂, u₁, u₂, k1, k2, k3⟩ := h
  have hA : 0 < areaOf r := lt_of_lt_of_eq h0 h1
  dsimp only [back] at hq h2 h3 k1 k2 k3 ⊢
  have e1 := sideOf_sc hA k1
  have e2 := sideOf_sc hA k2
  rw [sc_inv hA] at e1 e2
  refine ⟨z₁, z₂, u₁, u₂, e1, e2, Prod.ext ?_ ?_, k3⟩
  · exact (eq_div_iff (Real.sqrt_pos.2 hA).ne').2 h2
  · rw [diskArea_sc hA.le, ← hq] at h3
    exact (eq_div_iff hA.ne').2 ((mul_comm _ _).trans h3)

/-! ## The coupling -/

theorem Gap5_of : CriticalFK.P621.Gap5 := by
  rintro J L ⟨hJ, hR, hL⟩
  have mW : MeasurableSet {r : Rec deletedPlane | areaOf r ∈ Icc 1 (Real.exp 1)} :=
    measurable_areaOf measurableSet_Icc
  have mV : MeasurableSet rawWindow := measurable_rawArea measurableSet_Icc
  set W : Set Raw := Prod.fst ⁻¹' {r : Rec deletedPlane | areaOf r ∈ Icc 1 (Real.exp 1)}
  have hWV : L.restrict W = L.restrict (Prod.snd ⁻¹' rawWindow) := by
    refine Measure.restrict_congr_set (hL.mono fun y hy => propext ?_)
    show areaOf y.1 ∈ Icc (1 : ℝ) (Real.exp 1) ↔ rawArea y.2 ∈ Icc (1 : ℝ) (Real.exp 1)
    rw [hy.2.1]
  have hL' : ∀ᵐ y ∂L.restrict W, RawOf y.1 y.2 := ae_restrict_of_ae hL
  refine ⟨(L.restrict W).map fwd, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_fwd]
    show (L.restrict W).map Prod.fst = _
    rw [← hJ, Measure.restrict_map measurable_fst mW]
  · rw [Measure.map_map measurable_snd measurable_fwd]
    show (L.restrict W).map (normalizePair ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_normalizePair measurable_snd, hWV,
      ← Measure.restrict_map measurable_snd mV, hR]
  · have a1 : ∀ᵐ x ∂(L.restrict W).map fwd, x.2.1.1.2 = S08.diskArea x.2.1.2.1.1 :=
      (ae_map_iff measurable_fwd.aemeasurable (measurableSet_eq_fun measurable_snd.fst.fst.snd
        (P170.measurable_diskArea.comp measurable_snd.fst.snd.fst.fst))).2
        (hL'.mono fun y hy => fraction_fwd hy)
    have hb : ((L.restrict W).map fwd).map back = L.restrict W := by
      rw [Measure.map_map measurable_back measurable_fwd,
        Measure.map_congr (hL'.mono fun y hy => back_fwd hy : back ∘ fwd =ᵐ[L.restrict W] id),
        Measure.map_id]
    have a2 : ∀ᵐ x ∂(L.restrict W).map fwd, RawOf (back x).1 (back x).2 := by
      rw [← hb] at hL'
      exact ae_of_ae_map measurable_back.aemeasurable hL'
    filter_upwards [a1, a2] with x h1 h2
    exact pairOf_of_back h1 h2

#print axioms Gap5_of
end CriticalFK.P762
