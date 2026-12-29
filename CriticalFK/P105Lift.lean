import CriticalFK.S05DefsStrip
import CriticalFK.P105Wedge
import MoT.S06O2X
import MoT.S04L4F
import MoT.S04B2I
import MoT.S03S2A

/-! P105: the two lift laws as products of a radial law and the lateral field; translation
invariance, measurability of the field, the likelihood on the past, the Haar factor of the
maximum gauge, and the first-hit gauge of the wedge with constant `drift γ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Pf.S24_N7
open scoped NNReal ENNReal Real

namespace CriticalFK.P105
open CriticalFK.S05

/-- The lateral half-plane field. -/
abbrev latLaw : Measure HField := gaussField hWin latH

theorem drift_pos {γ : ℝ} (h : Subcritical γ) : 0 < S05.drift γ := by
  have h0 : 0 < γ := h.1
  have h2 : γ < 2 := h.2.2
  unfold S05.drift
  rw [sub_pos, div_lt_div_iff₀ two_pos h0]
  nlinarith

theorem wedge_drift {γ : ℝ} (h : 0 < γ) : wedgeDrift γ 2 = S05.drift γ := by
  unfold wedgeDrift S05.drift
  field_simp

/-! ## Product form -/

theorem mp_seed (m : Measure ℝ) [SFinite m] (g : C(ℝ, ℝ)) (ρ : Measure HField) [SFinite ρ] :
    MeasurePreserving (fun w : LiftSeed => (chi g (w.1, gc (w.2.1, w.2.2.1)), w.2.2.2))
      (m.prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod ρ))) (((m.prod muW).map (chi g)).prod ρ) := by
  have h1 : MeasurePreserving (fun q : MoT.HalfPath × MoT.HalfPath × HField => ((q.1, q.2.1), q.2.2))
      (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod ρ)) ((MoT.Lev.wiener.prod MoT.Lev.wiener).prod ρ) :=
    (measurePreserving_prodAssoc MoT.Lev.wiener MoT.Lev.wiener ρ).symm _
  have hgc : MeasurePreserving gc (MoT.Lev.wiener.prod MoT.Lev.wiener) muW := by
    refine ⟨meas_gc, ?_⟩
    unfold muW W2
    rw [S04L1.wiener_eq]
  have h2 := (MeasurePreserving.id m).prod ((hgc.prod (MeasurePreserving.id ρ)).comp h1)
  have h3 : MeasurePreserving (fun q : ℝ × C(ℝ, ℝ) × HField => ((q.1, q.2.1), q.2.2)) (m.prod (muW.prod ρ)) ((m.prod muW).prod ρ) :=
    (measurePreserving_prodAssoc m muW ρ).symm _
  have h4 : MeasurePreserving (chi g) (m.prod muW) ((m.prod muW).map (chi g)) := ⟨meas_chi g, rfl⟩
  exact (h4.prod (MeasurePreserving.id ρ)).comp (h3.comp h2)

theorem ae_seed (m : Measure ℝ) [SFinite m] (ρ : Measure HField) [SFinite ρ] :
    ∀ᵐ w ∂m.prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod ρ)), w.2.1 0 = 0 ∧ w.2.2.1 0 = 0 := by
  have h0 : ∀ᵐ w ∂MoT.Lev.wiener, (w : MoT.HalfPath) 0 = 0 := S04L1.ae_wiener_zero
  have h1 : ∀ᵐ w ∂m.prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod ρ)), w.2.1 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h0)
  have h2 : ∀ᵐ w ∂m.prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod ρ)), w.2.2.1 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h0))
  exact h1.and h2

theorem radialLift_eq (γ : ℝ) (disk : Bool) {w : LiftSeed} (h : w.2.1 0 = 0 ∧ w.2.2.1 0 = 0) :
    radialLift γ disk w = (chi (if disk then tri (S05.drift γ) else lin (S05.drift γ)) (w.1, gc (w.2.1, w.2.2.1)), w.2.2.2) := by
  refine Prod.ext ?_ rfl
  show toR _ = _
  rw [← toR_coe (chi _ _)]
  congr 1
  funext u
  show _ = w.1 + √2 * gc (w.2.1, w.2.2.1) u + (if disk then tri (S05.drift γ) else lin (S05.drift γ)) u
  rw [gc_apply (z := (w.2.1, w.2.2.1)) (h.1.trans h.2.symm)]
  cases disk
  · rfl
  · show _ + -S05.drift γ * |u| = _ + -(S05.drift γ * |u|)
    rw [neg_mul]; rfl

theorem sigmaW_eq (γ : ℝ) : S05.sigmaW γ = (radW (S05.drift γ)).prod latLaw := by
  have e : liftSeedLaw γ false = (volume : Measure ℝ).prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod latLaw)) := by
    unfold liftSeedLaw
    congr 1
    simp
  unfold S05.sigmaW
  rw [e, Measure.map_congr ((ae_seed _ _).mono fun w h => radialLift_eq γ false h)]
  exact (mp_seed volume (lin (S05.drift γ)) latLaw).map_eq

theorem sigmaD_eq (γ : ℝ) : S05.sigmaD γ = (radD (S05.drift γ)).prod latLaw := by
  have e : liftSeedLaw γ true = (expHeight (S05.drift γ)).prod (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod latLaw)) := by
    unfold liftSeedLaw expHeight
    simp
  unfold S05.sigmaD
  rw [e, Measure.map_congr ((ae_seed _ _).mono fun w h => radialLift_eq γ true h)]
  exact (mp_seed (expHeight (S05.drift γ)) (tri (S05.drift γ)) latLaw).map_eq

/-! ## Translations -/

theorem translate_eq (u : ℝ) (l : Lift) : translateLift u l = (shiftC u l.1, S04L4.dil hWin u l.2) := rfl

theorem mp_translate (u : ℝ) {μ : Measure C(ℝ, ℝ)} [SFinite μ] (h : μ.map (shiftC u) = μ) :
    (μ.prod latLaw).map (translateLift u) = μ.prod latLaw :=
  ((⟨meas_shiftC u, h⟩ : MeasurePreserving (shiftC u) μ μ).prod (S04L4.mp_dil Lat.strip u)).map_eq

/-! ## The field -/

theorem cont_re (X : C(ℝ, ℝ)) : Continuous fun z : ℂ => X z.re := X.continuous.comp Complex.continuous_re

theorem liftField_apply (l : Lift) (φ : Test quantumStrip) :
    liftField l φ = S03F1.comp quantumStrip Complex.exp l.2 φ + ∫ z, l.1 z.re * φ z := by
  unfold liftField
  rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont (cont_re l.1).continuousOn)]

theorem meas_comp_exp : Measurable (S03F1.comp quantumStrip Complex.exp : HField → S04.StripField) :=
  S03F1.measurable_comp S06O2.conf_exp

theorem meas_liftField : Measurable liftField := by
  unfold liftField
  refine S03S2.meas_add (meas_comp_exp.comp measurable_snd) ?_
  have h : Measurable fun X : C(ℝ, ℝ) => regular quantumStrip fun z => X z.re := by
    refine S03S2.meas_reg ?_ fun X => S03S2.loc_cont (cont_re X).continuousOn
    have hc : Continuous fun p : C(ℝ, ℝ) × ℂ => p.1 p.2.re :=
      continuous_eval.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))
    exact hc.measurable
  exact h.comp measurable_fst

/-- The field of a radial path and a lateral field is the lift field. -/
theorem chg_rad (γ : ℝ) (X : C(ℝ, ℝ)) (Y : HField) : chg γ quantumStrip Complex.exp (radField γ X Y) = liftField (X, Y) :=
  S06O2.chg_radField X.continuous γ Y

/-! ## The past -/

/-- The part of a lift which is seen before `v`. -/
def cutLift (v : ℝ) (l : Lift) : Lift := (stop v l.1, l.2)

theorem meas_cutLift (v : ℝ) : Measurable (cutLift v) := ((meas_stop v).comp measurable_fst).prodMk measurable_snd

theorem liftField_cut (v : ℝ) (l : Lift) (φ : Test quantumStrip) (h : tsupport φ ⊆ {z : ℂ | z.re < v}) :
    liftField (cutLift v l) φ = liftField l φ := by
  rw [liftField_apply, liftField_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show l.1 (min z.re v) * φ z = l.1 z.re * φ z
  by_cases hz : z ∈ tsupport φ
  · rw [min_eq_left (le_of_lt (h hz))]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

theorem stripPast_le (v : ℝ) : stripPast v ≤ MeasurableSpace.comap (cutLift v) inferInstance := by
  unfold stripPast
  refine sup_le (iSup_le fun s => ?_) (iSup_le fun φ => ?_)
  · have e : (fun l : Lift => l.1 s.val) = (fun l : Lift => l.1 s.val) ∘ cutLift v := by
      funext l
      show l.1 s.val = l.1 (min s.val v)
      rw [min_eq_left s.2]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((meas_ev s.val).comp measurable_fst).comap_le
  · have e : (fun l : Lift => liftField l φ.val) = (fun l : Lift => liftField l φ.val) ∘ cutLift v :=
      funext fun l => (liftField_cut v l φ.val φ.2).symm
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Lib.N2_3R.measurable_fld_iff.1 meas_liftField φ.val).comap_le

theorem past_likelihood {γ : ℝ} (hγ : Subcritical γ) (v : ℝ) (A : Set Lift) (hA : MeasurableSet[stripPast v] A) :
    S05.sigmaD γ A = ∫⁻ l in A, ENNReal.ofReal (Real.exp (-S05.drift γ * l.1 v)) ∂S05.sigmaW γ := by
  obtain ⟨B, hB, rfl⟩ := stripPast_le v A hA
  have hm : MeasurableSet (cutLift v ⁻¹' B) := meas_cutLift v hB
  rw [sigmaD_eq, sigmaW_eq, ← lintegral_indicator_one hm, ← lintegral_indicator hm]
  have m1 : Measurable ((cutLift v ⁻¹' B).indicator (1 : Lift → ℝ≥0∞)) := measurable_one.indicator hm
  have m2 : Measurable ((cutLift v ⁻¹' B).indicator fun l : Lift => ENNReal.ofReal (Real.exp (-S05.drift γ * l.1 v))) :=
    ((meas_wt (S05.drift γ) v).comp measurable_fst).indicator hm
  rw [lintegral_prod_symm _ m1.aemeasurable, lintegral_prod_symm _ m2.aemeasurable]
  refine lintegral_congr fun Y => ?_
  have h := lintegral_past (drift_pos hγ) v (G := fun X => (cutLift v ⁻¹' B).indicator (1 : Lift → ℝ≥0∞) (X, Y))
    (m1.comp measurable_prodMk_right) fun X => by
      have : ((stop v X, Y) : Lift) ∈ cutLift v ⁻¹' B ↔ ((X, Y) : Lift) ∈ cutLift v ⁻¹' B := by
        show ((stop v (stop v X), Y) : Lift) ∈ B ↔ ((stop v X, Y) : Lift) ∈ B
        rw [stop_stop le_rfl]
      by_cases hX : ((X, Y) : Lift) ∈ cutLift v ⁻¹' B
      · rw [indicator_of_mem hX, indicator_of_mem (this.2 hX)]; rfl
      · rw [indicator_of_notMem hX, indicator_of_notMem fun h => hX (this.1 h)]
  refine h.trans (lintegral_congr fun X => ?_)
  by_cases hX : ((X, Y) : Lift) ∈ cutLift v ⁻¹' B
  · rw [indicator_of_mem hX, indicator_of_mem hX, Pi.one_apply, mul_one]; rfl
  · rw [indicator_of_notMem hX, indicator_of_notMem hX, mul_zero]

end CriticalFK.P105
