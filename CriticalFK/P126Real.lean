import CriticalFK.S06DefsLocal
import CriticalFK.P02Restriction
import MoT.S03A2G
import SmallGammaGeodesics.CC.UniversalLocality
import SmallGammaGeodesics.CC.ConfMetric
import SupercriticalConformalCovariance.GPull.Coupling
import AllChargeCovariance.PlaneFieldMap
import ThickPoints.HaZero

/-! A law which is dominated on a disk by "zero boundary field + continuous function" is, on every
smaller disk, dominated by the restriction of a field "whole-plane field + measurable random
continuous function"; almost sure properties are transferred, measurable or not. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open MoT.Anc MoT.S03S2

/-- A cutoff. -/
def chi (z : ℂ) (r' r : ℝ) (w : ℂ) : ℝ := max 0 (min 1 (((r' + r) / 2 - dist w z) / ((r' + r) / 2 - r')))

theorem continuous_chi (z : ℂ) (r' r : ℝ) : Continuous (chi z r' r) := by unfold chi; fun_prop

theorem chi_one {z : ℂ} {r' r : ℝ} (h : r' < r) {w : ℂ} (hw : dist w z ≤ r') : chi z r' r w = 1 := by
  have h1 : 0 < (r' + r) / 2 - r' := by linarith
  have h2 : 1 ≤ ((r' + r) / 2 - dist w z) / ((r' + r) / 2 - r') := by rw [le_div_iff₀ h1]; linarith
  rw [chi, min_eq_left h2, max_eq_right zero_le_one]

theorem chi_zero {z : ℂ} {r' r : ℝ} (h : r' < r) {w : ℂ} (hw : (r' + r) / 2 ≤ dist w z) : chi z r' r w = 0 := by
  have h1 : 0 < (r' + r) / 2 - r' := by linarith
  have h2 : ((r' + r) / 2 - dist w z) / ((r' + r) / 2 - r') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
  rw [chi, max_eq_left ((min_le_right _ _).trans h2)]

theorem continuous_cut {z : ℂ} {r' r : ℝ} (h : r' < r) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.ball z r)) :
    Continuous fun w => chi z r' r w * v w := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : dist w z < r
  · exact (continuous_chi z r' r).continuousAt.mul (hv.continuousAt (Metric.isOpen_ball.mem_nhds hw))
  · have h0 : ∀ᶠ y in 𝓝 w, chi z r' r y * v y = 0 := by
      have : ∀ᶠ y in 𝓝 w, (r' + r) / 2 < dist y z :=
        (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds (by simp only [id]; linarith))
      filter_upwards [this] with y hy
      rw [chi_zero h hy.le, zero_mul]
    exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => hy.symm)

/-- A continuous function on a disk, cut off outside a smaller disk. -/
def cutF {z : ℂ} {r' r : ℝ} (h : r' < r) (v : ℂ → ℝ) (hv : ContinuousOn v (Metric.ball z r)) : C(ℂ, ℝ) :=
  ⟨_, continuous_cut h hv⟩

theorem cutF_eq {z : ℂ} {r' r : ℝ} (h : r' < r) {v : ℂ → ℝ} (hv : ContinuousOn v (Metric.ball z r)) {w : ℂ}
    (hw : dist w z ≤ r') : cutF h v hv w = v w := by
  show chi z r' r w * v w = v w
  rw [chi_one h hw, one_mul]

theorem restrictTo_add (W : Window) (g : DistC) (f : C(ℂ, ℝ)) :
    restrictTo W (addFun g f) = restrictTo W g + regular W f := by
  refine fext fun φ => ?_
  rw [add_app, reg_apply (loc_cont f.continuous.continuousOn)]
  show g _ + ofCont f _ = g _ + _
  rw [ofCont_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ * _ = _ * _
  rw [mul_comm]
  congr 1
  simp [TestFunction.monoCLM_apply]

theorem rest_restrictTo {W W' : Window} (h : W' ≤ W) (g : DistC) :
    restrictField W' (restrictTo W g) = restrictTo W' g := by
  rw [← P02.restrictField_eq_restrictTo, ← P02.restrictField_eq_restrictTo, P02.restrictField_restrict h le_top]

theorem wpgff_of_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {h : Ω → DistC} {h' : Ω' → DistC} (hh : IsWholePlaneGFF h P) (hm : Measurable h') (e : P'.map h' = P.map h) :
    IsWholePlaneGFF h' P' := by
  refine SmallGammaGeodesics.CC.isWholePlaneGFF_of_map_pairProc_eq hm hh ?_
  have hp : Measurable fun g : DistC => fun φ : TestC0 => g φ.1 := Measurable.of_eval fun φ => measurable_distOn_apply _
  have e1 := congrArg (Measure.map fun g : DistC => fun φ : TestC0 => g φ.1) e
  rw [Measure.map_map hp hm, Measure.map_map hp hh.measurable] at e1
  exact e1

/-- The cutoff on the space of continuous functions. -/
def cutM {z : ℂ} {r' r : ℝ} (h : r' < r) (v : C(points (ballW z r), ℝ)) : C(ℂ, ℝ) := cutF h (fromC v) (fromC_cont v)

theorem measurable_cutM {z : ℂ} {r' r : ℝ} (h : r' < r) : Measurable (cutM (z := z) h) := by
  have : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  refine ContinuousMap.measurable_iff_eval.2 fun w => ?_
  show Measurable fun v : C(points (ballW z r), ℝ) => chi z r' r w * fromC v w
  refine measurable_const.mul ?_
  by_cases hw : w ∈ points (ballW z r)
  · simp only [fromC, hw, dite_true]
    exact ContinuousMap.measurable_eval _
  · simp only [fromC, hw, dite_false]
    exact measurable_const

theorem exists_readout {z : ℂ} {r' r : ℝ} (h : r' < r) :
    ∃ Φ : Fld (ballW z r) → C(ℂ, ℝ), Measurable Φ ∧ ∀ v : ℂ → ℝ, ContinuousOn v (points (ballW z r)) →
      ∀ w, dist w z ≤ r' → Φ (regular (ballW z r) v) w = v w := by
  have : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  have : PolishSpace C(points (ballW z r), ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have := LQGMetric.standardBorelSpace_distOn (ballW z r)
  have hA := (ballW z r).isOpen.measurableSet
  have hi : Function.Injective fun v : C(points (ballW z r), ℝ) => regular (ballW z r) (fromC v) := fun p q hpq => by
    refine ContinuousMap.ext fun a => ?_
    have h5 := MoT.S03A2.reg_inj (fromC_cont p) (fromC_cont q) hpq a.2
    simpa [fromC] using h5
  obtain ⟨Φ, hΦ, he⟩ := ((meas_reg_fromC (A := points (ballW z r)) hA subset_rfl).measurableEmbedding hi).exists_measurable_extend
    (measurable_cutM h) fun _ => ⟨0⟩
  refine ⟨Φ, hΦ, fun v hv w hw => ?_⟩
  have e1 : regular (ballW z r) v = regular (ballW z r) (fromC (toC v hv)) := reg_congr (fromC_toC hv).symm
  have e2 := congrFun he (toC v hv)
  simp only [Function.comp_apply] at e2
  rw [e1, e2]
  exact (cutF_eq h _ hw).trans (fromC_toC hv (show dist w z < r from hw.trans_lt h))

theorem exists_real {z : ℂ} {r' r : ℝ} (h : r' < r) {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ) :
    ∃ Q : Measure (DistC × C(ℂ, ℝ) × Fld (ballW z r)), IsProbabilityMeasure Q ∧ IsWholePlaneGFF (fun q => q.1) Q ∧
      μ ≪ Q.map (fun q => q.2.2) ∧
      ∀ᵐ q ∂Q, restrictField (ballW z r') q.2.2 = restrictTo (ballW z r') (addFun q.1 q.2.1) := by
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hT, hac⟩ := H
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  obtain ⟨P', F, K, hP', hfst, hg, hF, -, hKc, hzeq, hrep⟩ :=
    SupercriticalConformalCovariance.GPull.exists_reference_coupling P hz
      (AllChargeCovariance.Plane.isGreenian_of_isBounded (W := ballW z r) Metric.isBounded_ball)
  have hWW : ballW z r' ≤ (ballW z r) := Metric.ball_subset_ball h.le
  have := LQGMetric.standardBorelSpace_distOn (ballW z r)
  have := LQGMetric.standardBorelSpace_distOn (ballW z r')
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_readout (z := z) h
  set T := hT.mk _ with hTd
  have hTm : Measurable T := hT.measurable_mk
  have hR : Measurable (restrictTo (ballW z r) : DistC → Fld (ballW z r)) := LQGMetric.measurable_restrictTo (ballW z r)
  have hd : Measurable fun p : Ω × DistC => T p.1 - restrictTo (ballW z r) p.2 :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ =>
      (Lib.N2_3R.measurable_fld_iff.1 (hTm.comp measurable_fst) φ).sub
        (Lib.N2_3R.measurable_fld_iff.1 (hR.comp measurable_snd) φ)
  let J : Ω × DistC → DistC × C(ℂ, ℝ) × Fld (ballW z r) := fun p => (p.2, Φ (T p.1 - restrictTo (ballW z r) p.2), T p.1)
  have hJ : Measurable J := measurable_snd.prodMk ((hΦ.comp hd).prodMk (hTm.comp measurable_fst))
  refine ⟨P'.map J, (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 hP', ?_, ?_, ?_⟩
  · refine wpgff_of_map hg measurable_fst ?_
    rw [Measure.map_map measurable_fst hJ]; rfl
  · have e0 := Measure.map_map (μ := P') (g := fun q : DistC × C(ℂ, ℝ) × Fld (ballW z r) => q.2.2) (measurable_snd.comp measurable_snd) hJ
    rw [e0]
    have e : P'.map ((fun q : DistC × C(ℂ, ℝ) × Fld (ballW z r) => q.2.2) ∘ J) = P.map T := by
      rw [← hfst.map_eq, Measure.map_map hTm hfst.measurable]; rfl
    exact hac.trans (Measure.absolutelyContinuous_of_eq (by rw [e, Measure.map_congr hT.ae_eq_mk]))
  · have hm : MeasurableSet {q : DistC × C(ℂ, ℝ) × Fld (ballW z r) |
        restrictField (ballW z r') q.2.2 = restrictTo (ballW z r') (addFun q.1 q.2.1)} := by
      refine measurableSet_eq_fun ((Lib.N2_3R.measurable_restrictField hWW).comp (measurable_snd.comp measurable_snd)) ?_
      exact (LQGMetric.measurable_restrictTo _).comp
        (measurable_addFun.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    refine (ae_map_iff hJ.aemeasurable hm).2 ?_
    filter_upwards [hKc, hzeq, hrep, hfst.quasiMeasurePreserving.ae hT.ae_eq_mk] with p h1 h2 h3 h4
    have c1 : ContinuousOn (K p.2) (points (ballW z r)) := continuousOn_iff_continuous_domRestrict.2 h1
    have e1 : restrictTo (ballW z r) p.2 = Z p.1 + regular (ballW z r) (K p.2) := by
      refine fext fun φ => ?_
      rw [add_app, reg_apply (loc_cont c1), ← h3 φ, ← h2]
      show p.2 _ = F p.2 _ + (p.2 - F p.2) _
      rw [ContinuousLinearMap.sub_apply]; ring
    have e2 : T p.1 = restrictTo (ballW z r) p.2 + regular (ballW z r) fun w => u p.1 w - K p.2 w := by
      have e3 : regular (ballW z r) (u p.1) = regular (ballW z r) (K p.2) + regular (ballW z r) (fun w => u p.1 w - K p.2 w) := by
        rw [← reg_add (g := fun w => u p.1 w - K p.2 w) (loc_cont c1) (loc_cont ((hu _).sub c1))]
        exact reg_congr fun w _ => by ring
      rw [e1, add_assoc, ← e3]; exact h4.symm
    show restrictField (ballW z r') (T p.1) = restrictTo (ballW z r') (addFun p.2 (Φ (T p.1 - restrictTo (ballW z r) p.2)))
    have e4 : T p.1 - restrictTo (ballW z r) p.2 = regular (ballW z r) fun w => u p.1 w - K p.2 w := by rw [e2, add_sub_cancel_left]
    rw [restrictTo_add, e4]
    conv_lhs => rw [e2]
    rw [rest_add hWW, rest_restrictTo hWW, rest_reg hWW (loc_cont (g := fun w => u p.1 w - K p.2 w) ((hu _).sub c1))]
    congr 1
    exact reg_congr fun w hw => (hΦe _ ((hu _).sub c1) w (le_of_lt hw)).symm

/-- **Transfer.** An almost sure property of the restrictions of all fields "whole-plane field +
continuous function" holds almost surely under a dominated law. -/
theorem ae_of_real {z : ℂ} {r' r : ℝ} (h : r' < r) {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ)
    {A : Fld (ballW z r') → Prop}
    (HA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → DistC),
      IsGFFPlusCont X P → ∀ᵐ ω ∂P, A (restrictTo (ballW z r') (X ω))) :
    ∀ᵐ y ∂μ, A (restrictField (ballW z r') y) := by
  obtain ⟨Q, hQ, hg, hac, he⟩ := exists_real h H
  have := LQGMetric.standardBorelSpace_distOn (ballW z r)
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : PolishSpace C(ℂ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h1 := HA _ Q _ (SmallGammaGeodesics.CC.isGFFPlusCont_addFun_of_wp hg (measurable_fst.comp measurable_snd))
  refine hac.ae_le (ThickPoints.Ha.ae_map_of_ae (measurable_snd.comp measurable_snd) ?_)
  filter_upwards [h1, he] with q h2 h3
  show A (restrictField (ballW z r') q.2.2)
  rw [h3]; exact h2

end CriticalFK.P126
