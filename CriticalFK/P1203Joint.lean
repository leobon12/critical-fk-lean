import CriticalFK.P1140Plan
import CriticalFK.P1112SideLaw
import CriticalFK.P209Disint

/-! P1203: the character at the counted walls, read in the joint law of wall, lift and carpet. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1203
open S10 P801 P1086 P1140 P202 P209

/-- The pairs for which the test is on the side and off the trace. -/
def Offs (s : Side) (φ : PlaneTest) : Set (S10.Wall × Layer) :=
  {p | tsupport (φ : ℂ → ℝ) ⊆ points (offL (sw s p.1) p.2)}

theorem measurableSet_offs (s : Side) (φ : PlaneTest) : MeasurableSet (Offs s φ) :=
  (measurable_offL.comp (((measurable_sw s).comp measurable_fst).prodMk measurable_snd))
    (MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact)

/-- The two sides of the character identity, subtracted, on the good pairs. -/
def dfct (s : Side) (φ : PlaneTest) (y : CarpetSample) : ℂ :=
  cis (y.2.1 φ) - cap (LP s φ (y.1, y.2.2))

theorem measurable_dfct (s : Side) (φ : PlaneTest) : Measurable (dfct s φ) :=
  (Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply _).comp measurable_snd.fst)).sub
    ((measurable_cap.comp (measurable_LP s φ)).comp (measurable_fst.prodMk measurable_snd.snd))

theorem norm_dfct (s : Side) (φ : PlaneTest) (y : CarpetSample) : ‖dfct s φ y‖ ≤ 2 := by
  have h1 := Lib.N27_1Fin.norm_cis_one (y.2.1 φ)
  have h2 := norm_cap (LP s φ (y.1, y.2.2))
  unfold dfct
  linarith [norm_sub_le (cis (y.2.1 φ)) (cap (LP s φ (y.1, y.2.2)))]

def pr (y : CarpetSample) : S10.Wall × Layer := (y.1, y.2.2)

theorem measurable_pr : Measurable pr := measurable_fst.prodMk measurable_snd.snd

theorem ae_valid_wall {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) :
    ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
  refine (P208.ae_wallCampbell_iff Q fun x => x.2.Valid).2 ?_
  filter_upwards [h.geometry.valid] with x hx W hW using (hx.1 W hW).1

theorem int_field {Q : Measure WallSample} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (φ : PlaneTest) {S : Set PalmSample}
    (hS : wallCampbell Q S < ∞) :
    Integrable (fun x => cis (liftAtWall x.1.1 x.2 φ)) ((wallCampbell Q).restrict S) := by
  have : IsFiniteMeasure ((wallCampbell Q).restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : Measurable fun y : CarpetSample => cis (y.2.1 φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp measurable_snd.fst)
  exact Integrable.of_bound (h1.comp_aemeasurable hm.restrict).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)

theorem int_value {Q : Measure WallSample} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (φ : PlaneTest) {S : Set PalmSample}
    (hS : wallCampbell Q S < ∞) :
    Integrable (fun x => cap (LP s φ (pr (carpetReadout s x)))) ((wallCampbell Q).restrict S) := by
  have : IsFiniteMeasure ((wallCampbell Q).restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : Measurable fun y : CarpetSample => cap (LP s φ (pr y)) :=
    measurable_cap.comp ((measurable_LP s φ).comp measurable_pr)
  exact Integrable.of_bound (h1.comp_aemeasurable hm.restrict).aestronglyMeasurable 1
    (ae_of_all _ fun x => norm_cap _)

theorem value_eq {W : S10.Wall} (hW : W.Valid) {s : Side} {A : Layer} {φ : PlaneTest}
    (h : (W, A) ∈ Offs s φ) : cap (LP s φ (W, A)) =
      charGaussian (∫ z, layerMean (sideWindow W s) A z * φ z)
        (greenCov (points (sideWindow W s) \ A.trace) φ φ) := by
  have h2 : tsupport (φ : ℂ → ℝ) ⊆ points (sw s W) := Subset.trans h (offL_le _ _)
  rw [cap_eq (LP_one hW _ h2), LP_vl hW]
  unfold vl
  rw [points_offL]

def rd (s : Side) (x : PalmSample) : S10.Wall × Layer := (x.2, carpetLayer x s)

/-- The identity at the counted walls. -/
theorem palm_zero {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (hP : PalmOff Q s)
    (φ : PlaneTest) {C : Set (S10.Wall × Layer)} (hC : MeasurableSet C) (hs : C ⊆ Offs s φ)
    (hfin : wallCampbell Q (rd s ⁻¹' C) < ∞) :
    ∫ x in rd s ⁻¹' C, dfct s φ (carpetReadout s x) ∂wallCampbell Q = 0 := by
  have hoff := hP φ C hC hfin fun y hy => by
    have h1 : tsupport (φ : ℂ → ℝ) ⊆ points (offL (sw s y.1) y.2) := hs hy
    rw [points_offL] at h1
    exact h1.trans (sdiff_subset_sdiff_left (sw_le s y.1))
  have hSn : NullMeasurableSet (rd s ⁻¹' C) (wallCampbell Q) :=
    (measurable_pr.comp_aemeasurable hm).nullMeasurableSet_preimage hC
  have hi := integral_sub (int_field hm φ hfin) (int_value hm φ hfin)
  refine hi.trans (sub_eq_zero.2 (Eq.trans hoff ?_))
  refine integral_congr_ae ((ae_restrict_iff'₀ hSn).2 ?_)
  filter_upwards [ae_valid_wall h] with x hx hxS
  exact (value_eq hx (hs hxS)).symm

/-- **The identity in the joint law.** -/
theorem joint_zero {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (hP : PalmOff Q s)
    {E : Set S10.Wall} (hE : MeasurableSet E) (hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    (φ : PlaneTest) {C : Set (S10.Wall × Layer)} (hC : MeasurableSet C) (hs : C ⊆ Offs s φ) :
    ∫ y in pr ⁻¹' C, dfct s φ y ∂carpetJoint Q E s = 0 := by
  have hE' : MeasurableSet (Prod.snd ⁻¹' E : Set PalmSample) := measurable_snd hE
  have e : carpetReadout s ⁻¹' (pr ⁻¹' C) ∩ Prod.snd ⁻¹' E = rd s ⁻¹' (C ∩ Prod.fst ⁻¹' E) := rfl
  unfold carpetJoint
  rw [setIntegral_map (measurable_pr hC) (measurable_dfct s φ).aestronglyMeasurable hm.restrict,
    Measure.restrict_restrict' hE', e]
  refine palm_zero h hm hP φ (hC.inter (measurable_fst hE)) (inter_subset_left.trans hs) ?_
  exact (measure_mono fun x hx => hx.2).trans_lt hf

end CriticalFK.P1203
