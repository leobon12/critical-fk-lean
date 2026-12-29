import CriticalFK.P110Ph
import CriticalFK.P110Cen
import CriticalFK.P104Test

/-! P110: the bad auxiliary marks of a disk: the hyperbolic disk around the centre has not half of the area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

/-- Two different points of the circle. -/
def Two (x b : ℂ) : Prop := ‖x‖ = 1 ∧ ‖b‖ = 1 ∧ x ≠ b

/-- The chart of the strip with the ends at `x` and `b`. -/
def ch (x b z : ℂ) : ℂ := Mo x (mid x b) (Complex.exp z)

theorem exp_half {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < (Complex.exp z).im := S03F1.mem_half.1 (S06O2.conf_exp.maps hz)

theorem conf_ch {x b : ℂ} (h : Two x b) : Conf (ch x b) quantumStrip dWin := by
  have him := mid_im h.1 h.2.1 h.2.2
  have hb := mo_bij h.1 (mid_norm x b) him
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · exact ((mo_cont him (exp_half hz).le).comp z Complex.differentiable_exp.differentiableAt).differentiableWithinAt
  · exact S06O2.conf_exp.inj hz hw (hb.injOn (exp_half hz) (exp_half hw) e)
  · exact P88.mem_disk.2 (mo_lt h.1 (mid_norm x b) him (exp_half hz))

/-- The field of the parent in this chart. -/
def praw (γ : ℝ) (u : S04.DiskField) (x b : ℂ) : StripField := chg γ quantumStrip (ch x b) u

/-- The same with the total length normalized to one. -/
def wf (γ : ℝ) (D : DiskState) (x b : ℂ) : StripField :=
  IGBlueprint.shift (praw γ (unitField γ D) x b) (-(2 / γ * Real.log ((D.2.2 : Measure ℂ) univ).toReal))

/-- The centre, read in the disk of the parent. -/
def ctr (γ : ℝ) (V : StripField → ℝ) (D : DiskState) (x b : ℂ) : ℂ :=
  Mo x (mid x b) ((Real.exp (V (wf γ D x b)) : ℝ) * Complex.I)

def areaP (D : DiskState) : Measure ℂ := lengthProbability (D.2.1 : Measure ℂ)

def GoodB (γ : ℝ) (T : Set StripField) (V : StripField → ℝ) (R : ℝ) (D : DiskState) (x b : ℂ) : Prop :=
  wf γ D x b ∈ T ∧ 1 / 2 ≤ areaP D (ph R (ctr γ V D x b))

def badSet (γ : ℝ) (T : Set StripField) (V : StripField → ℝ) (R : ℝ) : Set (RootedState × ℂ) :=
  {q | ¬ (Two q.1.2 q.2 ∧ GoodB γ T V R q.1.1 q.1.2 q.2)}

/-- The proportion of the bad marks. -/
def FB (γ : ℝ) (T : Set StripField) (V : StripField → ℝ) (R : ℝ) (d : MarkedD) : ℝ≥0∞ :=
  lengthProbability (d.1.1.2.2 : Measure ℂ) {b | (d.1, b) ∈ badSet γ T V R}

theorem FB_le (γ : ℝ) (T : Set StripField) (V : StripField → ℝ) (R : ℝ) (d : MarkedD) : FB γ T V R d ≤ 1 :=
  (measure_mono (subset_univ _)).trans (P91.lengthProbability_le _)

/-! ### Measurability -/

open Classical in
def sel (p : ℂ × ℂ) : ℂ × ℂ := if Two p.1 p.2 then p else (-1, 1)

theorem sel_two (p : ℂ × ℂ) : Two (sel p).1 (sel p).2 := by
  unfold sel
  split_ifs with h
  · exact h
  · exact ⟨by simp, by simp, by norm_num⟩

theorem sel_eq {p : ℂ × ℂ} (h : Two p.1 p.2) : sel p = p := ite_eq_left h

theorem measurableSet_two : MeasurableSet {p : ℂ × ℂ | Two p.1 p.2} :=
  (measurableSet_eq_fun measurable_fst.norm measurable_const).inter ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem measurable_sel : Measurable sel := by
  classical
  exact Measurable.ite measurableSet_two measurable_id measurable_const

theorem measurable_mid : Measurable fun p : ℂ × ℂ => mid p.1 p.2 := by
  have e : (fun p : ℂ × ℂ => mid p.1 p.2) = fun p => P101.mid p.1 p.2 := funext fun p => by
    unfold mid P101.mid circleFrom
    rw [one_mul]; congr 2; push_cast; ring
  rw [e]; exact P101.measurable_mid

theorem measurable_mo {X : Type*} [MeasurableSpace X] {x m z : X → ℂ} (hx : Measurable x) (hm : Measurable m) (hz : Measurable z) :
    Measurable fun t => Mo (x t) (m t) (z t) := by
  unfold Mo
  exact ((hx.mul hm).mul ((hm.mul hz).add_const 1)).div (hz.add hm)

/-- The field with fallback marks. -/
def wfs (γ : ℝ) (q : RootedState × ℂ) : StripField := wf γ q.1.1 (sel (q.1.2, q.2)).1 (sel (q.1.2, q.2)).2

theorem measurable_raws (γ : ℝ) : Measurable fun q : S04.DiskField × (ℂ × ℂ) => praw γ q.1 (sel q.2).1 (sel q.2).2 := by
  refine S05M6.measurable_chg_family γ (F := fun p : ℂ × ℂ => ch (sel p).1 (sel p).2) (fun p => conf_ch (sel_two p)) fun z _ => ?_
  exact measurable_mo measurable_sel.fst (measurable_mid.comp measurable_sel) measurable_const

theorem measurable_lens (γ : ℝ) : Measurable fun q : RootedState × ℂ => -(2 / γ * Real.log ((q.1.1.2.2 : Measure ℂ) univ).toReal) := by
  have h4 : Measurable fun q : RootedState × ℂ => ((q.1.1.2.2 : Measure ℂ) univ).toReal :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp (measurable_fst.fst.snd.snd))).ennreal_toReal
  exact ((Real.measurable_log.comp h4).const_mul (2 / γ)).neg

theorem measurable_units (γ : ℝ) : Measurable fun q : RootedState × ℂ => (unitField γ q.1.1, (q.1.2, q.2)) :=
  ((P104.measurable_unitField γ).comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)

theorem measurable_rawq (γ : ℝ) : Measurable fun q : RootedState × ℂ => praw γ (unitField γ q.1.1) (sel (q.1.2, q.2)).1 (sel (q.1.2, q.2)).2 :=
  by
  have h := Measurable.comp (g := fun q : S04.DiskField × (ℂ × ℂ) => praw γ q.1 (sel q.2).1 (sel q.2).2)
    (f := fun q : RootedState × ℂ => (unitField γ q.1.1, (q.1.2, q.2))) (measurable_raws γ) (measurable_units γ)
  simp only [Function.comp_def] at h
  exact h

theorem measurable_wfs (γ : ℝ) : Measurable (wfs γ) := S04C3.meas_shift (measurable_rawq γ) (measurable_lens γ)

def ctrs (γ : ℝ) (V : StripField → ℝ) (q : RootedState × ℂ) : ℂ := ctr γ V q.1.1 (sel (q.1.2, q.2)).1 (sel (q.1.2, q.2)).2

theorem measurable_ctrs (γ : ℝ) {V : StripField → ℝ} (hV : Measurable V) : Measurable (ctrs γ V) := by
  have h1 : Measurable fun q : RootedState × ℂ => sel (q.1.2, q.2) := measurable_sel.comp (measurable_fst.snd.prodMk measurable_snd)
  refine measurable_mo h1.fst (measurable_mid.comp h1) ?_
  exact (Complex.measurable_ofReal.comp ((hV.comp (measurable_wfs γ)).exp)).mul_const _

theorem measurableSet_ph (R : ℝ) : MeasurableSet {p : ℂ × ℂ | p.2 ∈ ph R p.1} := by
  have h1 : Measurable fun p : ℂ × ℂ => ‖p.2 - p.1‖ := (measurable_snd.sub measurable_fst).norm
  have h2 : Measurable fun p : ℂ × ℂ => R * ‖1 - conj p.1 * p.2‖ :=
    ((measurable_const.sub ((Complex.continuous_conj.measurable.comp measurable_fst).mul measurable_snd)).norm).const_mul R
  exact measurableSet_lt h1 h2

/-- The area, as a kernel. -/
def arK {X : Type*} [MeasurableSpace X] (f : X → DiskState) (hf : Measurable f) : Kernel X ℂ :=
  P91.lenOf (fun x => ((f x).1, ((f x).2.1, (f x).2.1))) (hf.fst.prodMk (hf.snd.fst.prodMk hf.snd.fst))

theorem arK_apply {X : Type*} [MeasurableSpace X] (f : X → DiskState) (hf : Measurable f) (x : X) : arK f hf x = areaP (f x) := rfl

theorem measurable_areaP {X : Type*} [MeasurableSpace X] {f : X → DiskState} (hf : Measurable f) {a : X → ℂ} (ha : Measurable a) (R : ℝ) :
    Measurable fun x => areaP (f x) (ph R (a x)) := by
  have : IsFiniteKernel (arK f hf) := by unfold arK; infer_instance
  exact Kernel.measurable_kernel_prodMk_left (κ := arK f hf) (t := {p : X × ℂ | p.2 ∈ ph R (a p.1)})
    ((ha.comp measurable_fst).prodMk measurable_snd (measurableSet_ph R))

theorem measurableSet_bad (γ : ℝ) {T : Set StripField} (hT : MeasurableSet T) {V : StripField → ℝ} (hV : Measurable V) (R : ℝ) :
    MeasurableSet (badSet γ T V R) := by
  have e : badSet γ T V R = ({q | Two q.1.2 q.2} ∩ ((wfs γ) ⁻¹' T ∩ {q | 1 / 2 ≤ areaP q.1.1 (ph R (ctrs γ V q))}))ᶜ := by
    ext q
    refine not_congr (and_congr_right fun h => ?_)
    have h1 := sel_eq (p := (q.1.2, q.2)) h
    unfold GoodB wfs ctrs
    rw [mem_inter_iff, mem_preimage, mem_ofPred_eq, h1]
  rw [e]
  refine ((measurableSet_two.preimage (f := fun q : RootedState × ℂ => (q.1.2, q.2)) (measurable_fst.snd.prodMk measurable_snd)).inter
    (((measurable_wfs γ) hT).inter ?_)).compl
  exact measurableSet_le measurable_const (measurable_areaP measurable_fst.fst (measurable_ctrs γ hV) R)

theorem measurable_FB (γ : ℝ) {T : Set StripField} (hT : MeasurableSet T) {V : StripField → ℝ} (hV : Measurable V) (R : ℝ) :
    Measurable (FB γ T V R) := by
  have h1 : Measurable fun r : RootedState => P91.lenOf (fun r : RootedState => r.1) measurable_fst r (Prod.mk r ⁻¹' badSet γ T V R) :=
    Kernel.measurable_kernel_prodMk_left (measurableSet_bad γ hT hV R)
  exact h1.comp measurable_fst

end CriticalFK.P110
