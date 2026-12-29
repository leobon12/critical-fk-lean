import CriticalFK.P285Bead
import CriticalFK.P285Det
import CriticalFK.P101DiskLaw
import CriticalFK.P99Raw
import CriticalFK.P98WeakBorel
import CriticalFK.P02Normalization
import LQGMetric.Prob.PolishContinuousMap

/-! P285, 2: an everywhere measurable version `st` of `state` and its rule for constants; the test of a bead as a
continuous function of (position, shift, factor). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

/-! ## The measurable state -/

/-- A radius which is always positive. -/
def rad (x : ℝ) : ℝ := if 0 < x then x else 1

theorem rad_pos (x : ℝ) : 0 < rad x := by unfold rad; split_ifs with h; exacts [h, one_pos]
theorem rad_ne (x : ℝ) : ((rad x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rad_pos x).ne'
theorem measurable_rad : Measurable rad := Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- `state` in the chart with the radius `rad`. -/
def st (γ : ℝ) (h : HField) : S04.DiskState :=
  S04.diskState γ (chg γ quantumStrip Complex.exp (chg γ hWin (mulChart (rad (medianRadius γ h) : ℝ)) h))

theorem state_eq_st {γ : ℝ} {h : HField} (H : Good γ h) : state γ h = st γ h := by
  unfold state st canon rad
  rw [ite_eq_left (med_pos H)]

theorem measurable_dil (γ : ℝ) : Measurable fun p : HField × ℝ => (chg γ hWin (mulChart (rad p.2 : ℝ)) p.1 : HField) :=
  S05M6.measurable_chg_family (Ω := ℝ) γ (U := hWin) (V := hWin) (F := fun a => mulChart (rad a : ℝ))
    (fun a => conf_mul_half (rad_pos a))
    fun z _ => (Complex.measurable_ofReal.comp measurable_rad).mul_const z

theorem measurable_unit (γ : ℝ) :
    Measurable fun h : HField => (chg γ hWin (mulChart (rad (medianRadius γ h) : ℝ)) h : HField) :=
  Measurable.comp (g := fun p : HField × ℝ => (chg γ hWin (mulChart (rad p.2 : ℝ)) p.1 : HField))
    (f := fun h : HField => (h, medianRadius γ h)) (measurable_dil γ) (measurable_id.prodMk (measurable_med γ))

theorem measurable_st (γ : ℝ) : Measurable (st γ) := by
  have h2 : Measurable (chg γ quantumStrip Complex.exp : HField → S04.StripField) := measurable_chg γ S06O2.conf_exp
  exact (P101.measurable_diskState γ).comp (h2.comp (measurable_unit γ))

/-- Field plus `s`, length times `l`, area times `l²`. -/
def scl (s l : ℝ) (d : S04.DiskState) : S04.DiskState :=
  (shift d.1 s, (l ^ 2).toNNReal • d.2.1, l.toNNReal • d.2.2)

theorem diskState_shift (γ : ℝ) (h : S04.StripField) (c : ℝ) :
    S04.diskState γ (shift h c) = scl c (Real.exp (γ / 2 * c)) (S04.diskState γ h) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have e : Real.exp (γ / 2 * c) ^ 2 = Real.exp (γ * c) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    show _ = (Real.exp (γ / 2 * c) ^ 2).toNNReal • _
    rw [e]; exact P99.areaOf_shift γ h c
  · show S04.finiteVersion ((S04.stripLength γ (shift h c)).map S04.compactify) =
      (Real.exp (γ / 2 * c)).toNNReal • S04.finiteVersion ((S04.stripLength γ h).map S04.compactify)
    unfold S04.stripLength
    rw [P130.initial_shift, smul_comm, Measure.map_smul _ P99.measurable_compactify.aemeasurable,
      P99.finiteVersion_smul (Real.exp_pos _)]

theorem st_shift (γ : ℝ) (h : HField) (c : ℝ) : st γ (shift h c) = scl c (Real.exp (γ / 2 * c)) (st γ h) := by
  unfold st
  rw [med_shift, S08J.chg_shift (conf_mul_half (rad_pos _)), S08J.chg_shift S06O2.conf_exp, diskState_shift]

/-! ## The test of a bead -/

theorem continuous_shift : Continuous fun p : S04.StripField × ℝ => shift p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun φ => ?_)
  have e : (fun p : S04.StripField × ℝ => shift p.1 p.2 φ) = fun p => p.1 φ + p.2 * ∫ z, φ z := by
    funext p; exact P02.shift_apply _ _ _
  show Continuous fun p : S04.StripField × ℝ => shift p.1 p.2 φ
  rw [e]
  have h1 : Continuous fun h : S04.StripField => h φ := (continuous_apply φ).comp continuous_induced_dom
  exact (h1.comp continuous_fst).add (continuous_snd.mul continuous_const)

theorem continuous_scl : Continuous fun p : S04.DiskState × (ℝ × ℝ) => scl p.2.1 p.2.2 p.1 := by
  unfold scl
  refine (continuous_shift.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk (Continuous.prodMk ?_ ?_)
  · exact (continuous_real_toNNReal.comp (continuous_snd.snd.pow 2)).smul continuous_fst.snd.fst
  · exact (continuous_real_toNNReal.comp continuous_snd.snd).smul continuous_fst.snd.snd

theorem continuous_tst (g : BeadTest) : Continuous fun p : S04.DiskState × Par => g.fn (p.2.1, scl p.2.2.1 p.2.2.2 p.1) :=
  g.cont.comp (continuous_snd.fst.prodMk (continuous_scl.comp (continuous_fst.prodMk continuous_snd.snd)))

/-- The test as a continuous function of the state with values in the continuous functions. -/
def tst (g : BeadTest) : C(S04.DiskState, C(Par, ℝ)) := ContinuousMap.curry ⟨_, continuous_tst g⟩

theorem tst_apply (g : BeadTest) (d : S04.DiskState) (p : Par) : tst g d p = g.fn (p.1, scl p.2.1 p.2.2 d) := rfl

theorem measurable_tst (g : BeadTest) : Measurable (tst g) := by
  rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := C(Par, ℝ)), ContinuousMap.borel_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun p => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have h1 : Continuous fun d : S04.DiskState => tst g d p := (continuous_tst g).comp (continuous_id.prodMk continuous_const)
  exact P98.measurable_weak_state _ h1

end CriticalFK.P285
