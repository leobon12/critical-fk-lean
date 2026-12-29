import CriticalFK.P335RingUnique
import IGBlueprint.Lib.N79_1RingCode
import Mathlib.Topology.Order.ProjIcc

/-! Compact cylinder coordinates for a normalized annulus map. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

abbrev Cyl := Time × Circle
abbrev ClosedCode := C(Cyl, ℂ)

instance : MeasurableSpace ClosedCode := borel ClosedCode
instance : BorelSpace ClosedCode := ⟨rfl⟩

abbrev OpenCyl := IGBlueprint.Lib.N79_1RingCode.Dom

def cylIncl : C(OpenCyl, Cyl) :=
  ⟨fun p => (⟨p.1, p.1.2.1.le, p.1.2.2.le⟩, p.2),
    (continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd⟩

def openCode (κ : ClosedCode) : IGBlueprint.Lib.N79_1RingCode.Code := κ.comp cylIncl

theorem continuous_openCode : Continuous openCode :=
  ContinuousMap.continuous_precomp cylIncl

def cplace (L : ℝ) (z : ℂ) : Cyl :=
  (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / L), Circle.exp z.arg)

def cunplace (L : ℝ) (p : Cyl) : ℂ := (Real.exp (-L * p.1) : ℂ) * (p.2 : ℂ)

def cfun (κ : ClosedCode) (L : ℝ) (z : ℂ) : ℂ := κ (cplace L z)

theorem continuous_cunplace (L : ℝ) : Continuous (cunplace L) := by
  unfold cunplace
  fun_prop

theorem norm_cunplace (L : ℝ) (p : Cyl) : ‖cunplace L p‖ = Real.exp (-L * p.1) := by
  rw [cunplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem cunplace_mem {L : ℝ} (hL : 0 < L) (p : Cyl) :
    cunplace L p ∈ cann (Real.exp (-L)) := by
  constructor <;> rw [norm_cunplace]
  · apply Real.exp_le_exp.2
    nlinarith [p.1.2.2]
  · rw [Real.exp_le_one_iff]
    nlinarith [p.1.2.1]

theorem cplace_cunplace {L : ℝ} (hL : 0 < L) (p : Cyl) :
    cplace L (cunplace L p) = p := by
  have hlog : -Real.log ‖cunplace L p‖ / L = p.1 := by
    rw [norm_cunplace, Real.log_exp]
    field_simp
  have hne : cunplace L p ≠ 0 := norm_pos_iff.1 (by rw [norm_cunplace]; positivity)
  apply Prod.ext
  · change projIcc 0 1 zero_le_one (-Real.log ‖cunplace L p‖ / L) = p.1
    rw [hlog, projIcc_val]
  · apply Subtype.ext
    change ((Circle.exp (cunplace L p).arg : Circle) : ℂ) = p.2
    rw [IGBlueprint.Lib.N79_1RingCode.circle_arg hne, norm_cunplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem clog_mem {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hz : z ∈ cann (Real.exp (-L))) : -Real.log ‖z‖ / L ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  constructor
  · apply div_nonneg _ hL.le
    exact neg_nonneg.2 (Real.log_nonpos hn.le hz.2)
  · rw [div_le_one hL]
    have := Real.log_le_log (Real.exp_pos (-L)) hz.1
    rw [Real.log_exp] at this
    linarith

theorem cunplace_cplace {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hz : z ∈ cann (Real.exp (-L))) : cunplace L (cplace L z) = z := by
  have hn : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have h0 : z ≠ 0 := norm_pos_iff.1 hn
  unfold cunplace cplace
  rw [projIcc_of_mem zero_le_one (clog_mem hL hz), IGBlueprint.Lib.N79_1RingCode.circle_arg h0]
  dsimp only
  have he : -L * (-Real.log ‖z‖ / L) = Real.log ‖z‖ := by field_simp
  rw [he, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem continuousOn_cplace {L : ℝ} (hL : 0 < L) :
    ContinuousOn (cplace L) (cann (Real.exp (-L))) := by
  have hn : ∀ z ∈ cann (Real.exp (-L)), ‖z‖ ≠ 0 :=
    fun z hz => ((Real.exp_pos _).trans_le hz.1).ne'
  have hrad : ContinuousOn (fun z : ℂ => projIcc 0 1 zero_le_one (-Real.log ‖z‖ / L))
      (cann (Real.exp (-L))) :=
    continuous_projIcc.comp_continuousOn ((continuous_norm.continuousOn.log hn).neg.div_const L)
  have hangle : ContinuousOn (fun z : ℂ => Circle.exp z.arg) (cann (Real.exp (-L))) := by
    rw [continuousOn_iff_continuous_restrict]
    apply Topology.IsInducing.subtypeVal.continuous_iff.2
    have hc : Continuous fun z : cann (Real.exp (-L)) => (z : ℂ) / (‖(z : ℂ)‖ : ℂ) :=
      continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
        (fun z => Complex.ofReal_ne_zero.2 (hn z z.2))
    exact hc.congr fun z => (IGBlueprint.Lib.N79_1RingCode.circle_arg
      (norm_ne_zero_iff.1 (hn z z.2))).symm
  exact hrad.prodMk hangle

theorem cplace_eq_place {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hz : z ∈ ann (Real.exp (-L))) :
    cplace L z = cylIncl (IGBlueprint.Lib.N79_1RingCode.place L z) := by
  apply Prod.ext
  · apply Subtype.ext
    have hp := (IGBlueprint.Lib.N79_1RingCode.mem_ann_iff hL).1 hz
    change (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / L) : ℝ) =
      IGBlueprint.Lib.N79_1RingCode.proj (-Real.log ‖z‖ / L)
    rw [projIcc_of_mem zero_le_one ⟨hp.2.1.le, hp.2.2.le⟩,
      IGBlueprint.Lib.N79_1RingCode.proj_of_mem hp.2]
  · rfl

theorem cfun_eq_kfun {L : ℝ} (hL : 0 < L) (κ : ClosedCode) :
    EqOn (cfun κ L) (IGBlueprint.Lib.N79_1RingCode.kfun (openCode κ) L)
      (ann (Real.exp (-L))) := by
  intro z hz
  exact congrArg κ (cplace_eq_place hL hz)

theorem measurableSet_cfun_holo :
    MeasurableSet {q : ℝ × ClosedCode | 0 < q.1 ∧
      DifferentiableOn ℂ (cfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  have hm := (measurable_fst.prodMk (continuous_openCode.measurable.comp measurable_snd))
    IGBlueprint.Lib.N79_1RingCode.measurableSet_holo
  convert hm using 1
  ext q
  change (0 < q.1 ∧ _) ↔ (0 < q.1 ∧ _)
  constructor <;> rintro ⟨hL, hh⟩
  · exact ⟨hL, hh.congr (cfun_eq_kfun hL q.2).symm⟩
  · exact ⟨hL, hh.congr (cfun_eq_kfun hL q.2)⟩

end CriticalFK.P335
