import CriticalFK.P1915Marks
import CriticalFK.P1872Law
import CriticalFK.P1627Read
import CriticalFK.P1916

/-! P1915: the real field in the chart of the new marks is the real field moved by the affine map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 ST2 MoT

theorem chg_affine (z : ℂ) {a : ℂ} (ha : a ≠ 0) (k : PlaneField) :
    chg 2 ⊤ (fun w => z + a * w) k = shift (S03F1.comp ⊤ (fun w => z + a * w) k) (2 * Real.log ‖a‖) := by
  rw [S03S2.chg_eq 2 (P1917.conf_affine z ha)]
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have : corr 2 (fun w : ℂ => z + a * w) = fun _ => 2 * Real.log ‖a‖ := by
    funext w
    have hd : deriv (fun w : ℂ => z + a * w) w = a := by simp
    rw [corr, hq, hd]
  rw [this]; rfl

/-- **The real field for the new marks.** -/
theorem real_new {c : ℂ × ℂ} (h : c.1 ≠ c.2) (s : State) (t : ℝ) (J : AuxiliaryField) :
    P1872.realField (resampledState s (nm c)) t = (P1874.redrawn c (P1872.realField s t,J)).1 := by
  have ha : c.2 - c.1 ≠ 0 := sub_ne_zero.2 h.symm
  have hf : normalizingMap (nm c) = P1917.aff c.1 (c.2 - c.1) ha := by
    have := nm_chart h
    unfold S16.prescribedNormalization at this
    exact Homeomorph.symm_bijective.injective this
  have hm : IsMobius (normalizingMap (nm c)) := (normalizingMap_spec (nm_distinct h)).1
  have := P1627.res_read (Ω := ⊤) (V := ⊤) (c := t) (normalizingMap (nm c)) hm (P1917.conf_affine c.1 ha)
    (fun w _ => by rw [hf, P1917.aff_pt]) s.1
  rw [P11.restrict_top, P11.restrict_top, chg_affine c.1 ha] at this
  change shift (localField 2 (recoordinate 2 s.1 (normalizingMap (nm c)))) t = shift _ (2 * Real.log ‖c.2 - c.1‖ + 0)
  rw [add_zero]; exact this

theorem aux_new {c : ℂ × ℂ} (h : c.1 ≠ c.2) (k : PlaneField) (J : AuxiliaryField) : (P1874.redrawn c (k,J)).2 = pullm c J :=
  (pullm_eq h J).symm

end CriticalFK.P1915
#print axioms CriticalFK.P1915.real_new
