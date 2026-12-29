import CriticalFK.P615PlanDefs
import CriticalFK.P615Len
import CriticalFK.P626Charts
import CriticalFK.P626Hole
import CriticalFK.P470Fine
import CriticalFK.P53Shift
import CriticalFK.P65Observables
import CriticalFK.P104Law
import CriticalFK.P99Limit

/-! P615: cuts and constants added to the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

theorem perim_shift {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)} (c : ℝ) :
    perim 2 (shift h c) = ENNReal.ofReal (Real.exp c) * perim 2 h := by
  rw [perim, circleLen_shift hr]; rfl

theorem label_shift {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)} (c t : ℝ) :
    label 2 (shift h c) t = label 2 h t := by
  rw [label, circleLen_shift hr]
  exact P104.label_smul (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' ENNReal.ofReal_ne_top _ _ _

theorem area_shift {U : Window} (h : Fld U) (c : ℝ) : S41.area 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) • S41.area 2 h := by
  simp only [S41.area, ite_true]; exact P53.criticalChaos_shift h c

theorem mass_shift {U : Window} (h : Fld U) (c : ℝ) : S49.mass 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) * S49.mass 2 h := by
  rw [S49.mass, area_shift]; rfl

theorem area_aemeas {r : ℝ} (hr : r < 1) (h : Fld (ringWin r)) {a : ℂ → ℂ} (ha : ContinuousOn a (ring r ∪ S04.boundaryCircle)) :
    AEMeasurable a (S41.area 2 h) := by
  have h0 : S41.area 2 h (ring r)ᶜ = 0 := by
    simp only [S41.area, ite_true]
    rw [← points_ringWin r]; exact P99.chaos_off h
  have e : (S41.area 2 h).restrict (ring r) = S41.area 2 h := Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.1 (by rwa [compl_compl]))
  rw [← e]
  exact (ha.mono subset_union_left).aemeasurable (isOpen_ring r).measurableSet

def shiftCore (c : ℝ) (y : Core) : Core := (shift y.1 c, y.2)
def shiftRim (c : ℝ) (O : Rim) : Rim := (O.1, fun n => if ‖O.1‖ ≤ radius n then shift (O.2.1 n) c else 0, O.2.2)

theorem shiftRim_at (c : ℝ) {O : Rim} {n : ℕ} (h : ‖O.1‖ ≤ radius n) : (shiftRim c O).2.1 n = shift (O.2.1 n) c := ite_eq_left h
theorem shiftRim_off (c : ℝ) {O : Rim} {n : ℕ} (h : ¬ ‖O.1‖ ≤ radius n) : (shiftRim c O).2.1 n = 0 := ite_eq_right h

theorem hole_shift {n : ℕ} {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) (c : ℝ) :
    Hole n (shiftCore c y) L z (shiftRim c O) (shiftCore c I) := by
  obtain ⟨hi, hn, H⟩ := H
  refine ⟨hi, hn, H.simple, H.around, H.sub, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, he, hl, ha⟩ := H.inner
    have hc : Conf b pWin pWin := P626.ringChart_conf hb (P626.disk_inside_subset H.simple H.sub)
    refine ⟨b, hb, ?_, hl, ?_⟩
    · show shift I.1 c = _; rw [he]; exact (P65.chg_shift 2 hc _ _).symm
    · show (S41.area 2 (shift I.1 c)).map b = _
      rw [area_shift, Measure.map_smul _ (area_aemeas one_pos_r _ hb.cont), ha]
      show _ = (S41.area 2 (shift y.1 c)).restrict _
      rw [area_shift, Measure.restrict_smul]
  · obtain ⟨a, ha, hlim, he, hl, hA⟩ := H.outer
    refine ⟨a, ha, hlim, ?_, hl, fun n hn => ?_⟩
    · funext n
      have he' : O.2.1 n = rimFields a O.1 y.1 n := congrFun he n
      show (shiftRim c O).2.1 n = (if ‖O.1‖ ≤ radius n then chg 2 (ringWin (radius n)) a (shift y.1 c) else 0)
      by_cases hn : ‖O.1‖ ≤ radius n
      · rw [shiftRim_at c hn, ite_eq_left hn, he', rimFields, ite_eq_left hn]
        exact (P65.chg_shift 2 (P626.ringChart_conf_collar ha inter_subset_left hn) _ _).symm
      · rw [shiftRim_off c hn, ite_eq_right hn]
    · have hn' : ‖O.1‖ ≤ radius n := hn
      show (S41.area 2 ((shiftRim c O).2.1 n)).map a = (S41.area 2 (shift y.1 c)).restrict (a '' ring (radius n))
      rw [shiftRim_at c hn', area_shift, Measure.map_smul _ (area_aemeas (radius_mem n).2 _
        (ha.cont.mono (union_subset_union_left _ fun z hz => ⟨hn'.trans_lt hz.1, hz.2⟩))), hA n hn', area_shift, Measure.restrict_smul]
  · intro n hn
    have hn' : ‖O.1‖ ≤ radius n := hn
    obtain ⟨h1, h2⟩ := H.match_len n hn'
    rw [shiftRim_at c hn']
    refine ⟨?_, fun a b ha hb t => ?_⟩
    · show perim 2 (shift (O.2.1 n) c) = perim 2 (shift I.1 c)
      rw [perim_shift (radius_mem n).2, perim_shift one_pos_r, h1]
    · show b (label 2 (shift I.1 c) t) = a (label 2 (shift (O.2.1 n) c) (-t))
      rw [label_shift one_pos_r, label_shift (radius_mem n).2]
      exact h2 a b ha hb t
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H.finite
    have hs := perim_shift one_pos_r (h := I.1) c
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show 0 < perim 2 (shift I.1 c); rw [hs]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' h1.ne'
    · show perim 2 (shift I.1 c) < ⊤; rw [hs]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2
    · show S49.mass 2 (shift I.1 c) < ⊤; rw [mass_shift]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3
    · show S04.CircleLength (circleLen 2 (shift I.1 c)) (perim 2 (shift I.1 c)).toReal
      rw [hs, circleLen_shift one_pos_r, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
      exact P470.circle_smul h4 c

theorem shiftCore_back (c : ℝ) (y : Core) : shiftCore (-c) (shiftCore c y) = y := by
  exact Prod.ext (shift_back _ _) rfl

end CriticalFK.P615
