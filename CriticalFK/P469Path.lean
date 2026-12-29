import CriticalFK.S44StatementsNest
import CriticalFK.P457Above
import CriticalFK.P457Same
import CriticalFK.P142Enumeration

/-! Uniqueness of the full killed path from its two nested length trees. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

lemma clockFactor_pos : 0 < (2 / Real.pi : ℝ) := div_pos (by norm_num) Real.pi_pos

lemma trunkPath_right (v : CornerPath) (s : Side) (u : ℝ) :
    ContinuousWithinAt (S42.trunkPath v s) (Ici u) u := by
  exact (P457.onLine_right (P142.cadlag_side v s) (2 / Real.pi * u)).comp
    (continuous_const.mul continuous_id).continuousWithinAt
    (fun z hz => mul_le_mul_of_nonneg_left hz clockFactor_pos.le)

lemma trunkPath_leftLim (v : CornerPath) (s : Side) (u : ℝ) :
    Function.leftLim (S42.trunkPath v s) u =
      sideLeft v s (2 / Real.pi * u).toNNReal := by
  obtain ⟨l, hl⟩ := P457.onLine_left (P142.cadlag_side v s) (2 / Real.pi * u)
  have he : l = sideLeft v s (2 / Real.pi * u).toNNReal := by
    unfold sideLeft
    rw [← P457.onLine_leftLim (P142.cadlag_side v s), leftLim_eq_of_tendsto hl]
  rw [← he]
  apply leftLim_eq_of_tendsto
  refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_const.mul continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_lt_mul_of_pos_left hz clockFactor_pos

lemma trunkPath_jump (v : CornerPath) (s : Side) (u : ℝ) :
    S42.trunkPath v s u - Function.leftLim (S42.trunkPath v s) u =
      sideJump v s (2 / Real.pi * u).toNNReal := by
  rw [trunkPath_leftLim]
  rfl

/-- `Q12_read` identifies the path before its lifetime. The prescribed zero
value afterwards is also needed to identify the entire `CornerPath`. -/
theorem cornerPath_eq_of_traces {N : Side → S42.Nest}
    {a : Side → ℝ} {T : ℝ} {v w : CornerPath}
    (h0 : ∀ s, N s [] = some (0, (a s, T)))
    (hF : ∀ s, S42.Fills (N s)) (hS : ∀ s, S42.Shrinks (N s))
    (hv : ∀ s, S42.Traces (N s) (S42.trunkPath v s))
    (hw : ∀ s, S42.Traces (N s) (S42.trunkPath w s))
    (hvT : v.1 = ENNReal.ofReal (2 / Real.pi * T))
    (hwT : w.1 = ENNReal.ofReal (2 / Real.pi * T))
    (hv0 : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    (hw0 : ∀ t : ℝ≥0, w.1 ≤ (t : ℝ≥0∞) → w.2.val t = 0) : v = w := by
  have htime : v.1 = w.1 := hvT.trans hwT.symm
  apply Prod.ext htime
  apply Subtype.ext
  funext t
  by_cases ht : (t : ℝ≥0∞) < v.1
  · have ht' : (t : ℝ) < 2 / Real.pi * T := by
      simpa only [hvT, ENNReal.coe_lt_ofReal] using ht
    have he : 2 / Real.pi * ((t : ℝ) / (2 / Real.pi)) = t :=
      mul_div_cancel₀ _ clockFactor_pos.ne'
    have hs : ∀ s, sidePath v s t = sidePath w s t := by
      intro s
      have h := P457.Q12_read_of.1 (N s) (a s) T _ _ (h0 s) (hF s) (hS s)
        (trunkPath_right v s) (trunkPath_right w s) (hv s) (hw s)
        (show (t : ℝ) / (2 / Real.pi) ∈ Ico 0 T from
          ⟨div_nonneg t.coe_nonneg clockFactor_pos.le,
            (div_lt_iff₀ clockFactor_pos).2 (by simpa only [mul_comm] using ht')⟩)
      simpa only [S42.trunkPath, he, Real.toNNReal_coe] using h
    exact Prod.ext (hs .left) (hs .right)
  · rw [hv0 t (not_lt.1 ht), hw0 t (htime ▸ not_lt.1 ht)]

end CriticalFK.P469

#print axioms CriticalFK.P469.trunkPath_jump
#print axioms CriticalFK.P469.cornerPath_eq_of_traces
