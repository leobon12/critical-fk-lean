import CriticalFK.P613Charts

/-! P613: the countable rim fields determine the field on the open annulus. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49

theorem ring_field_ext {r : ℝ} (hr : 0 ≤ r) {h k : Fld (ringWin r)}
    (he : ∀ n, r ≤ radius n →
      restrictField (ringWin (radius n)) h = restrictField (ringWin (radius n)) k) : h = k := by
  apply DFunLike.ext
  intro φ
  by_cases hz : φ = 0
  · simp [hz]
  have hn : (tsupport φ).Nonempty := by
    by_contra hh
    apply hz
    ext z
    exact image_eq_zero_of_notMem_tsupport (fun h => hh ⟨z, h⟩)
  obtain ⟨z, hz, hmin⟩ := φ.hasCompactSupport.exists_isMinOn hn continuous_norm.continuousOn
  have hzring : z ∈ ring r := by
    exact P615.points_ringWin r ▸ φ.tsupport_subset hz
  obtain ⟨q, hrq, hqz⟩ := exists_rat_btwn hzring.1
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hr.trans hrq.le
  have hq1 : q < (1 : ℚ) := by exact_mod_cast hqz.trans hzring.2
  obtain ⟨n, hn⟩ := radius_surj q hq0 hq1
  have hnr : r ≤ radius n := hn.symm ▸ hrq.le
  have hsub : tsupport φ ⊆ points (ringWin (radius n)) := by
    intro w hw
    rw [P615.points_ringWin, hn]
    have hw' : w ∈ ring r := by
      exact P615.points_ringWin r ▸ φ.tsupport_subset hw
    exact ⟨hqz.trans_le (hmin hw), hw'.2⟩
  let ψ : Test (ringWin (radius n)) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub⟩
  have hle : ringWin (radius n) ≤ ringWin r := by
    intro w hw
    change w ∈ points (ringWin (radius n)) at hw
    change w ∈ points (ringWin r)
    rw [P615.points_ringWin] at hw ⊢
    exact ⟨hnr.trans_lt hw.1, hw.2⟩
  have hae : asTest (ringWin r) ψ = φ := by
    ext w
    exact S03F1.asTest_apply hle ψ w
  have e := congrArg (fun f : Fld (ringWin (radius n)) => f ψ) (he n hnr)
  simpa only [S03F1.restrict_eval hle, hae] using e

theorem rimFields_determine {W W' : Window} {q : ℂ} {a b : ℂ → ℂ}
    {h : Fld W} {h' : Fld W'}
    (ha : Conf a (ringWin ‖q‖) W) (hb : Conf b (ringWin ‖q‖) W')
    (he : rimFields a q h = rimFields b q h') :
    chg 2 (ringWin ‖q‖) a h = chg 2 (ringWin ‖q‖) b h' := by
  apply ring_field_ext (norm_nonneg q)
  intro n hn
  have hle : ringWin (radius n) ≤ ringWin ‖q‖ := by
    intro z hz
    change z ∈ points (ringWin (radius n)) at hz
    change z ∈ points (ringWin ‖q‖)
    rw [P615.points_ringWin] at hz ⊢
    exact ⟨hn.trans_lt hz.1, hz.2⟩
  rw [S03S2.rest_chg 2 ha hle, S03S2.rest_chg 2 hb hle]
  have e := congrFun he n
  simpa only [rimFields, if_pos hn] using e

#print axioms ring_field_ext
#print axioms rimFields_determine
end CriticalFK.P613
