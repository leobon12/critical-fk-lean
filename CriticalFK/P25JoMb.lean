import CriticalFK.P25JoTr
import IGBlueprint.Lib.N33_1FinBdField

/-! P25, Jordan cells: Möbius maps of the half-plane as changes of the chart of the domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)
open InteractingSLE (Chart)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.BiLip.PortRev (confPushTest_inverse_eq_confPullFun)
open CriticalFK.P431 (trunk mv)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

theorem mob_mem {m : SphereMap} (hm : Mob m) {z : ℂ} (hz : z ∈ H) :
    m (IGBlueprint.pt z) = IGBlueprint.pt (localCoord m z) ∧ localCoord m z ∈ H := hm.at hz

theorem mob_bij {m : SphereMap} (hm : Mob m) : BijOn (localCoord m) H H := by
  refine ⟨fun z hz => (mob_mem hm hz).2, fun a ha b hb e => ?_, fun w hw => ?_⟩
  · refine OnePoint.coe_injective (hm.bij.injective ?_)
    show m (IGBlueprint.pt a) = m (IGBlueprint.pt b)
    rw [(mob_mem hm ha).1, (mob_mem hm hb).1, e]
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hm.half.surjOn ⟨w, hw, rfl⟩
    exact ⟨z, hz, congrArg value e⟩

theorem mob_diff {m : SphereMap} (hm : Mob m) : DifferentiableOn ℂ (localCoord m) H := fun z hz =>
  (hm.hol z hz).differentiableWithinAt

variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))

include hφ in
/-- The change of the chart. -/
theorem chart_mob {m : SphereMap} (hm : Mob m) :
    IsConformalBijection (φ ∘ localCoord m) (points hWin) (points U) :=
  ⟨hφ.1.comp (mob_diff hm) (mob_bij hm).mapsTo, hφ.2.comp (mob_bij hm)⟩

include hφ in
/-- The event on the layer after a change of the chart. -/
theorem BL_mob {m : SphereMap} (hm : Mob m) (J : Set Sph) (u : ℂ) :
    BL U (φ ∘ localCoord m) J u = BL U φ (m '' J) u := by
  ext A
  refine exists_congr fun i => and_congr_right fun _ => ?_
  set C := points (cell U A i) with hC
  have hsub : C ⊆ points U := by
    by_cases hi : CellIndex U A i
    · rw [hC, P202.points_cell hi]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    · exact fun y hy => absurd (P202.index_of_mem hy) hi
  have hφ' := chart_mob hφ hm
  have e1 : IGBlueprint.pt '' (ig φ '' C) = m '' (IGBlueprint.pt '' (ig (φ ∘ localCoord m) '' C)) := by
    rw [image_image, image_image, image_image]
    refine image_congr fun y hy => ?_
    obtain ⟨h1, h2⟩ := ig_right hφ' (hsub hy)
    rw [(mob_mem hm h1).1]
    congr 1
    have h3 := ig_left hφ (mob_mem hm h1).2
    rw [← h3]
    exact congrArg (ig φ) h2.symm
  rw [e1]
  have e2 : closure (m '' (IGBlueprint.pt '' (ig (φ ∘ localCoord m) '' C))) =
      m '' closure (IGBlueprint.pt '' (ig (φ ∘ localCoord m) '' C)) :=
    (hm.homeo.image_closure _).symm
  rw [e2, ← image_inter hm.bij.injective, image_nonempty]

/-- The probability that the final cell of `w` touches `J`. -/
def uT (p : Pm) (J : Set Sph) (w : ℂ) : ℝ≥0∞ := (T0 p).P ((T0 p).ts (Typed.Nf p (ty0 p)) J w)

section
variable {p : Pm} (h0 : p.ht 0 = 0) (hU : BoundedDisk U)
include h0 hU hφ

/-- **Möbius invariance.** -/
theorem uT_mob {m : SphereMap} (hm : Mob m) {J : Set Sph} (hJ : IsClosed J) {w : ℂ} (hw : w ∈ H) :
    uT p (m '' J) (localCoord m w) = uT p J w := by
  obtain ⟨F, hF⟩ := exists_twoValuedMap U hU 0 p.a p.b p.ha p.hb p.hab
  have h1 := (T0_gt h0).prob_gff hφ hU hF (J := m '' J) (hm.homeo.isClosedMap J hJ) (mob_mem hm hw).2
  have h2 := (T0_gt h0).prob_gff (chart_mob hφ hm) hU hF hJ hw
  unfold uT
  rw [h1, h2, BL_mob hφ hm]; rfl

end

theorem uT_mono (p : Pm) {J J' : Set Sph} (h : J ⊆ J') (w : ℂ) : uT p J w ≤ uT p J' w :=
  measure_mono (Tr.ts_mono h w)

theorem uT_le_one (p : Pm) (J : Set Sph) (w : ℂ) : uT p J w ≤ 1 := by
  have := (T0_ok p).prob
  exact prob_le_one

/-! ## The change of the target -/

theorem mob_mv : Mob mv := N33_1FinBd.mob_target P431.neg_one_ne

theorem chi4 : chi 4 = 0 := by
  show 2 / Real.sqrt 4 - Real.sqrt 4 / 2 = 0
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem tH_apply (θ : Test U) (z : ℂ) (hz : z ∈ H) : tH hφ θ z = ‖deriv φ z‖ ^ 2 * θ (φ z) := by
  have h := congrFun (confPushTest_inverse_eq_confPullFun hφ θ) z
  unfold tH
  refine h.trans ?_
  exact indicator_of_mem (show z ∈ (points hWin) from hz) _

/-- **The field of the domain in both charts.** -/
theorem fU_target (c : ℝ) (u : HField) :
    fU (chart_mob hφ mob_mv) c (targetField 4 (-1) u) = fU hφ c u := by
  obtain ⟨hc, hi⟩ := N33_1FinBd.conf_target P431.neg_one_ne
  have h : targetField 4 (-1) u = Chart.chartTransport hc 1 0 (-chi 4) u :=
    N4_5J.pullAdd_eq_pchart hc hi N33_1FinBd.cont_targetArgument _ u
  ext θ
  rw [fU_apply, fU_apply, h, Chart.chartTransport_apply', chi4]
  have e : Chart.pushTest hc (tH (chart_mob hφ mob_mv) θ) = tH hφ θ := by
    ext y
    by_cases hy : y ∈ H
    · obtain ⟨w, hw, rfl⟩ := (mob_bij mob_mv).surjOn hy
      have h1 := N33_1FinBd.push_inv hc (tH (chart_mob hφ mob_mv) θ) hw
      have hd1 : DifferentiableAt ℂ (localCoord mv) w := mob_mv.hol w hw
      have hd2 : DifferentiableAt ℂ φ (localCoord mv w) :=
        hφ.1.differentiableAt (hWin.isOpen.mem_nhds hy)
      have hne : deriv (localCoord mv) w ≠ 0 :=
        QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H (mob_diff mob_mv) (mob_bij mob_mv).injOn hw
      rw [tH_apply _ _ _ hw, deriv_comp w hd2 hd1, norm_mul] at h1
      rw [tH_apply _ _ _ hy]
      have hn : ‖deriv (localCoord mv) w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
      refine mul_right_cancel₀ hn (h1.trans ?_)
      show (‖deriv φ (localCoord mv w)‖ * ‖deriv (localCoord mv) w‖) ^ 2 * θ (φ (localCoord mv w)) = _
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy ((tH hφ θ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hy ((Chart.pushTest hc _).tsupport_subset h)]
  rw [e]; ring

end CriticalFK.P25
