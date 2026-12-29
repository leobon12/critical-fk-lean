import CriticalFK.P03RegularChart
import CriticalFK.P02Restriction

/-! Equality of the two countable finite-chain definitions on the regular chart. -/
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2

def RegularRulesAgree (D : DGMetric) (H : ST2.HMinusOne) (M : P02.MetricRule) : Prop :=
  ∀ r : ST2.RationalDisk, AdmissibleDisk r →
    dgLocal D (ST2.diskWindow r) (restrictField (ST2.diskWindow r) (localField 2 H)) =
      fun xy => M (P02.diskWindow r)
        (restrictField (P02.diskWindow r) (localField 2 H)) xy

theorem localStep_regular_endpoints {D : DGMetric} {H : ST2.HMinusOne}
    {x y : Sphere} {a : ℝ≥0∞} (h : ST2.LocalStep D H x y a) :
    x ∈ ST2.punctured ∧ y ∈ ST2.punctured := by
  obtain ⟨r, hr, u, v, rfl, rfl, ha⟩ := h
  exact ⟨hr.2 ⟨u, Metric.ball_subset_closedBall u.2, rfl⟩,
    hr.2 ⟨v, Metric.ball_subset_closedBall v.2, rfl⟩⟩

theorem localStep_regular_iff {D : DGMetric} {H : ST2.HMinusOne}
    {M : P02.MetricRule} (hA : RegularRulesAgree D H M)
    (x y : S01.sampledPlaneWindow) (a : ℝ≥0∞) :
    ST2.LocalStep D H (pt x) (pt y) a ↔
      P02.LocalStep M (restrictField S01.sampledPlaneWindow (localField 2 H)) x y a := by
  constructor
  · rintro ⟨r, hr, u, v, hu, hv, ha⟩
    refine ⟨r, ((admissibleDisk_iff r).mp hr).1,
      ((admissibleDisk_iff r).mp hr).2, u, v,
      OnePoint.coe_injective hu, OnePoint.coe_injective hv, ?_⟩
    change a = M (ST2.diskWindow r)
      (restrictField (ST2.diskWindow r)
        (restrictField S01.sampledPlaneWindow (localField 2 H))) (u, v)
    rw [P02.restrictField_restrict (admissibleDisk_le hr) le_top]
    exact ha.trans (congrFun (hA r hr) (u, v))
  · rintro ⟨r, hr, hs, u, v, hu, hv, ha⟩
    have hAd := (admissibleDisk_iff r).mpr ⟨hr, hs⟩
    refine ⟨r, hAd, u, v, congrArg pt hu, congrArg pt hv, ?_⟩
    change a = M (ST2.diskWindow r)
      (restrictField (ST2.diskWindow r)
        (restrictField S01.sampledPlaneWindow (localField 2 H))) (u, v) at ha
    rw [P02.restrictField_restrict (admissibleDisk_le hAd) le_top] at ha
    exact ha.trans (congrFun (hA r hAd) (u, v)).symm

theorem intrinsicDistance_eq_regular_chain {D : DGMetric} {H : ST2.HMinusOne}
    {M : P02.MetricRule} (hA : RegularRulesAgree D H M)
    (x y : S01.sampledPlaneWindow) :
    intrinsicDistance D H (pt x) (pt y) =
      P02.chainDistance M (restrictField S01.sampledPlaneWindow (localField 2 H)) x y := by
  apply le_antisymm
  · unfold P02.chainDistance
    refine le_iInf fun n => le_iInf fun v => le_iInf fun a =>
      le_iInf fun hx => le_iInf fun hy => le_iInf fun hs => ?_
    unfold intrinsicDistance
    refine iInf_le_of_le n (iInf_le_of_le (fun i => pt (v i))
      (iInf_le_of_le a (iInf_le_of_le (congrArg (fun z : S01.sampledPlaneWindow => pt z) hx)
        (iInf_le_of_le (congrArg (fun z : S01.sampledPlaneWindow => pt z) hy)
          (iInf_le_of_le ?_ le_rfl)))))
    intro i hi
    exact (localStep_regular_iff hA (v i) (v (i + 1)) (a i)).mpr (hs i hi)
  · unfold intrinsicDistance
    refine le_iInf fun n => le_iInf fun v => le_iInf fun a =>
      le_iInf fun hx => le_iInf fun hy => le_iInf fun hs => ?_
    have hv (i : ℕ) (hi : i ≤ n) : v i ∈ ST2.punctured := by
      rcases lt_or_eq_of_le hi with hi | rfl
      · exact (localStep_regular_endpoints (hs i hi)).1
      · rw [hy]
        exact (pt_mem_punctured_iff_regular y).mpr y.2
    let w : ℕ → S01.sampledPlaneWindow := fun i =>
      if hi : v i ∈ ST2.punctured then regularChart.symm ⟨v i, hi⟩ else x
    have hw (i : ℕ) (hi : i ≤ n) : pt (w i) = v i := by
      simp only [w, dif_pos (hv i hi)]
      exact regularChart_symm_apply _
    have hwx : w 0 = x :=
      Subtype.ext (OnePoint.coe_injective ((hw 0 (Nat.zero_le n)).trans hx))
    have hwy : w n = y :=
      Subtype.ext (OnePoint.coe_injective ((hw n le_rfl).trans hy))
    have hws : ∀ i < n, P02.LocalStep M
        (restrictField S01.sampledPlaneWindow (localField 2 H)) (w i) (w (i + 1)) (a i) := by
      intro i hi
      apply (localStep_regular_iff hA _ _ _).mp
      rw [hw i (Nat.le_of_lt hi), hw (i + 1) hi]
      exact hs i hi
    unfold P02.chainDistance
    exact iInf_le_of_le n (iInf_le_of_le w (iInf_le_of_le a
      (iInf_le_of_le hwx (iInf_le_of_le hwy (iInf_le_of_le hws le_rfl)))))

end CriticalFK.P03
