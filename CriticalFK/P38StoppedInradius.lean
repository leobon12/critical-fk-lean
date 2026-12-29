import CriticalFK.P38RelativeOvershoot
import CriticalFK.P38FiniteRadius
import CriticalFK.P38StoppedEstimate
import CriticalFK.P1022Plan

/-! The exact P1022 lower-radius target. The first crossing is controlled
by renewal overshoots; the extra child and the fixed further generations
are controlled by a fresh finite-step estimate. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1022

theorem pointRadius_restart (U : Window) (c : ℝ) (k : Fld U) (n j : ℕ) :
    pointRadius (pointState U c k 0 n).1 (pointState U c k 0 n).2 0 j
      (restrictField (pointState U c k 0 n).1 k) = pointRadius U c 0 (n + j) k := by
  simp only [pointRadius, ← pointState_add, Nat.add_comm j n]

theorem Gap3_of : P1022.Gap3 := by
  intro h ε hε m
  have he : 0 < ε / 2 := by positivity
  obtain ⟨b, hb, hcross⟩ := uniform_crossing_radius_lower h (ε / 2) he
  obtain ⟨d, hd, hfresh⟩ := exists_fresh_radius_lower h he (m + 1)
  refine ⟨b * d / 8, by positivity, ?_⟩
  intro a ha R hRa c
  let U := P203.fieldBall R
  let μ := gffLaw U (fun _ => c)
  have hU : S43.BoundedDisk U := P203.fieldBall_boundedDisk R
  have hz : (0 : ℂ) ∈ points U := by
    rw [P203.points_fieldBall]
    exact mem_ball_self (by positivity)
  have hroot : a < conformalRadius U 0 := by
    apply hRa.trans_le
    apply radius_le_conformalRadius (boundedDisk_disky hU hz) (by positivity)
    rw [boundedDisk_component hU hz, P203.points_fieldBall]
  let A : Set (Fld U) := {k | pointRadius U c 0 (radiusStop a U c k) k < a * b}
  let B : Set (Fld U) := {k | ShortRadius (m + 1) d
    (pointState U c k 0 (radiusStop a U c k)).1
    (pointState U c k 0 (radiusStop a U c k)).2
    (restrictField (pointState U c k 0 (radiusStop a U c k)).1 k)}
  have hA : μ A ≤ ENNReal.ofReal (ε / 2) := hcross a ha U hU hz hroot c
  have hB : μ B ≤ ENNReal.ofReal (ε / 2) :=
    crossing_probability_le h ha (measurable_shortRadius h.1 (m + 1) d) _
      (fun V hV hzV e _ => hfresh V hV hzV e) hU c hz
  have hsub : μ {k | ¬ closedBall (0 : ℂ) (a * (b * d / 8)) ⊆
      points (stoppedDomain a U c k m)} ≤ μ (A ∪ B) := by
    apply measure_mono_ae
    filter_upwards [s43_ae_node_boundedDisk h hU c,
      ae_pointAddress_valid h.1 hU c hz] with k hk hv hbad
    by_cases hka : k ∈ A
    · exact Or.inl hka
    by_cases hkb : k ∈ B
    · exact Or.inr hkb
    have hr : a * b ≤ pointRadius U c 0 (radiusStop a U c k) k := le_of_not_gt hka
    have hs : d * pointRadius U c 0 (radiusStop a U c k) k ≤
        pointRadius U c 0 (radiusStop a U c k + (m + 1)) k := by
      change ¬ pointRadius (pointState U c k 0 (radiusStop a U c k)).1
        (pointState U c k 0 (radiusStop a U c k)).2 0 (m + 1)
        (restrictField (pointState U c k 0 (radiusStop a U c k)).1 k) <
        d * conformalRadius (pointState U c k 0 (radiusStop a U c k)).1 0 at hkb
      have hh := le_of_not_gt hkb
      rwa [pointRadius_restart] at hh
    let n := radiusStop a U c k + 1 + m
    have hn : radiusStop a U c k + (m + 1) = n := by dsimp [n]; omega
    rw [hn] at hs
    have hV : S43.BoundedDisk (pointState U c k 0 n).1 := hk _ (hv n).1
    have hball := closedBall_conformalRadius_eighth (boundedDisk_disky hV (hv n).2)
    rw [boundedDisk_component hV (hv n).2] at hball
    apply False.elim
    apply hbad
    apply (closedBall_subset_closedBall (show a * (b * d / 8) ≤
      pointRadius U c 0 n k / 8 from by
        have hh := mul_le_mul_of_nonneg_left hr hd.le
        nlinarith)).trans hball
  apply hsub.trans
  calc
    μ (A ∪ B) ≤ μ A + μ B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA hB
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add he.le he.le]; congr 1; ring

#print axioms Gap3_of
end CriticalFK.P38
