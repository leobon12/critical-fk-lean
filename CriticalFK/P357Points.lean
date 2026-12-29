import CriticalFK.S16StatementsReconstruction
import CriticalFK.P10PointRemoval

/-! U8.6d, first clause: finitely many points carry no difference of two elements of `H^{-1}`. The
logarithmic cutoffs of `P10PointRemoval` remove one point after the other. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P357
open ST2 P10 Lib.N25_1Fin

/-- One point is removed from the exceptional set. -/
theorem agree_remove {E : Set ℂ} {H K : HMinusOne} {p : ℂ} (h : S16.AgreeOff (insert p E) H K) :
    S16.AgreeOff E H K := by
  intro φ hφ
  have ht : Tendsto (fun r => (H - K) (hOneTest (cutTest p r φ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [map_zero, Function.comp_apply] using!
      (H - K).continuous.continuousAt.tendsto.comp (cutTest_tendsto p φ)
  have heq : (fun r => (H - K) (hOneTest (cutTest p r φ))) =ᶠ[𝓝[>] 0]
      fun _ => (H - K) (hOneTest φ) := by
    filter_upwards [small_radii] with r hr
    have hs : tsupport (fun z => (φ - cutTest p r φ : PlaneTest) z) ⊆ tsupport fun z => φ z := by
      refine closure_mono fun z hz => ?_
      have hz' : φ z - cutTest p r φ z ≠ 0 := hz
      intro (h0 : φ z = 0)
      apply hz'
      rw [cutTest_apply p hr, h0, zero_mul, sub_zero]
    have hh := h (φ - cutTest p r φ) (disjoint_left.2 fun z hz hzE => by
      rcases hzE with rfl | hzE
      · exact cutTest_away z hr φ hz
      · exact disjoint_left.1 hφ (hs hz) hzE)
    rw [hOneTest_sub, map_sub, map_sub] at hh
    change H _ - K _ = H _ - K _
    linarith
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (ht.congr' heq))

/-- **U8.6d, first clause.** -/
theorem finite_points (E : Set ℂ) (H K : HMinusOne) (hE : E.Finite) (h : S16.AgreeOff E H K) :
    H = K := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact hOne_eq_off_point H K 0 fun φ _ => h φ (disjoint_empty _)
  | insert _ _ ih => exact ih (agree_remove h)

end CriticalFK.P357
