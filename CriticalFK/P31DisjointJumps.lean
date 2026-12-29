import CriticalFK.P31SimpleTimes
import CriticalFK.P31MatchedJumps

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levyMeasure_double {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) :
    levyMeasure (c + c) r skew = levyMeasure c r skew + levyMeasure c r skew := by
  have hn x : 0 ≤ levyDensity c r skew x := by
    have hw := positiveWeight_pos skew r
    unfold levyDensity
    split_ifs <;> positivity
  have he : (fun x => ENNReal.ofReal (levyDensity (c + c) r skew x)) =
      fun x => ENNReal.ofReal (levyDensity c r skew x) +
        ENNReal.ofReal (levyDensity c r skew x) := by
    funext x
    rw [show levyDensity (c + c) r skew x = levyDensity c r skew x +
      levyDensity c r skew x by unfold levyDensity; ring, ENNReal.ofReal_add (hn x) (hn x)]
  unfold levyMeasure
  rw [he]
  exact withDensity_add_left ((measurable_levyDensity c r skew).ennreal_ofReal) _

lemma intensity_double {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) :
    intensity (c + c) r skew = intensity c r skew + intensity c r skew := by
  rw [intensity, levyMeasure_double hc, Measure.prod_add]
  rfl

lemma no_common_jumps_of_simple {v w : Path}
    (hs : ∀ n : ℕ, ∀ t : ℝ≥0,
      (jumpMeasure v + jumpMeasure w) ({t} ×ˢ {x : ℝ | cutoff n < |x|}) ≤ 1) :
    ∀ t, MoT.Lev.jump (eval v) t = 0 ∨ MoT.Lev.jump (eval w) t = 0 := by
  intro t
  by_contra hn
  push_neg at hn
  have hp := lt_min (abs_pos.mpr hn.1) (abs_pos.mpr hn.2)
  obtain ⟨n, hn'⟩ := (cutoff_tendsto.eventually (gt_mem_nhds hp)).exists
  have h := hs n t
  rw [Measure.add_apply, jumpMeasure, jumpMeasure,
    MoT.POIA.markMeasure_singleton hn.1 (measurableSet_lt measurable_const measurable_abs),
    MoT.POIA.markMeasure_singleton hn.2 (measurableSet_lt measurable_const measurable_abs)] at h
  have h0 := hn'.trans_le (min_le_left _ _)
  have h1 := hn'.trans_le (min_le_right _ _)
  simp [h0, h1] at h
  norm_num at h

theorem independent_no_simultaneous_jumps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N M : Ω → Measure JumpSpace} {Y Z : Ω → Path} {c : ℝ}
    (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hM : MoT.Lev.IsPoisson M (intensity c r skew) P)
    (hmN : Measurable N) (hmM : Measurable M) (hi : IndepFun N M P)
    (haN : ∀ᵐ ω ∂P, N ω = jumpMeasure (Y ω))
    (haM : ∀ᵐ ω ∂P, M ω = jumpMeasure (Z ω)) :
    ∀ᵐ ω ∂P, ∀ t, MoT.Lev.jump (eval (Y ω)) t = 0 ∨
      MoT.Lev.jump (eval (Z ω)) t = 0 := by
  have hsum := MoT.POIA.isPoisson_add hN hM hmN.aemeasurable hmM.aemeasurable hi
  rw [← intensity_double hc.le r skew] at hsum
  filter_upwards [signed_tail_simple (add_pos hc hc) r skew hsum, haN, haM] with ω hs h0 h1
  rw [h0, h1] at hs
  exact no_common_jumps_of_simple hs

end CriticalFK.P31
