import CriticalFK.P767Code
import CriticalFK.P469Plan
import CriticalFK.P474StrictClock

/-! Gap 4 of the plan P469: law and measurability of the actual length path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P767
open S44 P469

/-- The stored path vanishes from its lifetime on. -/
theorem readPath_tail (p : S07.CutSample) (t : ℝ≥0) (ht : (readPath p).1 ≤ (t : ℝ≥0∞)) :
    (readPath p).2.val t = 0 := by
  change S05.duration 2 p.1 p.2 ≤ _ at ht
  change (S05.lengthReadout 2 p.1 p.2).val t = 0
  rw [S05.lengthReadout_two]
  by_cases h : ∃ z : S05.LengthPath, ∀ᵐ r : ℝ, 0 < r → z.val r.toNNReal = S05.rawSplit 2 p.1 p.2 r.toNNReal
  · obtain ⟨z, hz⟩ := h
    rw [S05.pathReadout_of hz]
    refine P474.cadlag_eq_const_on (s := t) (t := t + 1) ?_ ⟨le_rfl, lt_add_one t⟩
    filter_upwards [hz] with r hr h1 _
    rw [hr (Real.toNNReal_pos.1 (zero_le.trans_lt h1))]
    exact ite_eq_right (not_lt.2 (ht.trans (ENNReal.coe_le_coe.2 h1.le)))
  · have he : S05.pathReadout 2 p.1 p.2 = S05.constantLengths 0 := by
      unfold S05.pathReadout
      exact dite_eq_right h
    rw [he]
    rfl

/-- The nested lengths of the sample determine the path which is read. -/
theorem fits_readPath {x : Duo} {v : S07.CornerPath} {p : S07.CutSample}
    (hf : FitsNests (duoNests x) v)
    (hT : (readPath p).1 = ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal))
    (hN : ∀ s, S42.Fills (nestLens s x) ∧ S42.Shrinks (nestLens s x) ∧
      S42.Traces (nestLens s x) (S42.trunkPath (readPath p) (side7 s))) :
    FitsNests (duoNests x) (readPath p) := by
  obtain ⟨a, T, h0, hF, hS, _, _, _⟩ := hf
  have he : (trunkLen .left x).toReal = T := congrArg (fun q : ℝ × (ℝ × ℝ) => q.2.2)
    (Option.some.inj ((show duoNests x S07.Side.right [] =
      some (0, ((S41.len 2 .left x.1).toReal, (trunkLen .left x).toReal)) from rfl).symm.trans
      (h0 S07.Side.right)))
  refine ⟨a, T, h0, hF, hS, fun s => ?_, he ▸ hT, readPath_tail p⟩
  have h := (hN (ofSide7 s)).2.2
  cases s <;> exact h

theorem Gap4_of : CriticalFK.P469.Gap4 := by
  intro hL hB hF hScale h12 hLen s hs
  filter_upwards [decoded_law_forSplits hL hB hF h12 hScale 0 s hs, hLen 0 s hs,
    ae_restrict_mem measurableSet_Ioo] with u hd hlen hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hm, hlaw, hfit⟩ := hd
  have he : (fun w => decodeNests (duoNests (duoOf 0 w))) =ᵐ[S07.signedInputLaw
      (s * u, s * (1 - u)) 0] fun w => readPath (signedSample 0 w) := by
    filter_upwards [hfit, hlen] with w hf hl
    exact hf.unique (fits_readPath hf hl.1 hl.2.1)
  have hr := aemeasurable_cut hz 0 (hm.congr he)
  obtain ⟨hS, hcut⟩ := sample_law hz 0
  refine ⟨hr, ?_⟩
  change (cutLaw _).map readPath = _
  rw [← hcut] at hr ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hr hS.aemeasurable]
  exact (Measure.map_congr he).symm.trans hlaw

end CriticalFK.P767

#print axioms CriticalFK.P767.Gap4_of
