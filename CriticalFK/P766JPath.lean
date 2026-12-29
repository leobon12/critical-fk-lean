import CriticalFK.P766After
import CriticalFK.P766JBase
import CriticalFK.P767Code
import CriticalFK.P768

/-! P766: the statement `JumpPath` (law, regularity, polarity, matched jumps and clock of the path of the jumps) from `JumpLengths`,
as P469 derives `Q15_path` from `Q15_lengths`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open S07 S44 P469
open S05 (MarkedD Geometry LengthPath E)

theorem jump_tail (d : MarkedD) (g : Geometry) (t : ℝ≥0) (ht : S05.duration 2 d g ≤ (t : ℝ≥0∞)) : (jumpReadout 2 d g).val t = 0 := by
  unfold jumpReadout
  split_ifs
  · exact ite_eq_right (not_lt.2 ht)
  · rfl

theorem path_bR (w : DiskInput) : branchPath (bR w) = jumpPath 0 w := rfl

theorem fits_jump {w : DiskInput} {v : CornerPath} (hf : FitsNests (duoNests (duoOf 0 w)) v)
    (hT : (jumpPath 0 w).1 = ENNReal.ofReal (2 / Real.pi * (trunkLen .left (duoOf 0 w)).toReal))
    (hN : ∀ s, S42.Fills (nestLens s (duoOf 0 w)) ∧ S42.Shrinks (nestLens s (duoOf 0 w)) ∧
      S42.Traces (nestLens s (duoOf 0 w)) (S42.trunkPath (jumpPath 0 w) (side7 s))) :
    FitsNests (duoNests (duoOf 0 w)) (jumpPath 0 w) := by
  obtain ⟨a, T, h0, hF, hS, _, _, _⟩ := hf
  have he : (trunkLen .left (duoOf 0 w)).toReal = T := congrArg (fun q : ℝ × (ℝ × ℝ) => q.2.2)
    (Option.some.inj ((show duoNests (duoOf 0 w) S07.Side.right [] =
      some (0, ((S41.len 2 .left (duoOf 0 w).1).toReal, (trunkLen .left (duoOf 0 w)).toReal)) from rfl).symm.trans
      (h0 S07.Side.right)))
  refine ⟨a, T, h0, hF, hS, fun s => ?_, he ▸ hT, jump_tail _ _⟩
  have h := (hN (ofSide7 s)).2.2
  cases s <;> exact h

/-- Measurability, law and regularity of the path. -/
theorem jump_law (hJ : JumpLengths) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair) :
    ForSplits fun z => AEMeasurable (jumpPath 0) (signedInputLaw z 0) ∧ (signedInputLaw z 0).map (jumpPath 0) = cornerLaw z ∧
      ∀ᵐ w ∂signedInputLaw z 0, FitsNests (duoNests (duoOf 0 w)) (jumpPath 0 w) := by
  intro s hs
  filter_upwards [decoded_law_forSplits hL hB hF h12 hScale 0 s hs, hJ 0 s hs] with u hd hlen
  obtain ⟨hm, hlaw, hfit⟩ := hd
  have hj : ∀ᵐ w ∂signedInputLaw (s * u, s * (1 - u)) 0, FitsNests (duoNests (duoOf 0 w)) (jumpPath 0 w) := by
    filter_upwards [hfit, hlen] with w hf hl
    exact fits_jump hf hl.1 hl.2.1
  have he : (fun w => decodeNests (duoNests (duoOf 0 w))) =ᵐ[signedInputLaw (s * u, s * (1 - u)) 0] jumpPath 0 := by
    filter_upwards [hfit, hj] with w hf hg
    exact hf.unique hg
  exact ⟨hm.congr he, (Measure.map_congr he).symm.trans hlaw, hj⟩

theorem jumpPath_of (hRead : S44.CriticalReadout_measurable) (hJ : JumpLengths) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family)
    (hScale : Q14_scale) (h12 : S42.Q12_pair) (hC : Q15_children) (hPol : S07.L5_5a) : JumpPath := by
  intro s hs
  filter_upwards [jump_law hJ hL hB hF hScale h12 s hs, hJ 0 s hs, hC 0 s hs, cells_present_forSplits hL hB hF h12 hScale 0 s hs,
    ae_restrict_mem measurableSet_Ioo] with u hl hlen hc hcell hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hm, hlaw, hfit⟩ := hl
  have hr := (P149.L5_1_of.2 _ hz).2.1
  have hp := (hPol _ hz).1
  have hk := P151.corner_readouts hz
  rw [← hlaw] at hr hp hk
  obtain ⟨hS, hSl⟩ := P767.sample_law hz 0
  have hold : AEMeasurable (fun w => S07.cutReadout 2 (S44.signedSample 0 w)) (signedInputLaw (s * u, s * (1 - u)) 0) := by
    have h := (hRead _ hz).1
    rw [← hSl] at h
    exact h.comp_measurable hS
  refine ⟨?_, hlaw, ?_⟩
  · exact measurable_setPath.comp_aemeasurable (hold.prodMk hm.snd)
  · filter_upwards [ae_of_ae_map hm hr, ae_of_ae_map hm hp, ae_of_ae_map hm hk, hlen, hc, hcell, hfit] with w hr hp hk hlen hc hcell hf
    refine ⟨hr, hp.1, ?_, hk.1⟩
    exact P768.matched_of_cells (d := w.1) (b := bR w) (x := duoOf 0 w) hc hlen.2.1 hcell hlen.2.2
      (fun s => (P768.trunk_same hf s).symm ▸ hlen.1) hr

end CriticalFK.P766.J

#print axioms CriticalFK.P766.J.jumpPath_of
