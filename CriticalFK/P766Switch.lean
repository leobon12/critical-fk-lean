import CriticalFK.P766JFinal
import CriticalFK.P766JMarked

/-! So `P469.Gap3`, `S44.Q14_times` and `S44.Q14_pass` follow from the statements for the path of the jumps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766
open S07 S44 P469
open S05 (MarkedD Geometry LengthPath E)

theorem raw_same (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : P475.rawSplit γ d g t = S05.rawSplit γ d g t := rfl

/-- The stored path from the raw splits at almost every time. -/
theorem length_eq {d : MarkedD} {g : Geometry}
    (h : ∀ᵐ t : ℝ, 0 < t → (jumpReadout 2 d g).val t.toNNReal = P475.rawSplit 2 d g t.toNNReal) :
    S05.lengthReadout 2 d g = jumpReadout 2 d g :=
  (S05.lengthReadout_two d g).trans (S05.pathReadout_of h)

theorem cut_same {p : CutSample} (h : S05.lengthReadout 2 p.1 p.2 = jumpReadout 2 p.1 p.2) : J.cutReadout 2 p = S07.cutReadout 2 p := by
  rw [J.cut_eq, ← h]; rfl

theorem length_cut (H : J.Hyp) : ForSplits fun z => ∀ᵐ p ∂cutLaw z, S05.lengthReadout 2 p.1 p.2 = jumpReadout 2 p.1 p.2 := by
  intro s hs
  filter_upwards [J.raw_cut H s hs] with u h
  filter_upwards [h] with p hp using length_eq hp

theorem length_input (H : J.Hyp) (c : ℝ) : ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
    S05.lengthReadout 2 w.1 (S44.signedSample c w).2 = jumpReadout 2 w.1 (S44.signedSample c w).2 := by
  intro s hs
  filter_upwards [length_cut H s hs, ae_restrict_mem measurableSet_Ioo] with u h hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hS, hl⟩ := P767.sample_law hz c
  rw [← hl] at h
  exact ae_of_ae_map hS.aemeasurable h

/-- **`P469.Gap3`** from the facts of `J.Hyp`. -/
theorem Gap3_hyp (H : J.Hyp) (hR : Q15_roots) : CriticalFK.P469.Gap3 := by
  intro hL hB hF hScale h12 hC c s hs
  filter_upwards [length_input H c s hs, P764.Gap1_of H.crit H.loops hL hB hF hScale h12 hC hR c s hs, Gap3R_of hL hB hF hScale h12 hC c s hs]
    with u h1 h2 h3
  filter_upwards [h1, h2, h3] with w h1 h2 h3 v hf hreg hc hd
  exact h1.trans (h3 v hf hreg (h2 v hf hreg) hc hd)

theorem mfo_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → E} (h : ∀ᵐ p ∂μ, X p = Y p) {τ : E → ℝ≥0} {past : MeasurableSpace E}
    (hX : S05.MarkedFactorizationOn 2 μ X τ past) : S05.MarkedFactorizationOn 2 μ Y τ past := by
  intro n pick h1 h2 F h3 h4 h5 G h6 h7 h8 A h9 h10
  have hs : (X ⁻¹' A : Set Ω) =ᵐ[μ] (Y ⁻¹' A : Set Ω) := Filter.eventuallyEqSet_iff.2 (h.mono fun p hp => by simp only [mem_preimage, hp])
  have k := hX n pick h1 h2 F h3 h4 h5 G h6 h7 h8 A h9 (by filter_upwards [h10, h] with p a b; rw [b]; exact a)
  rw [setLIntegral_congr hs, setLIntegral_congr hs] at k
  refine Eq.trans (lintegral_congr_ae (ae_restrict_of_ae ?_)) (k.trans (lintegral_congr_ae (ae_restrict_of_ae ?_)))
  all_goals filter_upwards [h] with p hp; rw [hp]

theorem mpl_congr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → CriticalBranch} (h : ∀ᵐ p ∂μ, X p = Y p) (hX : MarkedPastLaw μ X) :
    MarkedPastLaw μ Y := by
  have h' : ∀ᵐ p ∂μ, (X p).exploration = (Y p).exploration := h.mono fun p hp => by rw [hp]
  refine ⟨fun t => mfo_congr h' (hX.1 t), fun τ h1 h2 => mfo_congr h' (hX.2 τ h1 ?_)⟩
  filter_upwards [h2, h] with p a b
  rw [b]; exact a

/-- **`S44.Q14_times`** from the facts of `J.Hyp`. -/
theorem Q14_times_hyp (H : J.Hyp) : Q14_times := by
  intro s hs
  filter_upwards [J.JTimes_of H s hs, length_cut H s hs] with u h1 h2
  exact mpl_congr (h2.mono fun p hp => cut_same hp) h1

/-- **`S44.Q14_pass`** from the facts of `J.Hyp`. -/
theorem Q14_pass_hyp (H : J.Hyp) : Q14_pass := by
  refine ⟨(J.JPass_of H).1, fun s hs => ?_⟩
  filter_upwards [(J.JPass_of H).2 s hs, length_cut H s hs] with u h1 h2 a
  filter_upwards [h1 a] with v hv
  exact mfo_congr (h2.mono fun p hp => by rw [cut_same hp]) hv

end CriticalFK.P766

#print axioms CriticalFK.P766.Gap3_hyp
#print axioms CriticalFK.P766.Q14_times_hyp
#print axioms CriticalFK.P766.Q14_pass_hyp
