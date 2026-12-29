import CriticalFK.P469Plan
import CriticalFK.P463Transport
import CriticalFK.P768Event
import CriticalFK.P768Cells

/-! P768: `P469.Gap5`, the actual offspring and the jumps of the length path match, for almost every split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P768
open S07 P469

/-- **The gap 5 of P469.** The existence of the exploration map is used only for the measurability of the event. -/
theorem Gap5_of (hG : S44.CritMap_exists) : Gap5 := by
  intro hL hB hF hScale h12 hC hLen s hs
  filter_upwards [hC 0 s hs, hLen 0 s hs, cells_present_forSplits hL hB hF h12 hScale 0 s hs,
    decoded_law_forSplits hL hB hF h12 hScale 0 s hs, ae_restrict_mem measurableSet_Ioo] with u hc hl hcell hd hu hm hlaw
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hS, hSl⟩ := P463.Q13_transport_of.2.2 _ hz 0
  have hreg := (P149.L5_1_of.2 _ hz).2.1
  rw [← hlaw] at hreg
  have hreg' := ae_of_ae_map hm hreg
  have hN := nullMeasurable_matched hG hz
  rw [← hSl] at hreg' hN ⊢
  have key : ∀ᵐ w ∂S07.signedInputLaw (s * u, s * (1 - u)) 0,
      MatchedJumps (cutReadout 2 (S44.signedSample 0 w)) := by
    filter_upwards [hc, hl, hcell, hd.2.2, ae_of_ae_map hS hreg'] with w hc hl hcell hf hr
    exact matched_of_cells hc hl.2.1 hcell hl.2.2 (fun s => (trunk_same hf s).symm ▸ hl.1) hr
  rw [ae_iff]
  change (Measure.map _ _) {p | MatchedJumps (cutReadout 2 p)}ᶜ = 0
  rw [Measure.map_apply₀ hS hN.compl]
  exact ae_iff.1 key

end CriticalFK.P768

#print axioms CriticalFK.P768.Gap5_of
