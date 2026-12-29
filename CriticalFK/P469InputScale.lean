import CriticalFK.P469ScaleReady
import CriticalFK.P469GaugeTransfer

/-! Homogeneity of the actual nested trees in marked-disk coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

theorem input_scale_ready (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family)
    (h12 : S42.Q12_pair) (c : ℝ) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c, ScaleReady (duoOf c w) := by
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  let P : Duo → Prop := fun y => ∃ x : Duo,
    gaugeDuo G x = y ∧ x.1 ∈ G ∧
    (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
    (∀ s, S42.Fills (nestLens s x)) ∧ trunkLen .left x < ⊤ ∧
    line (dilDuo (gaugeRadius x.1) x).2 =
      (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹))
  have hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x) := by
    obtain ⟨V, _, hV⟩ := nest_pair_clock hF h12
    filter_upwards [ae_good_representative hB hF h12 hGa, hV] with x hx hv
    refine ⟨x, rfl, hx.1, hx.2.1, ?_, hx.2.2⟩
    intro s
    simpa only [ofSide7_side7] using (hv.2.2.1 (side7 s)).1
  have hT := link_ae_gauge hL c hG hg hi hP
  filter_upwards [hT, link_ae_first_mem hL c hG hGa hi, ae_input_line_gauge c] with z hp hm hl
  filter_upwards [hp, hm, hl] with w hw hwm hwl
  obtain ⟨x, he, hx, hgood, hfill, hf, hxl⟩ := hw
  have heq := gauge_eq_dil hx hwm he
  have hline := gauge_eq_line hx hwm he hxl hwl
  let a := gaugeRadius x.1 * (gaugeRadius (duoOf c w).1)⁻¹
  have ha : 0 < a := mul_pos (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos _))
  have hl' : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹)) :=
    (congrArg (fun q : Duo => line q.2) heq).symm.trans hline
  rw [heq]
  exact ScaleReady.dil_of_good ha hgood hfill hf (hg x.1 hx).1 hl'

theorem input_nests_shift (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family)
    (h12 : S42.Q12_pair) (c : ℝ) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c, ∀ a : ℝ, ∀ s,
        nestLens s (shiftDuo a (duoOf c w)) =
          scaleNest (Real.exp a) (nestLens s (duoOf c w)) :=
  (input_scale_ready hL hB hF h12 c).mono fun _ hz =>
    hz.mono fun _ hw => hw.nests_shift

end CriticalFK.P469

#print axioms CriticalFK.P469.input_scale_ready
#print axioms CriticalFK.P469.input_nests_shift
