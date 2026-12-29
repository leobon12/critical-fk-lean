import CriticalFK.P732Cells
import CriticalFK.P468Plan
import CriticalFK.P637Inputs
import CriticalFK.P608InputsBase
import CriticalFK.P450
import CriticalFK.P456Main
import CriticalFK.P467Family
import CriticalFK.P467Link
import CriticalFK.P467Scale
import CriticalFK.P467Beads

/-! P732: `P468.Gap6`, regular fields in all cells of the signed samples, for every total length and almost every label.
The event is carried by the canonical representative of a pair modulo dilations (`P469.gaugeDuo`), so that no measurability
of the regularity predicates is used; the passage to every length adds a constant to the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P732
open S41 S44 P468 P469

theorem pair_law : S42.Q12_pair :=
  P608.pair_law (P456.Q11_nest_of P451.Q10_exponent_of P450.Q10_unique_of)

/-- Regularity of all pieces, for almost every pair of lengths. -/
theorem input_pieces (c : ℝ) : ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
    ∀ᵐ w ∂S07.signedInputLaw z c, PiecesRegular (duoOf c w) := by
  have c2 := P637.second_cut
  have hL := P467.Q14_link_of
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  let P : Duo → Prop := fun y => ∃ x : Duo,
    gaugeDuo G x = y ∧ x.1 ∈ G ∧
    (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
    PiecesRegular x ∧ trunkLen .left x < ⊤ ∧
    line (dilDuo (gaugeRadius x.1) x).2 =
      (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹))
  have hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x) := by
    filter_upwards [ae_good_representative (P467.Q14_beads_of c2) (P467.Q14_family_of c2) pair_law hGa,
      cells_regular P467.c1_holds c2] with x hx hr
    exact ⟨x, rfl, hx.1, hx.2.1, pieces_of_cells hx.2.1 hr, hx.2.2⟩
  have hT := link_ae_gauge hL c hG hg hi hP
  filter_upwards [hT, link_ae_first_mem hL c hG hGa hi, ae_input_line_gauge c] with z hp hm hl
  filter_upwards [hp, hm, hl] with w hw hwm hwl
  obtain ⟨x, he, hx, hgood, hr, hf, hxl⟩ := hw
  have heq := gauge_eq_dil hx hwm he
  have hline := gauge_eq_line hx hwm he hxl hwl
  let a := gaugeRadius x.1 * (gaugeRadius (duoOf c w).1)⁻¹
  have ha : 0 < a := mul_pos (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos _))
  have hl' : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹)) :=
    (congrArg (fun q : Duo => line q.2) heq).symm.trans hline
  rw [heq]
  exact hr.dilate ha hgood hf hl'

theorem Gap6_of : CriticalFK.P468.Gap6 := by
  intro c
  have c2 := P637.second_cut
  have hScale := P467.Q14_scale_of
  let R : ℝ × ℝ → Prop := fun z => ∀ l : ℝ, 0 < l →
    ∀ᵐ w ∂S07.signedInputLaw (l * z.1, l * z.2) c, CellRegular (duoOf c w)
  have hR : ForSplits R := by
    apply S44.forSplits_of_scale
    · intro l hl z hz hr t ht
      change ∀ᵐ w ∂S07.signedInputLaw (t * (l * z.1), t * (l * z.2)) c, CellRegular (duoOf c w)
      rw [← mul_assoc, ← mul_assoc]
      exact hr (t * l) (mul_pos ht hl)
    · filter_upwards [input_scale_ready P467.Q14_link_of (P467.Q14_beads_of c2) (P467.Q14_family_of c2) pair_law c,
        input_pieces c, ae_restrict_mem ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))] with z hz hr hpos
      intro l hl
      apply ae_scale hScale hl hpos
      filter_upwards [hz, hr, (hScale l hl z hpos c).2] with w hw hrw he
      rw [he]
      exact (hrw.shifted hw (Real.log l)).cells
  intro s hs
  filter_upwards [hR s hs] with u hu
  simpa only [one_mul] using hu 1 zero_lt_one

end CriticalFK.P732

#print axioms CriticalFK.P732.Gap6_of
