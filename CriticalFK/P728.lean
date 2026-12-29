import CriticalFK.P728Dil
import CriticalFK.P728Fields
import CriticalFK.P468Plan
import CriticalFK.P469GaugeTransfer

/-! P728: **`P468.Gap2`**: on the samples of the marked disk with its field every bead is a good node, for every length and
almost every split.

`Q14_link` is applied to a Borel function of the pair in the canonical chart (`P469.link_ae_gauge`): the dilation is taken out on
both sides, so no invariance of the event itself is claimed. Two pairs with the same canonical chart differ by one dilation, for
which the trunk is covariant (`P469.gauge_eq_dil`, `P469.gauge_eq_line`); `nodesGood_dil` carries the good nodes over. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P728
open S41 S44 P468 P469

/-- Almost every split: all nodes are good and the quantum field is regular. -/
theorem input_good (hL : Q14_link) (hB : Q14_beads) (c : ℝ) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant, ∀ᵐ w ∂S07.signedInputLaw z c,
      P47.CriticalGood (duoOf c w).1 ∧ NodesGood (duoOf c w) := by
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_field_set
  have hg' := fun h hh => (hg h hh).1
  let P : Duo → Prop := fun y => ∃ x : Duo, gaugeDuo G x = y ∧ x.1 ∈ G ∧ NodesGood x ∧ RootOK x ∧
    line (dilDuo (gaugeRadius x.1) x).2 = (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹))
  have hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x) := by
    let : SFinite D2 := by unfold D2; infer_instance
    let : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) := zeroLaw_probability
    have h2 : ∀ᵐ x ∂duoLaw, x.1 ∈ G := Measure.quasiMeasurePreserving_fst.ae hGa
    have h4 : ∀ᵐ x ∂duoLaw, line (dilDuo (gaugeRadius x.1) x).2 =
        (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹)) :=
      ae_line_random_dil measurable_gaugeRadius gaugeRadius_pos
    filter_upwards [hB.1, h2, ae_sides, h4] with x k1 k2 k3 k4
    exact ⟨x, rfl, k2, k1, ⟨(hg _ k2).2.1, (hg _ k2).2.2, (hg _ k2).1.1, k3⟩, k4⟩
  filter_upwards [link_ae_gauge hL c hG hg' hi hP, link_ae_first_mem hL c hG hGa hi,
    ae_input_line_gauge c] with z hp hm hl
  filter_upwards [hp, hm, hl] with w hw hwm hwl
  refine ⟨(hg _ hwm).2.2.ag, ?_⟩
  obtain ⟨x, he, hx, hgood, hroot, hxl⟩ := hw
  have heq := gauge_eq_dil hx hwm he
  have hline := gauge_eq_line hx hwm he hxl hwl
  have ha : 0 < gaugeRadius x.1 * (gaugeRadius (duoOf c w).1)⁻¹ :=
    mul_pos (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos _))
  rw [heq]
  exact nodesGood_dil ha hroot hgood ((congrArg (fun q : Duo => line q.2) heq).symm.trans hline)

/-- **Good nodes on the samples**, every length and almost every split. -/
theorem Gap2_of (hL : CriticalFK.S44.Q14_link) (hB : CriticalFK.S44.Q14_beads)
    (hS : CriticalFK.S44.Q14_scale) : CriticalFK.P468.Gap2 := by
  intro c
  let R : ℝ × ℝ → Prop := fun z => ∀ l : ℝ, 0 < l →
    ∀ᵐ w ∂S07.signedInputLaw (l * z.1, l * z.2) c, NodesGood (duoOf c w)
  have hR : ForSplits R := by
    apply forSplits_of_scale
    · intro l hl z _ hr t ht
      show ∀ᵐ w ∂S07.signedInputLaw (t * (l * z.1), t * (l * z.2)) c, NodesGood (duoOf c w)
      rw [← mul_assoc, ← mul_assoc]
      exact hr (t * l) (mul_pos ht hl)
    · filter_upwards [input_good hL hB c,
        ae_restrict_mem ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))] with z hz hpos
      intro l hl
      apply ae_scale hS hl hpos
      filter_upwards [hz, (hS l hl z hpos c).2] with w hw he
      rw [he]
      exact nodesGood_shift hw.1 hw.2 (Real.log l)
  intro s hs
  filter_upwards [hR s hs] with u hu
  simpa only [one_mul] using hu 1 zero_lt_one

end CriticalFK.P728
#print axioms CriticalFK.P728.Gap2_of
