import CriticalFK.P469NestCov
import CriticalFK.P469LineDil

/-! The canonical gauge preserves the actual nested length trees almost surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

theorem ae_gauge_nests (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair)
    {G : Set HField} (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G) :
    ∀ᵐ x ∂duoLaw,
      (∀ s, nestLens s (gaugeDuo G x) = nestLens s x) ∧
      (∀ s, len 2 s (gaugeDuo G x).1 = len 2 s x.1) ∧
      ∀ s, trunkLen s (gaugeDuo G x) = trunkLen s x := by
  let : SFinite D2 := by unfold D2; infer_instance
  let : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) := zeroLaw_probability
  have hfirst : ∀ᵐ x ∂duoLaw, x.1 ∈ G := Measure.quasiMeasurePreserving_fst.ae hGa
  have hline : ∀ᵐ x ∂duoLaw,
      line (dilDuo (gaugeRadius x.1) x).2 =
        (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹)) :=
    ae_line_random_dil measurable_gaugeRadius gaugeRadius_pos
  obtain ⟨V, _, hV⟩ := nest_pair_clock hF h12
  filter_upwards [hB.1, hV, hfirst, hline] with x hb hv hx hl
  have hf : trunkLen .left x < ⊤ := (ENNReal.toReal_pos_iff.1 hv.1).2
  have hroot := (hg x.1 hx).1
  have hd := initial_fields_dil hb hf
  have h0 := fun s => hb s [] ⟨0, x, id⟩ rfl
  have hp := gaugeRadius_pos x.1
  rw [gaugeDuo, ite_eq_left hx]
  exact ⟨nestLens_dil_of_good hp hb hf hroot hl,
    len_dil_of_cov hroot hp,
    fun s => trunkLen_of_bead_data (first_bead_data_dil hp h0 hd hl s)⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.ae_gauge_nests
