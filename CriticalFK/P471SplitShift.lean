import CriticalFK.P471ArcTransport
import CriticalFK.P471CollarPrefix
import CriticalFK.P471PrefixInverse

/-! The two side lengths on a common prefix differ by the original target arc mass. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 P114

theorem collar_arc_add {φ : ℂ → ℂ} {O : Set ℂ} {a b c x : ℂ}
    {νA νB : Measure ℂ} [IsFiniteMeasure νB] {L q : ℝ}
    (h : Rel φ O a b) (hL : 0 < L) (HA : CircleLength νA L)
    (htr : Transports φ O νA νB) (hq : 0 < q) (hqL : q < L)
    (hO : ∀ r ∈ Icc 0 q, lab νA a L true r ∈ O)
    (hc : ‖c‖ = 1) (hfc : φ c = boundaryLabel νA a (q / L))
    (hx : ‖x‖ = 1) (hfx : φ x ∉ O) :
    (arcMeasure νB x c univ).toReal = (arcMeasure νB x b univ).toReal + q := by
  obtain ⟨hm, hsub⟩ := collar_label_arc h hL HA htr hq hqL hO hc hfc
  have hbc : b ≠ c := by
    intro he
    rw [← he, P114.turn_self h.nb] at hm
    rw [P91.arc_zero, measure_empty] at hm
    exact (ENNReal.ofReal_pos.2 hq).ne' hm.symm
  have hcO : φ c ∈ O := by
    rw [hfc]
    simpa only [lab, ite_true] using hO q ⟨hq.le, le_rfl⟩
  have he := arcMeasure_add (ν := νB) hx h.nb hc
    (fun he => hfx (he ▸ h.tgt ▸ h.mem))
    (fun he => hfx (he ▸ hcO)) hbc
    (fun hx' => hfx (hsub x hx'))
  have hm' : (arcMeasure νB b c univ).toReal = q := by
    rw [arcMeasure, Measure.restrict_apply_univ, hm, ENNReal.toReal_ofReal hq.le]
  rwa [hm'] at he

variable {d d' : MarkedD} {g g' : Geometry} {S r : ℝ≥0}

theorem CommonPrefix.split_shift (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : P106.Gen g) (hg' : P106.Gen g') (hf : d'.1.1 = d.1.1)
    {O : Set ℂ} (hrel : Rel (tch d g S) O d.2 (tgt d g S))
    (hO1 : ∀ z ∈ O, z ≠ 1 ∧ z ≠ -1)
    (hCG : P291.CG {0}ᶜ (parentHalf d))
    {L q : ℝ} (hL : 0 < L) (HA : CircleLength (P104.LM 2 (parentHalf d)) L)
    (hq : 0 < q) (hqL : q < L)
    (hO : ∀ v ∈ Icc 0 q, lab (P104.LM 2 (parentHalf d)) d.2 L true v ∈ O)
    (hlabel : d'.2 = boundaryLabel (P104.LM 2 (parentHalf d)) d.2 (q / L))
    (hr : r < S) (hm : 0 < mass (stateAt 2 d g r)) :
    splitAt 2 d' g' (H.time r) =
      ((splitAt 2 d g r).1 + q, (splitAt 2 d g r).2 - q) := by
  have hrelr := collar_before hd hg hrel hr.le
  have ht := (P229.state_marks hd' hg' (H.time r))
  have hsrc := H.sources hd hd' hg hg' hr
  have hboundary : (stateAt 2 d' g' (H.time r)).boundary = (stateAt 2 d g r).boundary := by
    simp only [stateAt, H.domains r hr.le, hf]
  have htarg : tch d g r (stateAt 2 d' g' (H.time r)).target = d'.2 := by
    change componentChart (targetComponent d g r) _ = _
    rw [H.domains r hr.le]
    exact ht.2.1
  have he := collar_arc_add hrelr hL HA
    (state_transports hd hg.tame hg.full0 hCG HA.2.2.1 hm hrelr hO1)
    hq hqL hO ht.1 (htarg.trans hlabel)
    (P229.state_marks hd hg r).2.2.2.1 (source_outside_collar hd hg hrel hr)
  change (arcMeasure (stateAt 2 d g r).boundary (stateAt 2 d g r).source
    (stateAt 2 d' g' (H.time r)).target univ).toReal =
      (arcMeasure (stateAt 2 d g r).boundary (stateAt 2 d g r).source
        (stateAt 2 d g r).target univ).toReal + q at he
  apply Prod.ext
  · simpa only [splitAt, hboundary, ← hsrc] using he
  · simp only [splitAt, hboundary, ← hsrc, he]
    ring

#print axioms CommonPrefix.split_shift
end CriticalFK.P471
