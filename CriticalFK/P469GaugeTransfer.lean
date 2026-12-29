import CriticalFK.P469GaugeBack
import CriticalFK.P469Transfer
import CriticalFK.P469InputLine

/-! Transfer of good orbit representatives to marked-disk samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

/-- The invariant full set of quantum fields transfers without choosing a
representative of the disk in advance. -/
theorem link_ae_first_mem (hL : Q14_link) (c : ℝ) {G : Set HField}
    (hG : MeasurableSet G) (hGa : ∀ᵐ h ∂D2, h ∈ G)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c, (duoOf c w).1 ∈ G := by
  let : SFinite D2 := by unfold D2; infer_instance
  let : IsProbabilityMeasure zeroLaw := zeroLaw_probability
  let F : Duo → ℝ≥0∞ := (Prod.fst ⁻¹' Gᶜ).indicator 1
  have hm : Measurable F := measurable_one.indicator (hG.compl.preimage measurable_fst)
  have hInv : DuoInvariant F := by
    intro x a ha
    simp only [F, Set.indicator_apply, mem_preimage, mem_compl_iff, hi a ha x.1, Pi.one_apply]
  have hzero : ∫⁻ x, F x ∂duoLaw = 0 := by
    apply (lintegral_eq_zero_iff hm).2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGa] with x hx
    exact indicator_of_notMem (by simpa using hx) _
  have h := link_ae_zero hL c hm hInv hzero
  refine h.mono fun z hz => hz.mono fun w hw => ?_
  by_contra hn
  have he : F (duoOf c w) = 1 := indicator_of_mem hn _
  exact one_ne_zero (he.symm.trans hw)

/-- Full good representatives exist in the original law. -/
theorem ae_good_representative (hB : Q14_beads) (hF : Q14_family)
    (h12 : S42.Q12_pair) {G : Set HField} (hGa : ∀ᵐ h ∂D2, h ∈ G) :
    ∀ᵐ x ∂duoLaw, x.1 ∈ G ∧
      (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
      trunkLen .left x < ⊤ ∧
      line (dilDuo (gaugeRadius x.1) x).2 =
        (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹)) := by
  let : SFinite D2 := by unfold D2; infer_instance
  let : IsProbabilityMeasure zeroLaw := zeroLaw_probability
  obtain ⟨V, _, hV⟩ := nest_pair_clock hF h12
  filter_upwards [hB.1, hV, Measure.quasiMeasurePreserving_fst.ae hGa,
    ae_line_random_dil measurable_gaugeRadius gaugeRadius_pos] with x hb hv hx hl
  exact ⟨hx, hb, (ENNReal.toReal_pos_iff.1 hv.1).2, hl⟩

/-- On any input law where the independently chosen dilation respects the
line, the original nested lengths agree with their gauged values. -/
theorem input_nests_eq_gauge (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family)
    (h12 : S42.Q12_pair) (c : ℝ) {G : Set HField}
    (hG : MeasurableSet G) (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c,
        ∀ s, nestLens s (duoOf c w) = nestLens s (gaugeDuo G (duoOf c w)) := by
  let P : Duo → Prop := fun y => ∃ x : Duo,
    gaugeDuo G x = y ∧ x.1 ∈ G ∧
    (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
    trunkLen .left x < ⊤ ∧
    line (dilDuo (gaugeRadius x.1) x).2 =
      (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹))
  have hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x) :=
    (ae_good_representative hB hF h12 hGa).mono fun x hx => ⟨x, rfl, hx⟩
  have hT := link_ae_gauge hL c hG hg hi hP
  filter_upwards [hT, link_ae_first_mem hL c hG hGa hi, ae_input_line_gauge c] with z hp hm hl
  filter_upwards [hp, hm, hl] with w hw hwm hwl
  obtain ⟨x, he, hx, hgood, hf, hxl⟩ := hw
  intro s
  have h1 := nestLens_of_same_gauge hx hwm he hgood hf (hg x.1 hx).1 hxl hwl s
  have h2 := nestLens_dil_of_good (gaugeRadius_pos x.1) hgood hf (hg x.1 hx).1 hxl s
  rw [← he, gaugeDuo, ite_eq_left hx, h2]
  exact h1

end CriticalFK.P469

#print axioms CriticalFK.P469.input_nests_eq_gauge
