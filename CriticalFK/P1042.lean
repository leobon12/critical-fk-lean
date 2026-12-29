import CriticalFK.P983Plan
import CriticalFK.P475Good

/-! P1042: the reader equation for the selected child (`P983.Gap1`).
`reader_iff` says exactly what the equation means with the old text of `S05.lengthReadout`: the raw path of the child is càdlàg at EVERY time,
or its a.e. version is 0. `Gap1_after` has this single equation,
`P475.LengthReadoutTwo`, as its hypothesis. `Gap4_after` is the assembly of P983 without `Gap1` and without raw splits at every time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1042
open P933 P983

/-- **What the equation needs with the old text**, for one input. The definition is only used through its two branches, given as hypotheses, so that
this file does not depend on the text. -/
theorem reader_iff {d : S05.MarkedD} {g : S05.Geometry}
    (hold : S05.lengthReadout 2 d g =
      if h : IsCadlag (P475.rawSplit 2 d g) then ⟨P475.rawSplit 2 d g, h⟩ else S05.constantLengths 0) :
    S05.lengthReadout 2 d g = P475.pathReadout 2 d g ↔
      IsCadlag (P475.rawSplit 2 d g) ∨ P475.pathReadout 2 d g = S05.constantLengths 0 := by
  by_cases hc : IsCadlag (P475.rawSplit 2 d g)
  · exact iff_of_true (P475.pathReadout_eq hc).symm (Or.inl hc)
  · rw [hold, dite_eq_right hc]
    exact ⟨fun h => Or.inr h.symm, fun h => (h.resolve_left hc).symm⟩

/-- **`P983.Gap1` after the switch.** `lengthReadout_two` is the new text of `S05.lengthReadout` at charge 2. -/
theorem Gap1_after (lengthReadout_two : P475.LengthReadoutTwo) : CriticalFK.P983.Gap1 :=
  fun _ _ _ _ _ _ _ _ _ => ae_of_all _ fun _ _ _ _ _ => lengthReadout_two _ _

/-- A path readout which is not 0 has the raw splits at almost every time. -/
theorem raw_ae_of_ne {d : S05.MarkedD} {g : S05.Geometry} (hn : ∃ r, (S05.lengthReadout 2 d g).val r ≠ 0) :
    ∀ᵐ r : ℝ, 0 < r → (S05.lengthReadout 2 d g).val r.toNNReal = P475.rawSplit 2 d g r.toNNReal := by
  have he := P475.pathReadout_of_ne hn
  by_cases H : ∃ z : S05.LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal
  · obtain ⟨z, hz⟩ := H
    rw [← he, P475.pathReadout_of hz]
    exact hz
  · obtain ⟨r, hr⟩ := hn
    refine absurd ?_ hr
    rw [← he, P475.pathReadout, dite_eq_right H]
    rfl

/-- `P983.redirect_raw` at almost every time: true with the old and with the new text. -/
theorem redirect_raw_ae (ht : S44.Q13_transport) (h : S44.P5_3) {z : S05.Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) {u : ℝ} (hu : 0 < u) (huz : u < S07.coordinate a z) :
    ∀ᵐ w ∂S07.signedInputLaw z c, ∀ᵐ r : ℝ, 0 < r → (redirected z c a u w).2.val r.toNNReal =
      P475.rawSplit 2 (redirectDisk z a u w) (redirectGeometry z c a u w) r.toNNReal := by
  have hv := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * S44.sideLabel z a u, (z.1 + z.2) * (1 - S44.sideLabel z a u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  have hc := signed_corner ht h hz' c
  rw [← P474.remark_split hz c (S44.sideLabel z a u)] at hc
  filter_upwards [ae_of_ae_map (P474.measurable_remark (S44.sideLabel z a u)).aemeasurable hc] with w hw
  refine raw_ae_of_ne (d := redirectDisk z a u w) (g := redirectGeometry z c a u w) ⟨0, fun he => ?_⟩
  have hp := hw.2.2.2.1 0 (by simpa using hw.1)
  change (S05.lengthReadout 2 (redirectDisk z a u w) (redirectGeometry z c a u w)).val 0 ∈ F04.positiveQuadrant at hp
  rw [he] at hp
  exact (lt_irrefl (0 : ℝ)) hp.1

/-- Almost every time stays so after a shift. -/
theorem ae_shift {p : ℝ → Prop} (t : ℝ) (h : ∀ᵐ r : ℝ, p r) : ∀ᵐ s : ℝ, p (t + s) :=
  (measurePreserving_add_left volume t).quasiMeasurePreserving.ae h

theorem Gap4_after (lengthReadout_two : P475.LengthReadoutTwo) (h2 : CriticalFK.P983.Gap2) (h3 : CriticalFK.P983.Gap3) :
    CriticalFK.P933.Gap4 := by
  intro ht h z hz c a u hu huz
  filter_upwards [redirect_raw_ae ht h hz c a hu huz, h2 ht h z hz c a u hu huz, h3 ht h z hz c a u hu huz] with w hr hchart hintr
  intro t hc D H
  refine ⟨lengthReadout_two _ _, ?_⟩
  filter_upwards [hchart t hc D H, hintr t hc D H, ae_shift (t : ℝ) hr] with s hcs his hrs hs
  have e : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
    rw [Real.toNNReal_add t.coe_nonneg hs.le, Real.toNNReal_coe]
  rw [← e, hrs (add_pos_of_nonneg_of_pos t.coe_nonneg hs), e]
  exact raw_tail_of_states D H (Real.toNNReal_pos.2 hs) (hcs hs) (his hs)

end CriticalFK.P1042
