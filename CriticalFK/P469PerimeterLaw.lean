import CriticalFK.P469InputScale
import CriticalFK.P469ConditionalPath
import CriticalFK.P469CornerScale
import CriticalFK.S44Splits

/-! The nested-length decoder has the corner law at every perimeter,
for almost every split label. The clock is not used in this scaling step. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

def HasInputDecoder (c : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ q : DiskInput → S07.CornerPath, Measurable q ∧
    (S07.signedInputLaw z c).map q = S07.cornerLaw z ∧
    ∀ᵐ w ∂S07.signedInputLaw z c, FitsNests (duoNests (duoOf c w)) (q w)

theorem decoder_at_scaled_split (hScale : Q14_scale)
    {c : ℝ} {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : DiskInput → S07.CornerPath} (hq : Measurable q)
    (hLaw : (S07.signedInputLaw z c).map q = S07.cornerLaw z)
    (hFits : ∀ᵐ w ∂S07.signedInputLaw z c, FitsNests (duoNests (duoOf c w)) (q w))
    (hShift : ∀ᵐ w ∂S07.signedInputLaw z c, ∀ b : ℝ, ∀ s,
      nestLens s (shiftDuo b (duoOf c w)) = scaleNest (Real.exp b) (nestLens s (duoOf c w)))
    {l : ℝ} (hl : 0 < l) : HasInputDecoder c (l * z.1, l * z.2) := by
  let a : ℝ≥0 := ⟨l, hl.le⟩
  have ha : 0 < a := hl
  let q' : DiskInput → S07.CornerPath := scaleCorner a ha ∘ q ∘ scaleInput l⁻¹
  have hq' : Measurable q' :=
    (measurable_scaleCorner a ha).comp (hq.comp (measurable_scaleInput l⁻¹))
  have he : q' ∘ scaleInput l = scaleCorner a ha ∘ q := by
    funext w
    dsimp only [q', Function.comp_apply]
    rw [scale_inv]
  refine ⟨q', hq', ?_, ?_⟩
  · rw [← (hScale l hl z hz c).1, Measure.map_map hq' (measurable_scaleInput l),
      he, ← Measure.map_map (measurable_scaleCorner a ha) hq, hLaw, cornerLaw_scale hz a ha]
    rfl
  · apply ae_scale hScale hl hz
    filter_upwards [hFits, hShift, (hScale l hl z hz c).2] with w hw hshift hinput
    have hn : duoNests (duoOf c (scaleInput l w)) =
        fun s => scaleNest l (duoNests (duoOf c w) s) := by
      funext s
      change nestLens (ofSide7 s) (duoOf c (scaleInput l w)) = _
      rw [hinput]
      exact (hshift (Real.log l) (ofSide7 s)).trans (by rw [Real.exp_log hl]; rfl)
    rw [hn, show q' (scaleInput l w) = scaleCorner a ha (q w) from congrFun he w]
    exact hw.scale a ha

theorem input_decoder_forSplits (hL : Q14_link) (hB : Q14_beads)
    (hF : Q14_family) (h12 : S42.Q12_pair) (hScale : Q14_scale) (c : ℝ) :
    ForSplits (HasInputDecoder c) := by
  let R : ℝ × ℝ → Prop := fun z => ∀ l : ℝ, 0 < l →
    HasInputDecoder c (l * z.1, l * z.2)
  have hR : ForSplits R := by
    apply forSplits_of_scale
    · intro l hl z hz hr t ht
      change HasInputDecoder c (t * (l * z.1), t * (l * z.2))
      rw [← mul_assoc, ← mul_assoc]
      exact hr (t * l) (mul_pos ht hl)
    · obtain ⟨q, hq, hqLaw⟩ := exists_input_decoder hL hB hF h12 c
      filter_upwards [hqLaw, input_nests_shift hL hB hF h12 c,
        ae_restrict_mem measurableSet_quadrant] with z hqz hshift hz
      intro l hl
      exact decoder_at_scaled_split hScale hz hq hqz.1 hqz.2 hshift hl
  intro s hs
  filter_upwards [hR s hs] with u hu
  simpa only [one_mul] using hu 1 zero_lt_one

theorem decoded_law_forSplits (hL : Q14_link) (hB : Q14_beads)
    (hF : Q14_family) (h12 : S42.Q12_pair) (hScale : Q14_scale) (c : ℝ) :
    ForSplits fun z =>
      AEMeasurable (fun w => decodeNests (duoNests (duoOf c w))) (S07.signedInputLaw z c) ∧
      (S07.signedInputLaw z c).map (fun w => decodeNests (duoNests (duoOf c w))) = S07.cornerLaw z ∧
      ∀ᵐ w ∂S07.signedInputLaw z c,
        FitsNests (duoNests (duoOf c w)) (decodeNests (duoNests (duoOf c w))) := by
  intro s hs
  filter_upwards [input_decoder_forSplits hL hB hF h12 hScale c s hs] with u hu
  obtain ⟨q, hq, hLaw, hFits⟩ := hu
  have he : (fun w => decodeNests (duoNests (duoOf c w))) =ᵐ[S07.signedInputLaw
      (s * u, s * (1 - u)) c] q := hFits.mono fun w hw => decodeNests_eq hw
  refine ⟨hq.aemeasurable.congr he.symm, (Measure.map_congr he).trans hLaw, ?_⟩
  filter_upwards [he, hFits] with w hw hf
  rwa [hw]

end CriticalFK.P469

#print axioms CriticalFK.P469.input_decoder_forSplits
#print axioms CriticalFK.P469.decoded_law_forSplits
