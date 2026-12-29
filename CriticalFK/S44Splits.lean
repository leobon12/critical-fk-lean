import CriticalFK.S44StatementsNest
import CriticalFK.P230Run

/-! S44, statements 5a: from almost every split to every length. `Q14_scale` is an open statement (owner P467, next to
`Q14_link`); everybody may assume it. The rest is proved. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.S44
open S07 hiding Side

/-- **The old form gives the new one** for properties which do not depend on the scale (proof of H08). -/
theorem forSplits_of_scale {R : ℝ × ℝ → Prop}
    (hR : ∀ l : ℝ, 0 < l → ∀ z ∈ F04.positiveQuadrant, R z → R (l * z.1, l * z.2))
    (h : ∀ᵐ z ∂volume.restrict F04.positiveQuadrant, R z) : ForSplits R := by
  intro s hs
  have hQ : F04.positiveQuadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext z; simp [F04.positiveQuadrant]
  rw [hQ, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have h2 := Measure.ae_ae_of_ae_prod h
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ, (∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), R (x, y)) ∧ 0 < x := by
    have h3 := h2.and (ae_restrict_mem measurableSet_Ioi)
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
      rw [ae_neBot]; intro h0
      have := congrArg (fun m : Measure ℝ => m univ) h0
      simp at this
    exact h3.exists
  rw [ae_restrict_iff' measurableSet_Ioi] at hx
  rw [ae_restrict_iff' measurableSet_Ioo]
  set N : Set ℝ := {y | ¬ (y ∈ Ioi (0 : ℝ) → R (x, y))} with hN
  have hN0 : volume N = 0 := hx
  have hpos : ∀ y ∈ N, 0 < y := fun y hy => by
    simp only [hN, mem_ofPred_eq, Classical.not_imp] at hy; exact hy.1
  have him : volume ((fun y : ℝ => x / (x + y)) '' N) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN0
    intro y hy
    have := hpos y hy
    exact ((differentiableAt_const x).div ((differentiableAt_const x).add differentiableAt_id)
      (by show x + y ≠ 0; positivity)).differentiableWithinAt
  refine measure_mono_null ?_ him
  intro u hu
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hu
  obtain ⟨⟨h0, h1⟩, hu⟩ := hu
  have h1' : 0 < 1 - u := by linarith
  refine ⟨x * (1 - u) / u, ?_, ?_⟩
  · simp only [hN, mem_ofPred_eq, Classical.not_imp]
    refine ⟨by simp only [mem_Ioi]; positivity, fun hc => hu ?_⟩
    have := hR (s * u / x) (by positivity) (x, x * (1 - u) / u) (by
      rw [hQ]; exact ⟨hx0, by simp only [mem_Ioi]; positivity⟩) hc
    convert this using 2 <;> field_simp
  · field_simp; ring
/-- Add `log l` to the field of the disk: all lengths are multiplied by `l`; marks and the auxiliary field stay. -/
def scaleInput (l : ℝ) (w : S05.MarkedD × Fld dWin) : S05.MarkedD × Fld dWin :=
  (((P230.resc (Real.log l) w.1.1.1, w.1.1.2), w.1.2), w.2)

/-- **Q14, scaling**: the disk with the split `l z` is the disk with the split `z` with a constant added to its field; the pair `duoOf` is
shifted in the first field only. Owner P467.
from: `S04.diskField` (the shift in it is `log (s / boundary length)`), `P230.diskState_shift`, S04.L4_4_joint (the length of the shape is in `(0,∞)` almost
surely), `boundaryLabel` and `lengthProbability` do not see a factor; `S08J.chg_shift`.
The rest is deterministic and PROVED in P230, with `scaled_input` below: `P230.Shifted.geom` (regions, birth times, sides), `P230.Shifted.raw` (cuts),
`P230.Shifted.size` (lengths times `l`), `P230.Shifted.state` (remaining disks). -/
def Q14_scale : Prop := ∀ l : ℝ, 0 < l → ∀ z ∈ F04.positiveQuadrant, ∀ c : ℝ,
  (signedInputLaw z c).map (scaleInput l) = signedInputLaw (l * z.1, l * z.2) c ∧
  ∀ᵐ w ∂signedInputLaw z c, duoOf c (scaleInput l w) = (shift (duoOf c w).1 (Real.log l), (duoOf c w).2)

/-- The bridge to the lemmas of P230. -/
theorem scaled_input (l : ℝ) (w : S05.MarkedD × Fld dWin) : P230.Shifted (Real.log l) w.1 (scaleInput l w).1 := ⟨rfl, rfl, rfl⟩

/-- The geometry of the exploration does not change. -/
theorem scaled_geometry (c l : ℝ) (w : S05.MarkedD × Fld dWin) : (signedSample c (scaleInput l w)).2 = (signedSample c w).2 := rfl

theorem resc_inv (a : ℝ) (D : S04.DiskState) : P230.resc (-a) (P230.resc a D) = D := by
  have e : ∀ b : ℝ, P230.fac (-b) * P230.fac b = 1 := fun b => by
    apply NNReal.eq; rw [NNReal.coe_mul, P230.fac_coe, P230.fac_coe, ← Real.exp_add, neg_add_cancel, Real.exp_zero, NNReal.coe_one]
  refine Prod.ext (P230.shift_shift_neg _ _) (Prod.ext ?_ ?_)
  · show P230.fac (2 * -a) • P230.fac (2 * a) • D.2.1 = _
    rw [smul_smul, show 2 * -a = -(2 * a) by ring, e, one_smul]
  · show P230.fac (-a) • P230.fac a • D.2.2 = _
    rw [smul_smul, e, one_smul]

theorem scale_inv {l : ℝ} (w : S05.MarkedD × Fld dWin) : scaleInput l⁻¹ (scaleInput l w) = w := by
  unfold scaleInput
  simp only [Real.log_inv, resc_inv]

theorem measurable_resc (a : ℝ) : Measurable (P230.resc a) := by
  have h1 : Measurable fun h : S04.StripField => shift h a := IGBlueprint.Lib.N25_2.measurable_add_fld _
  have h2 : ∀ b : ℝ≥0, Measurable fun μ : FiniteMeasure ℂ => b • μ := fun b => by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
    have e : (fun μ : FiniteMeasure ℂ => ((b • μ : FiniteMeasure ℂ) : Measure ℂ) s) = fun μ : FiniteMeasure ℂ => (b : ℝ≥0∞) * (μ : Measure ℂ) s := by
      funext μ
      rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    change Measurable fun μ : FiniteMeasure ℂ => ((b • μ : FiniteMeasure ℂ) : Measure ℂ) s
    rw [e]
    exact ((Measure.measurable_coe hs).comp measurable_subtype_coe).const_mul _
  exact (h1.comp measurable_fst).prodMk (((h2 _).comp measurable_snd.fst).prodMk ((h2 _).comp measurable_snd.snd))

theorem measurable_scaleInput (l : ℝ) : Measurable (scaleInput l) :=
  ((((measurable_resc _).comp measurable_fst.fst.fst).prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd).prodMk measurable_snd

/-- **How to use it**: an almost sure property, measurable or not, passes to the split `l z`. -/
theorem ae_scale (h : Q14_scale) {l : ℝ} (hl : 0 < l) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {c : ℝ}
    {p : S05.MarkedD × Fld dWin → Prop} (hp : ∀ᵐ w ∂signedInputLaw z c, p (scaleInput l w)) :
    ∀ᵐ w ∂signedInputLaw (l * z.1, l * z.2) c, p w := by
  let e : S05.MarkedD × Fld dWin ≃ᵐ S05.MarkedD × Fld dWin :=
    ⟨⟨scaleInput l, scaleInput l⁻¹, scale_inv, fun w => by simpa using scale_inv (l := l⁻¹) w⟩,
      measurable_scaleInput l, measurable_scaleInput l⁻¹⟩
  rw [← (h l hl z hz c).1]
  exact (e.measurableEmbedding.ae_map_iff).2 hp

end CriticalFK.S44
