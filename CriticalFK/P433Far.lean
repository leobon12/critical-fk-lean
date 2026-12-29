import CriticalFK.P433Zoom
import CriticalFK.P433AeTag
import CriticalFK.S41DefsCut
import MoT.S12NB

/-! P433, part K: length and area in the units of S04 below 2; the good event of a tagged field; two tagged fields which agree off the
half-disk about the tag have the same lengths and areas there. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open MoT.S24N15A (farW mem_far far_le)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a : ℝ}

/-- Length in the units of S04. -/
abbrev ln (η : ℝ) (k : HField) : Measure ℝ := S41.lenM η k
/-- Area on the half-plane. -/
def ar (η : ℝ) (k : HField) : Measure ℂ := (S04.stripArea η (chg η quantumStrip Complex.exp k)).map Complex.exp

/-- The units. -/
def cL (η : ℝ) : ℝ≥0∞ := ENNReal.ofReal (S04.boundaryScale η) * (ENNReal.ofReal (S04.gap η))⁻¹
def cA (η : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (2 * (2 - η)))⁻¹

theorem ln_lt (hη : η ∈ Ioo (0 : ℝ) 2) (k : HField) : ln η k = cL η • qLen η k := by
  show ENNReal.ofReal _ • S04.boundaryInitial η {0}ᶜ k = _
  unfold S04.boundaryInitial S04.boundaryBelow cL
  rw [ite_eq_right hη.2.ne, eL0, smul_smul]

theorem cL_top (hη : η ∈ Ioo (0 : ℝ) 2) : cL η ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hη.2)).ne')

theorem cA_top (hη : η ∈ Ioo (0 : ℝ) 2) : cA η ≠ ⊤ :=
  ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith [hη.2])).ne'

theorem exp_im (B : Set ℂ) : Complex.exp '' (Complex.exp ⁻¹' B ∩ points quantumStrip) = B ∩ points hWin := by
  rw [← P98.exp_image]

theorem ar_lt (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.AreaGood η k) : ar η k = cA η • qArea η k := by
  obtain ⟨g1, g2⟩ := S03A4.area_chart hη H S06O2.conf_exp
  ext B hB
  have hm : MeasurableSet (Complex.exp ⁻¹' B) := Complex.continuous_exp.measurable hB
  rw [ar, Measure.map_apply Complex.continuous_exp.measurable hB, S04.stripArea, ite_eq_right hη.2.ne, Measure.smul_apply, smul_eq_mul]
  show (ENNReal.ofReal (2 * (2 - η)))⁻¹ * qArea η (chg η quantumStrip Complex.exp k) (Complex.exp ⁻¹' B) = _
  congr 1
  rw [P98.inter_eq g1.lim.1, g2 _ inter_subset_right (hm.inter quantumStrip.isOpen.measurableSet), P98.exp_image,
    ← P98.inter_eq H.lim.1]

/-- The good event of a tagged field. -/
structure Tg (η : ℝ) (k : HField) : Prop where
  edge : Sk03.EdgeGood η {0}ᶜ k
  area : Sk03.AreaGood η k
  ok : Ok η k
  circ : qArea η k (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1) = 0

theorem Tg.shift (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Tg η k) (u : ℝ) : Tg η (shift k u) := by
  refine ⟨edge_good_shift hη H.edge u, area_good_shift hη H.area u, ok_shift H.ok u, ?_⟩
  have h := (S03A2M.area_add hη H.area (u := fun _ => u) continuousOn_const).2
  show qArea η (k + regular hWin fun _ => u) _ = 0
  rw [h]; exact withDensity_absolutelyContinuous _ _ H.circ

theorem tag_fld_shift (G : HField) (u : ℝ) : tagFld η a 1 G u = shift (tagFld η a 1 G 0) u := by rw [tag_shift, zero_add]

theorem ae_Tg (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∀ᵐ G ∂freeH, ∀ u, Tg η (tagFld η a 1 G u) := by
  have h0 : volume (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1) = 0 := Measure.addHaar_sphere _ _ _
  have hm : Measurable fun G : HField => G + regular hWin (tagMean η a 1) := S11P.meas_addF _
  filter_upwards [ae_tag_good hη ha, ae_of_ae_map hm.aemeasurable (S12N.area_null hη (S24N15A.tag_class η a 1) h0)] with G h1 h2 u
  rw [tag_fld_shift]
  refine Tg.shift hη ⟨h1.1, h1.2.1, h1.2.2, ?_⟩ u
  rw [show tagFld η a 1 G 0 = G + regular hWin (tagMean η a 1) from S11T.shift_zero _]
  exact h2

/-- The outer parts. -/
def outR : Set ℝ := {x | 1 ≤ |x - Real.exp 1|}
def outC : Set ℂ := {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖}

theorem meas_outR : MeasurableSet outR := measurableSet_le measurable_const (by fun_prop)
theorem meas_outC : MeasurableSet outC := measurableSet_le measurable_const (by fun_prop)

theorem far_eq (hη : η ∈ Ioo (0 : ℝ) 2) {k k' : HField} (H : Tg η k) (H' : Tg η k') (e : restrictField farW k = restrictField farW k') :
    (∀ B ⊆ outR, MeasurableSet B → qLen η k B = qLen η k' B) ∧ ∀ B ⊆ outC, MeasurableSet B → qArea η k B = qArea η k' B := by
  constructor
  · intro B hB hBm
    have h1 : ∀ {k : HField}, Tg η k → qLen η k B = edgeLen η Jf (restrictField farW k) B := fun {k} H => by
      rw [(far_len H.ok).1, Measure.restrict_apply hBm]
      congr 1
      refine (inter_eq_left.2 fun x hx => ?_).symm
      intro h
      have h2 : 1 ≤ |x - Real.exp 1| := hB hx
      exact absurd h2 (not_le.2 (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩))
    rw [h1 H, h1 H', e]
  · intro B hB hBm
    have h1 : ∀ {k : HField}, Tg η k → qArea η k B = qArea η (restrictField farW k) B := fun {k} H => by
      rw [(S03A4.area_restrict far_le H.area.lim).2, Measure.restrict_apply hBm]
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      refine (measure_mono (t := B ∩ points farW ∪ (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1 ∪ (points hWin)ᶜ)) fun z hz => ?_).trans
        ((measure_union_le _ _).trans (by rw [measure_union_null H.circ H.area.lim.1, add_zero]))
      by_cases hh : z ∈ points hWin
      · rcases eq_or_lt_of_le (show 1 ≤ ‖z - (Real.exp 1 : ℝ)‖ from hB hz) with h | h
        · exact Or.inr (Or.inl (by rw [mem_sphere_iff_norm]; exact h.symm))
        · exact Or.inl ⟨hz, mem_far.2 ⟨hh, h⟩⟩
      · exact Or.inr (Or.inr hh)
    rw [h1 H, h1 H', e]

/-- Tagged fields: a constant multiplies the measures. -/
theorem ln_shift (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.EdgeGood η {0}ᶜ k) (u : ℝ) :
    ln η (shift k u) = ENNReal.ofReal (Real.exp (η / 2 * u)) • ln η k := by
  have h := (Sk03.A2d_of hη S03A6B.flat0 H (u := fun _ => u) continuousOn_const).2
  rw [ln_lt hη, ln_lt hη, smul_comm]
  congr 1
  rw [eL0, eL0, withDensity_const] at h
  exact h

theorem ar_shift (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.AreaGood η k) (u : ℝ) :
    ar η (shift k u) = ENNReal.ofReal (Real.exp (η * u)) • ar η k := by
  have h := (S03A2M.area_add hη H (u := fun _ => u) continuousOn_const).2
  rw [withDensity_const] at h
  rw [ar_lt hη (area_good_shift hη H u), ar_lt hη H, smul_comm]
  congr 1

end CriticalFK.P433
