import CriticalFK.P796Length
import CriticalFK.S49Statements1
import CriticalFK.P601Basic
import CriticalFK.P230Law

/-! P796: the normalized gauge, and its mean under the free disk after a shift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P796
open S49

def plen (I : Core) : ℝ := (perim 2 I.1).toReal

/-- `gaugeMass` on positive lengths, 1 elsewhere: measurable on the whole line. -/
def goodMass (l : ℝ) : ℝ≥0∞ := if 0 < l then gaugeMass l else 1

def weight (I : Core) : ℝ≥0∞ := gauge I.1 / goodMass (plen I)

theorem measurable_plen : Measurable plen :=
  (((Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen).comp
    measurable_fst).ennreal_toReal

theorem measurable_gauge : Measurable (gauge : PField → ℝ≥0∞) :=
  (measurable_const.add P601.measurable_mass).inv

theorem measurable_goodMass (hM : S49.E1_marks) : Measurable goodMass := by
  have h := (hM 1 one_pos).2.2.2.2.2.2 gauge measurable_gauge
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0 : ℝ)))
  · convert h using 1
    funext l
    exact ite_eq_left l.2
  · convert (measurable_const : Measurable fun _ : ((Ioi (0 : ℝ))ᶜ : Set ℝ) => (1 : ℝ≥0∞)) using 1
    funext l
    exact ite_eq_right l.2

theorem measurable_weight (hM : S49.E1_marks) : Measurable weight :=
  (measurable_gauge.comp measurable_fst).div ((measurable_goodMass hM).comp measurable_plen)

theorem weight_eq {I : Core} (h : 0 < plen I) :
    weight I = gauge I.1 / gaugeMass (perim 2 I.1).toReal := by
  rw [weight, goodMass, ite_eq_left h]; rfl

theorem plen_shift (I : Core) (c : ℝ) : plen (shift I.1 c, I.2) = Real.exp c * plen I := by
  change (perim 2 (shift I.1 c)).toReal = _
  rw [perim_shift zero_lt_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
  rfl

theorem mean_weight_shift (hM : S49.E1_marks) (hG : S49.E1_gauge) {l s : ℝ} (hl : 0 < l)
    (hs : 0 < s) :
    ∫⁻ I, weight (shift I.1 (Real.log s), I.2) ∂coreLaw l = (ENNReal.ofReal (s ^ 2))⁻¹ := by
  have hsl := mul_pos hs hl
  obtain ⟨hsf, hae, -, -, hsc, -, -⟩ := hM l hl
  have := hsf
  have : IsProbabilityMeasure nest :=
    inferInstanceAs (IsProbabilityMeasure (nestP : Measure ST3.LoopCollection))
  have ms : Measurable (fun h : PField => shift h (Real.log s)) := P230.measurable_shift_const _
  have mg : Measurable (fun h : PField => gauge (shift h (Real.log s))) := measurable_gauge.comp ms
  have hm : gaugeMass (s * l) =
      ENNReal.ofReal (s ^ 2) * ∫⁻ h, gauge (shift h (Real.log s)) ∂discLaw 2 l := by
    rw [gaugeMass, hsc s hs, lintegral_smul_measure, smul_eq_mul, lintegral_map measurable_gauge ms]
  have mw : Measurable (fun I : Core => weight (shift I.1 (Real.log s), I.2)) :=
    (measurable_weight hM).comp ((ms.comp measurable_fst).prodMk measurable_snd)
  have h1 : ∫⁻ I, weight (shift I.1 (Real.log s), I.2) ∂coreLaw l =
      ∫⁻ h, gauge (shift h (Real.log s)) * (gaugeMass (s * l))⁻¹ ∂discLaw 2 l := by
    rw [coreLaw, lintegral_prod _ mw.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hae] with h hh
    have hp : (perim 2 h).toReal = l := by
      rw [perim, hh.1.2.1, ENNReal.toReal_ofReal hl.le]
    have he (Γ : ST3.LoopCollection) : weight (shift h (Real.log s), Γ) =
        gauge (shift h (Real.log s)) * (gaugeMass (s * l))⁻¹ := by
      have hq : plen (shift h (Real.log s), Γ) = s * l := by
        have := plen_shift (h, Γ) (Real.log s)
        rw [Real.exp_log hs] at this
        rw [this]; exact congrArg (s * ·) hp
      rw [weight, hq, goodMass, ite_eq_left hsl, div_eq_mul_inv]
    simp only [he, lintegral_const, measure_univ, mul_one]
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [h1, lintegral_mul_const _ mg]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [mul_right_comm, mul_comm (∫⁻ h, gauge (shift h (Real.log s)) ∂discLaw 2 l), ← hm]
  exact ENNReal.mul_inv_cancel (hG _ hsl).1.ne' (hG _ hsl).2.1.ne

/-- Refreshing the shifted weight gives back the unshifted weight, times `s⁻²`. -/
theorem refresh_weight (hM : S49.E1_marks) (hG : S49.E1_gauge) {s : ℝ} (hs : 0 < s) {I : Core}
    (h : 0 < plen I) :
    refresh (fun I' => weight (shift I'.1 (Real.log s), I'.2)) I =
      weight I * (ENNReal.ofReal (s ^ 2))⁻¹ := by
  rw [weight_eq h, refresh]
  exact congrArg _ (mean_weight_shift hM hG h hs)

end CriticalFK.P796
