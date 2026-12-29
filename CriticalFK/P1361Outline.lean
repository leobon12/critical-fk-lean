import CriticalFK.P1177Plan
import CriticalFK.P484Area
import CriticalFK.P186Arrays
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! P1361: localization is read from the cut code. The remaining chain is
scaled disk tightness, perimeter localization, and integration over the mixture. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1361

def codeArea (c : P191.CutCode) : ℝ :=
  ((S03.diskVolume c.2.2.1 : ℝ) + S03.diskVolume c.2.2.2 + c.1.1 + c.1.2) / 2

def CodeLocalized (R P : ℝ) (c : P191.CutCode) : Prop :=
  codeArea c ≤ P1177.areaCutoff R P ∧
    (c.1.1 : ℝ) ≤ R * P ∧ (c.1.2 : ℝ) ≤ R * P

theorem readCode_area {P : ℝ} {x : I01.PalmSample}
    (hx : I01.palmWeight P x ≠ 0) :
    codeArea (P659.readCode x) = ((x.1 + 1 : ℕ) : ℝ) := by
  have hb := (P659.weight_support hx).1
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law
    (m := I01.markedLoop x) hb rfl rfl
  have hc := ((P84.ringCut_iff P70.U3_tutte_of _ _ _ _).mp
    (P85.selected_spec hq)).2.2
  have hv := (P84.cut_counts P70.U3_tutte_of hc).1
  rw [P659.readCode_of_selected hq]
  unfold codeArea
  have hv' : (S03.diskVolume q.2.1 : ℝ) + S03.diskVolume q.2.2 +
      ((I01.palmBlue x : ℝ) + I01.palmRed x) = 2 * ((x.1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hv
  dsimp only
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [I01.palmBlue, I01.palmRed, add_assoc, mul_comm] using hv'

theorem localization_transfer (R P : ℝ) :
    I01.pairLaw P {x | ¬ P1177.Localized R P x} ≤
      S48.mixedCode P {c | ¬ CodeLocalized R P c} := by
  rw [← P659.pairLaw_readCode P660.ring_law,
    Measure.map_apply P659.readCode_measurable .of_discrete]
  apply measure_mono_ae
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  refine Eventually.of_forall fun x hx hbad hgood => hbad ?_
  have hp := P659.readCode_perimeters P660.ring_law hx
  change P1177.Localized R P x
  rcases hgood with ⟨ha, hb, hr⟩
  rw [readCode_area hx] at ha
  have hblue : (P659.readCode x).1.1 = I01.palmBlue x := congrArg Prod.fst hp
  have hred : (P659.readCode x).1.2 = I01.palmRed x := congrArg Prod.snd hp
  exact ⟨ha, by simpa only [hblue] using hb, by simpa only [hred] using hr⟩

theorem Gap1_of_code
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ P : ℝ in atTop, S48.mixedCode P {c | ¬ CodeLocalized R P c} ≤ η) :
    P1177.Gap1 := by
  intro η hη
  obtain ⟨R, hR, h⟩ := h η hη
  exact ⟨R, hR, h.mono fun P hP => (localization_transfer R P).trans hP⟩

end CriticalFK.P1361

#print axioms CriticalFK.P1361.Gap1_of_code
#print axioms CriticalFK.P484.volume_limit
#print axioms CriticalFK.P660.length_coupled
#print axioms CriticalFK.P659.pairLaw_readCode
#print axioms CriticalFK.P186.tight_of_tendsto
