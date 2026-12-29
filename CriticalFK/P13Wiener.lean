import BouRabeeGwynne.EuclideanWienerLaw
import MoT.S04L1A
import MoT.Pf.S02_C8b2a
import MoT.Pf.S02_Dynkin
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13

abbrev WPath := BouRabeeGwynne.BrownianPath 2

def complexPath (W : WPath) : C(ℝ≥0, ℂ) :=
  ⟨fun s => (W s 0 : ℂ) + (W s 1 : ℂ) * Complex.I, by fun_prop⟩

lemma complexPath_measurable : Measurable complexPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (by fun_prop : Continuous fun W : WPath =>
    (W t 0 : ℂ) + (W t 1 : ℂ) * Complex.I).measurable

lemma realWiener_eq : BouRabeeGwynne.realWienerLaw = MoT.Lev.wiener := by
  exact MoT.S04L1.ext_of_preBrownian
    BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal
    MoT.S04L1.isPreBrownianReal_wiener

lemma complexPath_law : (BouRabeeGwynne.euclideanWienerLaw 2).map complexPath =
    MoT.Lev.wienerC := by
  let Φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ≥0, ℂ) :=
    fun w => ⟨fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I, by fun_prop⟩
  have hm : Measurable Φ := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (by fun_prop : Continuous fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
      (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I).measurable
  have he : MoT.Lev.wienerC = (MoT.Lev.wiener.prod MoT.Lev.wiener).map Φ := by
    unfold MoT.Lev.wienerC
    congr 1
    funext w
    apply ContinuousMap.ext
    intro t
    simp only [MoT.Lev.toC, dite_eq_left (show Continuous (fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I) by fun_prop), ContinuousMap.coe_mk]
    rfl
  rw [BouRabeeGwynne.euclideanWienerLaw,
    Measure.map_map complexPath_measurable BouRabeeGwynne.measurable_assembleBrownianPath,
    realWiener_eq, he, ← (measurePreserving_piFinTwo (fun _ : Fin 2 => MoT.Lev.wiener)).map_eq,
    Measure.map_map hm (MeasurableEquiv.piFinTwo _).measurable]
  rfl

local instance : CompactSpace (Iic (1 : ℝ≥0)) :=
  isCompact_iff_compactSpace.mp (by
    rw [show Iic (1 : ℝ≥0) = Icc 0 1 by ext x; simp]
    exact isCompact_Icc)

def pathSize (w : C(ℝ≥0, ℂ)) : ℝ := ‖w.restrict (Iic 1)‖

lemma pathSize_continuous : Continuous pathSize := by
  exact (ContinuousMap.continuous_precomp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Iic (1 : ℝ≥0), ℝ≥0))).norm

lemma pathSize_nonneg (w : C(ℝ≥0, ℂ)) : 0 ≤ pathSize w := norm_nonneg _

lemma norm_le_pathSize (w : C(ℝ≥0, ℂ)) (s : ℝ≥0) (hs : s ≤ 1) :
    ‖w s‖ ≤ pathSize w := (w.restrict (Iic 1)).norm_coe_le_norm ⟨s, hs⟩

lemma pathSize_moment (n : ℕ) : Integrable (fun w => pathSize w ^ n) MoT.Lev.wienerC := by
  obtain ⟨Ω, mΩ, P, 𝓕, Z, W, hZ, h0, hWm, hW, hZW⟩ :=
    MoT.Pf.S02_C8b2.exists_wiener_bm 0
  rw [← hW]
  apply (integrable_map_measure (pathSize_continuous.pow n).aestronglyMeasurable
    hWm.aemeasurable).mpr
  have hi := MoT.Pf.S02_Dynkin.integrable_sup_pow hZ h0 1 n
  convert hi using 1
  funext ω
  change (pathSize (W ω)) ^ n = (⨆ s : Iic (1 : ℝ≥0), ‖Z s ω‖) ^ n
  apply congrArg (fun x : ℝ => x ^ n)
  unfold pathSize
  rw [ContinuousMap.norm_eq_iSup_norm]
  congr 1
  funext s
  simp [hZW]

lemma complexPath_moment (n : ℕ) :
    Integrable (fun W => pathSize (complexPath W) ^ n)
      (BouRabeeGwynne.euclideanWienerLaw 2) := by
  have h := pathSize_moment n
  rw [← complexPath_law] at h
  exact (integrable_map_measure (pathSize_continuous.pow n).aestronglyMeasurable
    complexPath_measurable.aemeasurable).mp h

lemma bridge_midpoint_nonzero :
    ∀ᵐ W ∂BouRabeeGwynne.euclideanWienerLaw 2,
      complexPath W (1 / 2) - complexPath W 0 -
        (1 / 2 : ℂ) * (complexPath W 1 - complexPath W 0) ≠ 0 := by
  let P := BouRabeeGwynne.euclideanWienerLaw 2
  let B : ℝ≥0 → WPath → ℝ := fun t W => W t 0
  have hB := (BouRabeeGwynne.isBrownianReal_euclideanWienerLaw (d := 2) 0).toIsPreBrownianReal
  have hm (t : ℝ≥0) : Measurable (B t) := (by fun_prop : Continuous (B t)).measurable
  let X : WPath → ℝ := fun W => B 1 W - B (1 / 2) W
  let Y : WPath → ℝ := fun W => -B (1 / 2) W
  have hind : IndepFun X Y P := by
    have h := (hB.indepFun_shift (1 / 2)).comp (measurable_pi_apply (1 / 2))
      ((measurable_pi_apply (⟨1 / 2, show (1 / 2 : ℝ≥0) ≤ 1 / 2 from le_rfl⟩ : Iic (1 / 2 : ℝ≥0))).neg)
    convert h using 1 <;> norm_num [X, Y, B, Function.comp_def]
  have hX : HasLaw X (gaussianReal 0 (1 / 2)) P := by
    have h := (hB.shift (1 / 2)).hasLaw_eval (1 / 2)
    convert h using 1 <;> norm_num [X, B]
  have hY : HasLaw Y (gaussianReal 0 (1 / 2)) P := by
    simpa [Y, B, P, Pi.neg_def] using ProbabilityTheory.gaussianReal_neg (hB.hasLaw_eval (1 / 2))
  have hsum : HasLaw (X + Y) (gaussianReal 0 1) P := by
    refine ⟨((hm 1).sub (hm (1 / 2)) |>.add (hm (1 / 2)).neg).aemeasurable, ?_⟩
    convert gaussianReal_add_gaussianReal_of_indepFun hind hX hY using 1 <;> norm_num
  have hn : ∀ᵐ W ∂P, (X + Y) W ≠ 0 := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    have hz := hsum.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)
    change P {W | ¬ (X + Y) W ≠ 0} = 0
    simpa only [not_not, ofPred_eq_eq_singleton, measure_singleton] using hz
  filter_upwards [hn, hB.eval_zero_ae_eq_zero] with W hW hW0
  intro he
  have hr := congrArg Complex.re he
  simp only [complexPath, ContinuousMap.coe_mk, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hr
  norm_num at hr
  apply hW
  change B 1 W - B (1 / 2) W + -B (1 / 2) W = 0
  change W 0 0 = 0 at hW0
  dsimp [B]
  linarith

#print axioms complexPath_moment
#print axioms bridge_midpoint_nonzero
end CriticalFK.P13
