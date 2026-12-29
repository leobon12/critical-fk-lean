import CriticalFK.P783Refresh
import CriticalFK.P783Count

/-! P783: the refreshed based count is the Palm law with the separation weight. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P783
open ST3 (LoopCollection Loop loopInterior mapCollection)
open S08

/-- **The refreshed count.** `S43.WholePlane` gives simple loops which miss a given point. -/
theorem Gap4_of (hW : S43.WholePlane) : P623.Gap4 := by
  intro hr hN hM
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hw : Measurable (fun x : DecoratedPalmPoint =>
      separationWeight (sideArea (forgetPalm x))) := by
    have h := P170.measurable_sideArea.comp P170.measurable_forget
    exact ENNReal.measurable_ofReal.comp ((h.const_mul 2).mul (h.const_sub 1))
  rw [refresh_lintegral hf, lintegral_withDensity_eq_lintegral_mul _ hw hf]
  refine Eq.trans ?_ (P170.decorated_lintegral _ _ (hw.mul hf)).symm
  calc
    _ = ∫⁻ s, ∫⁻ p, sepCount f (ST2.resampledState s p, oldMarks p) ∂marksK s
          ∂(ST2.Pcrit : Measure ST2.State) := by
      refine lintegral_congr_ae ?_
      filter_upwards [marks_distinct hr] with s hs
      have hF : Measurable (fun x : (Marks × LoopCollection) × Loop =>
          if OnePoint.some (0 : ℂ) ∈ loopInterior x.2 then
            f (P623.movedPalm (s, x.1.2, x.2, false) x.1.1) else 0) :=
        Measurable.ite (measurable_snd measurableSet_zero)
          (hf.comp (measurable_movedPalm.comp ((measurable_const.prodMk (measurable_fst.snd.prodMk
            (measurable_snd.prodMk measurable_const))).prodMk measurable_fst.fst)))
          measurable_const
      refine (count_swap (marksK s) cle hF).trans ?_
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with p hp
      exact moved_integral hW hN hM hf s hp
    _ = ∫⁻ s, ∫⁻ q, sepCount f (s, q) ∂marksK s ∂(ST2.Pcrit : Measure ST2.State) :=
      exchange hr (measurable_sepCount hf)
    _ = _ := lintegral_congr fun s => sep_integral hW hN hM hf s

#print axioms Gap4_of
end CriticalFK.P783
