import CriticalFK.P1895Defs
import CriticalFK.P598Copies
import CriticalFK.P589FieldsCore
import CriticalFK.P1310Read

/-! P1895: almost every sequence of copies consists of good samples with one common local field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10

theorem copies_good {μ : Measure P1759.Frame} {U : Window} {P : Type} [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P) [IsMarkovKernel κ]
    {G : P1759.Frame → Prop} (hG : ∀ᵐ u ∂μ, G u) :
    P1759.OnCopies μ U κ fun ω => ∀ s t, G (ω s) ∧ localField U (ω s).1.1.2 = localField U (ω t).1.1.2 := by
  intro hfin a
  let := P589.localPair_standardBorel U
  have mf : Measurable (P1759.frameData U) := (P589.localFields_measurable U).comp measurable_fst.fst
  have ma : Measurable a := (mf.comp measurable_fst).prodMk measurable_snd
  let := P208.localAuxiliary_standardBorel U
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have hG1 : ∀ᵐ r ∂(μ ⊗ₘ κ), r.1 ∉ N := by
    by_cases hs : SFinite μ
    · refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun u => u ∉ N) ?_
      change ∀ᵐ u ∂(μ ⊗ₘ κ).fst, u ∉ N
      rw [Measure.fst_compProd]
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    · rw [Measure.compProd_of_not_sfinite _ _ hs]; simp
  have hj : (μ ⊗ₘ κ).map (fun r => (a r, r.1)) = (μ ⊗ₘ κ).map a ⊗ₘ P598.exterior (μ ⊗ₘ κ) a :=
    (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
  have hm : MeasurableSet {x : (S15.LocalPair U × P) × P1759.Frame | x.2 ∉ N ∧ localField U x.2.1.1.2 = x.1.1.2} :=
    (measurable_snd hNm.compl).inter (measurableSet_eq_fun ((P203.measurable_localField U).comp (by fun_prop)) (by fun_prop))
  have h1 : ∀ᵐ x ∂(μ ⊗ₘ κ).map a ⊗ₘ P598.exterior (μ ⊗ₘ κ) a, x.2 ∉ N ∧ localField U x.2.1.1.2 = x.1.1.2 := by
    rw [← hj]
    exact (ae_map_iff (ma.prodMk measurable_fst).aemeasurable hm).2 (hG1.mono fun r hr => ⟨hr, rfl⟩)
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with l hl
  filter_upwards [P598.copies_all _ hl] with ω hω s t
  exact ⟨by by_contra hc; exact (hω s).1 (hN hc), (hω s).2.trans (hω t).2.symm⟩

end CriticalFK.P1895
