import CriticalFK.S49DefsCut
import CriticalFK.P170Loops
import MoT.S27F2A
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! P612: the counted-loop base law is s-finite, including arbitrary measurable counts. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S49 ST3

def countKernel {N : Set (LoopCollection × Loop)} (hN : Measurable (S49.counting N)) :
    Kernel LoopCollection Loop := ⟨S49.counting N, hN⟩

instance countKernel_sfinite {N : Set (LoopCollection × Loop)}
    (hN : Measurable (S49.counting N)) : IsSFiniteKernel (countKernel hN) := by
  let κ := countKernel hN
  let κn (n : ℕ) := κ.restrict (P170.measurableSet_cell n)
  have hle (Γ : LoopCollection) : κ Γ ≤ P13.counting Γ := Measure.restrict_le_self
  have hfin (n : ℕ) : IsSFiniteKernel (κn n) := by
    apply MoT.S27F2.isSFiniteKernel_of_finite
    intro Γ
    rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
    exact ((hle Γ (P170.cell n)).trans_lt (P170.counting_cell_finite Γ n)).ne
  have hcover (Γ : LoopCollection) : ∀ᵐ L ∂κ Γ, L ∈ ⋃ n, P170.cell n := by
    have h0 : ∀ᵐ L ∂P13.counting Γ, L ∈ ⋃ n, P170.cell n := by
      change P13.counting Γ (⋃ n, P170.cell n)ᶜ = 0
      have hm := (MeasurableSet.iUnion P170.measurableSet_cell).compl
      rw [P13.counting, Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
      intro i
      rw [Measure.dirac_apply' _ hm, indicator_of_notMem]
      intro hi
      obtain ⟨n, hn⟩ := P13.exists_largeLoops i.val.1
      apply hi
      rw [show (⋃ n, P170.cell n) = ⋃ n, P13.largeLoops n from iUnion_disjointed]
      exact mem_iUnion.2 ⟨n, hn⟩
    exact ae_iff.2 (Measure.absolutelyContinuous_of_le (hle Γ) (ae_iff.1 h0))
  have he : κ = Kernel.sum κn := by
    ext1 Γ
    rw [Kernel.sum_apply]
    simp only [κn, Kernel.restrict_apply]
    have hd : Pairwise (Function.onFun Disjoint P170.cell) := disjoint_disjointed _
    rw [← Measure.restrict_iUnion hd P170.measurableSet_cell,
      Measure.restrict_eq_self_of_ae_mem (hcover Γ)]
  change IsSFiniteKernel κ
  rw [he]
  exact Kernel.isSFiniteKernel_sum (hκs := hfin)

theorem count_base_sfinite {W : Window} (M : Measure (Fld W)) (ν : Measure LoopCollection)
    [SFinite M] [SFinite ν] {N : Set (LoopCollection × Loop)}
    (hN : Measurable (S49.counting N)) :
    SFinite ((M.prod ν).bind fun x => (S49.counting N x.2).map (Prod.mk x)) := by
  let κ : Kernel (Fld W × LoopCollection) Loop :=
    (countKernel hN).comap Prod.snd measurable_snd
  let η : Kernel (Fld W × LoopCollection) ((Fld W × LoopCollection) × Loop) :=
    (Kernel.deterministic id measurable_id) ×ₖ κ
  have he (x : Fld W × LoopCollection) :
      η x = (S49.counting N x.2).map (Prod.mk x) := by
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.comap_apply]
    rfl
  have hh : (M.prod ν).bind (fun x => (S49.counting N x.2).map (Prod.mk x)) =
      η ∘ₘ (M.prod ν) := by
    change _ = (M.prod ν).bind η
    congr 1
    exact funext fun x => (he x).symm
  rw [hh]
  infer_instance

end CriticalFK.P612
