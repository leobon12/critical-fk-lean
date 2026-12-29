import CriticalFK.S13StatementsEmbedding
import CriticalFK.F08Operations

/-! P307: the conditional embedding extension and the removal of neutral marks
(U7.4-embedded, U7.4-neutral, pp. 125–126). No hypotheses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P307

/-- If the kernel reads only `g a`, then forgetting `a` down to `g a` keeps it. -/
theorem map_compProd_comap {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] (μ : Measure A) [SFinite μ] (K : Kernel B V) [IsSFiniteKernel K]
    {g : A → B} (hg : Measurable g) :
    (μ ⊗ₘ K.comap g hg).map (fun z => (g z.1, z.2)) = μ.map g ⊗ₘ K := by
  have hm : Measurable (fun z : A × V => (g z.1, z.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

/-- The same, with the first marginal of the image as base. -/
theorem disintegration_map {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] (P : Measure (A × V)) [SFinite P] (K : Kernel B V) [IsMarkovKernel K]
    {g : A → B} (hg : Measurable g) (h : P = P.fst ⊗ₘ K.comap g hg) :
    P.map (fun z => (g z.1, z.2)) = (P.map (fun z => (g z.1, z.2))).fst ⊗ₘ K := by
  have e : P.map (fun z => (g z.1, z.2)) = P.fst.map g ⊗ₘ K := by
    conv_lhs => rw [h]
    exact map_compProd_comap P.fst K hg
  rw [e, Measure.fst_compProd]

theorem U7_4_embedded_of : CriticalFK.S13.U7_4_embedded := by
  intro T E U _ _ _ P _ K _ q _ h
  have e : F08.extend P q = (P.fst ⊗ₘ q) ⊗ₘ K.comap Prod.fst measurable_fst := by
    conv_lhs => rw [h]
    exact F08.extend_compProd P.fst K q
  have f : (F08.extend P q).fst = P.fst ⊗ₘ q := by rw [e, Measure.fst_compProd]
  refine ⟨by rw [f]; exact e, f, ?_⟩
  rw [e, map_compProd_comap (P.fst ⊗ₘ q) K measurable_fst]
  change (P.fst ⊗ₘ q).fst ⊗ₘ K = P
  rw [Measure.fst_compProd]
  exact h.symm

theorem U7_4_neutral_of : CriticalFK.S13.U7_4_neutral := by
  intro X Ξ C V _ _ _ _ P _ K _ select hs h
  exact ⟨disintegration_map P (K.comap Prod.fst measurable_fst)
    (g := fun a => (a.1, select a)) (measurable_fst.prodMk hs) h,
    disintegration_map P K measurable_fst h⟩

end CriticalFK.P307
