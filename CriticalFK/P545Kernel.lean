import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Constructions.Projective

/-! P545: two general facts on conditional laws. A sequence is conditionally the same for two inputs if its finite parts
are; and a kernel which does not change between two inputs with the same local data is a function of the local data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P545

/-- Equality of the conditional laws of all finite parts gives equality of the conditional laws. -/
theorem condDistrib_eq_of_finite {A V F Y : Type*} [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {μ : Measure A} [IsFiniteMeasure μ] {Z : A → ℕ → Y}
    (hZ : AEMeasurable Z μ) {v : A → V} (hv : AEMeasurable v μ) {f : A → F} (hf : AEMeasurable f μ)
    (h : ∀ s : Finset ℕ, ∀ᵐ a ∂μ, condDistrib (fun a => s.restrict (Z a)) v μ (v a) =
      condDistrib (fun a => s.restrict (Z a)) f μ (f a)) :
    ∀ᵐ a ∂μ, condDistrib Z v μ (v a) = condDistrib Z f μ (f a) := by
  have hr (s : Finset ℕ) : Measurable (s.restrict : (ℕ → Y) → (s → Y)) := Finset.measurable_restrict s
  have e1 := ae_all_iff.2 fun s : Finset ℕ => ae_of_ae_map hv (condDistrib_comp hv hZ (hr s))
  have e2 := ae_all_iff.2 fun s : Finset ℕ => ae_of_ae_map hf (condDistrib_comp hf hZ (hr s))
  filter_upwards [ae_all_iff.2 h, e1, e2] with a h0 h1 h2
  refine IsProjectiveLimit.unique (P := fun s : Finset ℕ => (condDistrib Z f μ (f a)).map s.restrict) (fun s => ?_)
    fun s => rfl
  have h3 := h1 s
  have h4 := h2 s
  rw [Kernel.map_apply _ (hr s)] at h3 h4
  exact h3.symm.trans ((h0 s).trans h4)

/-- If Φ takes the same value at two points of S with the same local data, for every coupling of two copies of the
input, then Φ is on S a function of the local data. S need not be measurable. -/
theorem local_kernel {F L Y : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] [MeasurableSpace L]
    [StandardBorelSpace L] [MeasurableSpace Y] {μ : Measure F} [IsProbabilityMeasure μ] {l : F → L}
    (hl : Measurable l) (Φ : Kernel F Y) [IsMarkovKernel Φ] (S : Set F)
    (h : ∀ P : Measure (F × F), IsProbabilityMeasure P → P.map Prod.fst ≪ μ → P.map Prod.snd ≪ μ →
      (∀ᵐ p ∂P, l p.1 = l p.2) → ∀ᵐ p ∂P, p.1 ∈ S → Φ p.1 = Φ p.2) :
    ∃ Q : Kernel L Y, IsMarkovKernel Q ∧ ∀ᵐ x ∂μ, x ∈ S → Φ x = Q (l x) := by
  let κ : Kernel L F := condDistrib id l μ
  have hκ : μ.map l ⊗ₘ κ = μ.map fun x => (l x,x) := compProd_map_condDistrib hl.aemeasurable aemeasurable_id
  let P : Measure (F × F) := μ ⊗ₘ κ.comap l hl
  have hP : P.map (Prod.map l id) = μ.map l ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply (hl.prodMap measurable_id) hs, Measure.compProd_apply ((hl.prodMap measurable_id) hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hl]
    rfl
  have h2 : P.map Prod.snd = μ := by
    have h3 := congrArg (Measure.map Prod.snd) (hP.trans hκ)
    rw [Measure.map_map measurable_snd (hl.prodMap measurable_id),
      Measure.map_map (f := fun x => (l x,x)) measurable_snd (hl.prodMk measurable_id)] at h3
    exact h3.trans Measure.map_id
  have h4 : ∀ᵐ p ∂P, l p.1 = l p.2 := by
    have hm : MeasurableSet {q : L × F | q.1 = l q.2} := measurableSet_eq_fun measurable_fst (hl.comp measurable_snd)
    have h5 : ∀ᵐ q ∂μ.map l ⊗ₘ κ, q.1 = l q.2 := by
      rw [hκ]
      exact (ae_map_iff (hl.prodMk measurable_id).aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
    rw [← hP] at h5
    exact ae_of_ae_map (hl.prodMap measurable_id).aemeasurable h5
  have h6 := h P inferInstance (by rw [← Measure.fst, Measure.fst_compProd]) (by rw [h2]) h4
  refine ⟨Φ ∘ₖ κ, inferInstance, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h6] with x hx hS
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, lintegral_congr_ae (g := fun _ => Φ x s)
    ((show ∀ᵐ y ∂κ (l x), x ∈ S → Φ x = Φ y from hx).mono fun y hy => by simp only [hy hS])]
  simp

end CriticalFK.P545
