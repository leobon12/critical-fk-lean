import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff

/-! P1136: disintegration identities used in the composition. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1136

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

/-- The image of the fibre laws under a map which depends on the base point. -/
def fib (K : Kernel A B) (F : A × B → C) : Kernel A C := (Kernel.id ×ₖ K).map F

theorem fib_apply (K : Kernel A B) [IsMarkovKernel K] {F : A × B → C} (hF : Measurable F) (a : A) :
    fib K F a = (K a).map fun b => F (a, b) := by
  unfold fib
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left]
  rfl

theorem fib_markov (K : Kernel A B) [IsMarkovKernel K] {F : A × B → C} (hF : Measurable F) :
    IsMarkovKernel (fib K F) := by
  unfold fib; exact Kernel.IsMarkovKernel.map _ hF

theorem compProd_fib (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsMarkovKernel K]
    {F : A × B → C} (hF : Measurable F) :
    (μ ⊗ₘ K).map (fun p => (p.1, F p)) = μ ⊗ₘ fib K F := by
  have := fib_markov K hF
  have hm : Measurable fun p : A × B => (p.1, F p) := measurable_fst.prodMk hF
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have hFa : Measurable fun b => F (a, b) := hF.comp measurable_prodMk_left
  rw [fib_apply K hF, Measure.map_apply hFa (measurable_prodMk_left hs)]
  rfl

/-- A kernel read along a map of the base. -/
theorem compProd_comap (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel C B) [IsMarkovKernel K]
    {F : A → C} (hF : Measurable F) :
    (μ ⊗ₘ K.comap F hF).map (fun p => (F p.1, p.2)) = μ.map F ⊗ₘ K := by
  have hm : Measurable fun p : A × B => (F p.1, p.2) := (hF.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hF]
  rfl

/-- An independent first coordinate may be carried through a disintegration. -/
theorem prod_disint (μ : Measure A) [IsFiniteMeasure μ] {P : Measure D} [IsFiniteMeasure P]
    {k : D → C} {l : D → B} (hk : Measurable k) (hl : Measurable l) (K : Kernel C B) [IsMarkovKernel K]
    (h : P.map (fun d => (k d, l d)) = P.map k ⊗ₘ K) :
    (μ.prod P).map (fun p => ((p.1, k p.2), l p.2)) =
      (μ.prod (P.map k)) ⊗ₘ K.comap Prod.snd measurable_snd := by
  have hm : Measurable fun p : A × D => ((p.1, k p.2), l p.2) :=
    (measurable_fst.prodMk (hk.comp measurable_snd)).prodMk (hl.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun a => ?_
  have ha : Measurable fun q : C × B => ((a, q.1), q.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h1 := congrArg (fun ν => ν ((fun q : C × B => ((a, q.1), q.2)) ⁻¹' s)) h
  rw [Measure.map_apply (hk.prodMk hl) (ha hs), Measure.compProd_apply (ha hs)] at h1
  exact h1

/-- Integrating out an independent coordinate of the base. -/
def out (ρ : Measure C) (L : Kernel (A × C) B) : Kernel A B :=
  ((Kernel.const A ρ) ⊗ₖ L).map Prod.snd

theorem out_apply (ρ : Measure C) [IsProbabilityMeasure ρ] (L : Kernel (A × C) B) [IsMarkovKernel L]
    (a : A) {s : Set B} (hs : MeasurableSet s) : out ρ L a s = ∫⁻ c, L (a, c) s ∂ρ := by
  unfold out
  rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.compProd_apply (measurable_snd hs)]
  rfl

theorem out_markov (ρ : Measure C) [IsProbabilityMeasure ρ] (L : Kernel (A × C) B)
    [IsMarkovKernel L] : IsMarkovKernel (out ρ L) := by
  unfold out; exact Kernel.IsMarkovKernel.map _ measurable_snd

theorem compProd_out (μ : Measure A) [IsFiniteMeasure μ] (ρ : Measure C) [IsProbabilityMeasure ρ]
    (L : Kernel (A × C) B) [IsMarkovKernel L] :
    ((μ.prod ρ) ⊗ₘ L).map (fun p => (p.1.1, p.2)) = μ ⊗ₘ out ρ L := by
  have := out_markov ρ L
  have hm : Measurable fun p : (A × C) × B => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left (hm hs)).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [out_apply ρ L a (measurable_prodMk_left hs)]
  rfl

/-- Almost sure properties of the integrated law hold in almost all fibres. -/
theorem ae_of_out {ρ : Measure C} [IsProbabilityMeasure ρ] {L : Kernel (A × C) B} [IsMarkovKernel L]
    {a : A} {s : Set B} (hs : MeasurableSet s) (h : ∀ᵐ b ∂out ρ L a, b ∈ s) :
    ∀ᵐ c ∂ρ, ∀ᵐ b ∂L (a, c), b ∈ s := by
  have h1 : out ρ L a sᶜ = 0 := h
  have hm : Measurable fun c => L (a, c) sᶜ :=
    (Kernel.measurable_coe L hs.compl).comp measurable_prodMk_left
  rw [out_apply ρ L a hs.compl, lintegral_eq_zero_iff hm] at h1
  exact h1

end CriticalFK.P1136
