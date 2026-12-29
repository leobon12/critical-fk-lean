import CriticalFK.P1079Transport
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! P1307: identities of integrals over a counted law pass to almost every fibre, for all events
of a countably generated record at once. Pure measure theory. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1307

/-- One event determines nothing; a countable algebra determines all. -/
theorem all_events {X Z : Type} [MeasurableSpace X] [mZ : MeasurableSpace Z] {μ : Measure X}
    {ρ : X → Z} (hρ : Measurable ρ) {F : X → ℂ} (hF : Integrable F μ) {𝒜 : Set (Set Z)}
    (hg : mZ = MeasurableSpace.generateFrom 𝒜) (hp : IsPiSystem 𝒜) (hu : univ ∈ 𝒜)
    (h : ∀ C ∈ 𝒜, ∫ x in ρ ⁻¹' C, F x ∂μ = 0) {C : Set Z} (hC : MeasurableSet C) :
    ∫ x in ρ ⁻¹' C, F x ∂μ = 0 := by
  induction C, hC using MeasurableSpace.induction_on_inter hg hp with
  | empty => simp
  | basic C hC => exact h C hC
  | compl C hC ih =>
    have h1 := integral_add_compl (hρ hC) hF
    have h2 := h _ hu
    rw [preimage_univ, setIntegral_univ] at h2
    rw [ih, h2, zero_add] at h1
    exact h1
  | iUnion f hd hm ih =>
    rw [preimage_iUnion, integral_iUnion (fun n => hρ (hm n))
      (fun i j hij => (hd hij).preimage ρ) hF.integrableOn]
    simp only [ih, tsum_zero]

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [mZ : MeasurableSpace Z]

/-- One event at almost every fibre. -/
theorem slice_one {Λ : Measure X} {a : X → Y} (ha : Measurable a) [SigmaFinite (Λ.map a)]
    (M : Kernel Y X) [IsMarkovKernel M]
    (hM : Λ.map (fun x => (a x, x)) = (Λ.map a).compProd M) {B : Set Y} (hB : MeasurableSet B)
    {S : Set X} (hS : MeasurableSet S) {F : X → ℂ} (hF : Measurable F) {c : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ c)
    (h : ∀ B' ⊆ B, MeasurableSet B' → Λ (a ⁻¹' B') < ∞ → ∫ x in a ⁻¹' B' ∩ S, F x ∂Λ = 0) :
    ∀ᵐ V ∂Λ.map a, V ∈ B → ∫ x in S, F x ∂M V = 0 := by
  let f : Y → ℂ := fun V => ∫ x in S, F x ∂M V
  have hfm : StronglyMeasurable f := by
    have h1 : f = fun V => ∫ x, S.indicator F x ∂M V := by
      funext V; exact (integral_indicator hS).symm
    rw [h1]
    exact ((hF.indicator hS).stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
      (κ := M) (f := fun z : Y × X => S.indicator F z.2)
  have hc : 0 ≤ c ∨ IsEmpty X := by
    by_cases hx : Nonempty X
    · exact Or.inl ((norm_nonneg _).trans (hb hx.some))
    · exact Or.inr (not_nonempty_iff.1 hx)
  have hfb : ∀ V, ‖f V‖ ≤ |c| := fun V => by
    refine (norm_integral_le_of_norm_le_const (C := |c|)
      (ae_of_all _ fun x => (hb x).trans (le_abs_self c))).trans ?_
    refine mul_le_of_le_one_right (abs_nonneg c) ?_
    rw [measureReal_restrict_apply_univ]
    exact measureReal_le_one
  have hz : B.indicator f =ᵐ[Λ.map a] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hsf => ?_)
      (fun s hs hsf => ?_)
    · have : IsFiniteMeasure ((Λ.map a).restrict s) := ⟨by simpa using hsf⟩
      refine Integrable.of_bound (hfm.indicator hB).aestronglyMeasurable |c| (ae_of_all _ fun V => ?_)
      by_cases hV : V ∈ B
      · rw [indicator_of_mem hV]; exact hfb V
      · rw [indicator_of_notMem hV, norm_zero]; exact abs_nonneg c
    · rw [setIntegral_indicator hB]
      have hsB := hs.inter hB
      have hfin : (Λ.map a) (s ∩ B) < ∞ := (measure_mono inter_subset_left).trans_lt hsf
      have hg : Measurable fun x => (a x, x) := ha.prodMk measurable_id
      have hFp : Measurable fun z : Y × X => F z.2 := hF.comp measurable_snd
      have hi : IntegrableOn (fun z : Y × X => F z.2) ((s ∩ B) ×ˢ S) ((Λ.map a).compProd M) := by
        have : IsFiniteMeasure (((Λ.map a).compProd M).restrict ((s ∩ B) ×ˢ S)) := by
          refine ⟨?_⟩
          rw [Measure.restrict_apply_univ, ← hM, Measure.map_apply hg (hsB.prod hS)]
          refine (measure_mono (t := a ⁻¹' (s ∩ B)) fun x hx => hx.1).trans_lt ?_
          rwa [← Measure.map_apply ha hsB]
        exact Integrable.of_bound hFp.aestronglyMeasurable c (ae_of_all _ fun z => hb z.2)
      have h2 := Measure.setIntegral_compProd (μ := Λ.map a) (κ := M) hsB hS hi
      rw [← hM, setIntegral_map (hsB.prod hS) hFp.aestronglyMeasurable hg.aemeasurable] at h2
      refine h2.symm.trans ?_
      refine h (s ∩ B) inter_subset_right hsB ?_
      rwa [← Measure.map_apply ha hsB]
  filter_upwards [hz] with V hV hVB
  rwa [indicator_of_mem hVB] at hV

/-- **All events of a countably generated record at almost every fibre.** -/
theorem slice [MeasurableSpace.CountablyGenerated Z]
    {Λ : Measure X} {a : X → Y} (ha : Measurable a) [SigmaFinite (Λ.map a)]
    (M : Kernel Y X) [IsMarkovKernel M]
    (hM : Λ.map (fun x => (a x, x)) = (Λ.map a).compProd M) {B : Set Y} (hB : MeasurableSet B)
    {ρ : X → Z} (hρ : Measurable ρ) {F : X → ℂ} (hF : Measurable F) {c : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ c)
    (h : ∀ B' ⊆ B, MeasurableSet B' → Λ (a ⁻¹' B') < ∞ → ∀ C, MeasurableSet C →
      ∫ x in a ⁻¹' B' ∩ ρ ⁻¹' C, F x ∂Λ = 0) :
    ∀ᵐ V ∂Λ.map a, V ∈ B → ∀ C, MeasurableSet C → ∫ x in ρ ⁻¹' C, F x ∂M V = 0 := by
  obtain ⟨b, hbc, hbg⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Z)
  let 𝒜 := generateSetAlgebra b
  have hA : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hc : 𝒜.Countable := countable_generateSetAlgebra hbc
  have hgen : mZ = MeasurableSpace.generateFrom 𝒜 := by
    rw [hbg]; exact generateFrom_generateSetAlgebra_eq.symm
  have hm : ∀ C ∈ 𝒜, MeasurableSet C := fun C hC => by
    rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hC
  have h1 : ∀ᵐ V ∂Λ.map a, ∀ C ∈ 𝒜, V ∈ B → ∫ x in ρ ⁻¹' C, F x ∂M V = 0 :=
    (ae_ball_iff hc).2 fun C hC => slice_one ha M hM hB (hρ (hm C hC)) hF hb
      fun B' h1 h2 h3 => h B' h1 h2 h3 C (hm C hC)
  filter_upwards [h1] with V hV hVB C hC
  exact all_events hρ (Integrable.of_bound hF.aestronglyMeasurable c (ae_of_all _ hb)) hgen
    (fun s hs t ht _ => hA.inter_mem hs ht) hA.univ_mem (fun C hC => hV C hC hVB) hC

/-- Limits of vanishing integrals of bounded functions. -/
theorem limit_zero {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} {k : ℕ → X → ℂ} {k0 : X → ℂ}
    {c : ℝ} (hm : ∀ n, AEStronglyMeasurable (k n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖k n x‖ ≤ c)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => k n x) atTop (𝓝 (k0 x)))
    (h0 : ∀ n, ∫ x in A, k n x ∂μ = 0) : ∫ x in A, k0 x ∂μ = 0 := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict A) (fun _ => c)
    (fun n => (hm n).restrict) (integrable_const c) (fun n => ae_restrict_of_ae (hb n))
    (ae_restrict_of_ae ht)
  simp only [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- If the parts of `C` inside countably many events are null for `F`, so is `C`. -/
theorem union_zero {μ : Measure X} {F : X → ℂ} (hF : Integrable F μ) {ρ : X → Z}
    (hρ : Measurable ρ) {s : ℕ → Set Z} (hs : ∀ n, MeasurableSet (s n)) {C : Set Z}
    (hC : MeasurableSet C) (hCs : ρ ⁻¹' C ⊆ ρ ⁻¹' ⋃ n, s n)
    (h : ∀ n, ∫ x in ρ ⁻¹' (C ∩ disjointed s n), F x ∂μ = 0) : ∫ x in ρ ⁻¹' C, F x ∂μ = 0 := by
  have h1 : ρ ⁻¹' C = ⋃ n, ρ ⁻¹' (C ∩ disjointed s n) := by
    rw [← preimage_iUnion, ← inter_iUnion, iUnion_disjointed, preimage_inter, inter_eq_left.2 hCs]
  rw [h1, integral_iUnion (fun n => hρ (hC.inter (MeasurableSet.disjointed hs n)))
    (fun i j hij => (((disjoint_disjointed s) hij).mono inter_subset_right
      inter_subset_right).preimage ρ) hF.integrableOn]
  simp only [h, tsum_zero]

end CriticalFK.P1307
