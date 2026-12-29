import CriticalFK.P88Read

/-! P1966: general facts. Two kernels with the same integrals over a sigma-finite base are equal almost everywhere, also when the values are only
sigma-finite; the second factor of a sigma-finite product is sigma-finite. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1966

variable {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]

/-- Kernels with the same integrals over the base. -/
theorem ae_kernel [MeasurableSpace.CountablyGenerated Y] {P : Measure S} [SigmaFinite P] {κ η : S → Measure Y} (mκ : Measurable κ) (mη : Measurable η)
    (C : ℕ → Set Y) (hC : ∀ n, MeasurableSet (C n)) (hu : ⋃ n, C n = univ) (hf : ∀ s n, η s (C n) ≠ ∞)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ s in A, κ s B ∂P = ∫⁻ s in A, η s B ∂P) : ∀ᵐ s ∂P, κ s = η s := by
  let G := generatePiSystem (MeasurableSpace.countableGeneratingSet Y ∪ range C)
  have hG : G.Countable := P88.countable_pi (MeasurableSpace.countable_countableGeneratingSet.union (countable_range C))
  have hb : ∀ B ∈ MeasurableSpace.countableGeneratingSet Y ∪ range C, MeasurableSet B := by
    rintro B (hB | ⟨n, rfl⟩)
    exacts [MeasurableSpace.measurableSet_countableGeneratingSet hB, hC n]
  have hm : ∀ B ∈ G, MeasurableSet B := fun B hB => generatePiSystem_measurableSet hb B hB
  have key : ∀ᵐ s ∂P, ∀ B ∈ G, κ s B = η s B := (ae_ball_iff hG).2 fun B hB =>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((Measure.measurable_coe (hm B hB)).comp mκ) ((Measure.measurable_coe (hm B hB)).comp mη)
      fun A hA _ => h A B hA (hm B hB)
  filter_upwards [key] with s hs
  refine (Measure.ext_of_generateFrom_of_iUnion G C ?_ (isPiSystem_generatePiSystem _) hu
    (fun n => subset_generatePiSystem_self _ (.inr ⟨n, rfl⟩)) (hf s) fun B hB => (hs B hB).symm).symm
  rw [generateFrom_generatePiSystem_eq]
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hb)
  conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Y)]
  exact MeasurableSpace.generateFrom_mono subset_union_left

/-- Markov kernels are fixed by the joint law. -/
theorem ae_markov [MeasurableSpace.CountablyGenerated Y] {P : Measure S} [SigmaFinite P] {κ η : Kernel S Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : P ⊗ₘ κ = P ⊗ₘ η) : ∀ᵐ s ∂P, κ s = η s := by
  refine ae_kernel κ.measurable η.measurable (fun _ => univ) (fun _ => MeasurableSet.univ) (iUnion_const _) (fun s _ => measure_ne_top _ _) fun A B hA hB => ?_
  rw [← Measure.compProd_apply_prod hA hB, ← Measure.compProd_apply_prod hA hB, h]

/-- The second factor of a sigma-finite product. -/
theorem sigma_right {P : Measure S} [IsProbabilityMeasure P] {η : Measure Y} [SFinite η] (h : SigmaFinite (P.prod η)) : SigmaFinite η := by
  have h1 : ∀ᵐ s ∂P, ∀ n, η (Prod.mk s ⁻¹' spanningSets (P.prod η) n) < ∞ := ae_all_iff.2 fun n => by
    have m := measurableSet_spanningSets (P.prod η) n
    have k := measure_spanningSets_lt_top (P.prod η) n
    rw [Measure.prod_apply m] at k
    exact ae_lt_top (measurable_measure_prodMk_left m) k.ne
  obtain ⟨s, hs⟩ := h1.exists
  refine ⟨⟨⟨fun n => Prod.mk s ⁻¹' spanningSets (P.prod η) n, fun _ => trivial, hs, ?_⟩⟩⟩
  rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]

end CriticalFK.P1966
