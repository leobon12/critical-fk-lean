import CriticalFK.P935Glue

/-! P935 (2): countably many couplings above one space are put into one kernel. Only the law of every single pair matters, so one uniform
variable drives all of them. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P935

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]

/-- One coupling as a Markov kernel; where the coupling has no mass the kernel gives `x₀`. -/
theorem one_kernel (B : Measure Y) [SigmaFinite B] (P : Measure (Y × X)) [IsFiniteMeasure P] (h : P.map Prod.fst ≤ B) (x₀ : X)
    {N : Set X} (hN : MeasurableSet N) (h0 : x₀ ∈ N) (hP : P (Prod.snd ⁻¹' N) = 0) :
    ∃ k : Kernel Y X, IsMarkovKernel k ∧ ∀ A, MeasurableSet A → (B ⊗ₘ k) (A ∩ Prod.snd ⁻¹' Nᶜ) = P A := by
  have hr : (P.fst).rnDeriv B ≤ᵐ[B] 1 := Measure.rnDeriv_le_one_of_le h
  let g : Y → ℝ≥0∞ := fun y => min 1 ((P.fst).rnDeriv B y)
  have hg : Measurable g := measurable_const.min (Measure.measurable_rnDeriv _ _)
  have hg1 : ∀ y, g y ≤ 1 := fun y => min_le_left _ _
  have e : B.withDensity g = P.fst := by
    rw [← Measure.withDensity_rnDeriv_eq P.fst B (Measure.absolutelyContinuous_of_le h)]
    refine withDensity_congr_ae ?_
    filter_upwards [hr] with y hy
    exact min_eq_right hy
  let k : Kernel Y X := ⟨fun y => g y • P.condKernel y + (1 - g y) • Measure.dirac x₀, by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (hg.mul (Kernel.measurable_coe _ hA)).add ((measurable_const.sub hg).mul_const _)⟩
  have hk : ∀ y A, k y A = g y * P.condKernel y A + (1 - g y) * Measure.dirac x₀ A := fun y A => by
    show (g y • P.condKernel y + (1 - g y) • Measure.dirac x₀) A = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]; rfl
  have hkm : IsMarkovKernel k := ⟨fun y => ⟨by rw [hk, measure_univ, measure_univ, mul_one, mul_one, add_tsub_cancel_of_le (hg1 y)]⟩⟩
  refine ⟨k, hkm, fun A hA => ?_⟩
  have hA' : MeasurableSet (A ∩ Prod.snd ⁻¹' Nᶜ) := hA.inter (measurable_snd hN.compl)
  have h1 : P A = P (A ∩ Prod.snd ⁻¹' Nᶜ) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (fun p hp => ?_ : A ⊆ (A ∩ Prod.snd ⁻¹' Nᶜ) ∪ Prod.snd ⁻¹' N)).trans ((measure_union_le _ _).trans (by rw [hP, add_zero]))
    by_cases hq : p.2 ∈ N
    · exact Or.inr hq
    · exact Or.inl ⟨hp, hq⟩
  rw [h1]
  conv_rhs => rw [← P.disintegrate P.condKernel]
  rw [Measure.compProd_apply hA', Measure.compProd_apply hA', ← e,
    lintegral_withDensity_eq_lintegral_mul _ hg (Kernel.measurable_kernel_prodMk_left hA')]
  refine lintegral_congr fun y => ?_
  have h2 : Measure.dirac x₀ (Prod.mk y ⁻¹' (A ∩ Prod.snd ⁻¹' Nᶜ)) = 0 := by
    rw [Measure.dirac_apply' _ (measurable_prodMk_left hA')]
    exact indicator_of_notMem (fun hx => hx.2 h0) _
  rw [hk, h2, mul_zero, add_zero]; rfl

/-- **All couplings on one space.** -/
theorem all_kernels (B : Measure Y) [SigmaFinite B] (P : ℕ → Measure (Y × X)) [∀ j, IsFiniteMeasure (P j)] (h : ∀ j, (P j).map Prod.fst ≤ B)
    (x₀ : X) {N : Set X} (hN : MeasurableSet N) (h0 : x₀ ∈ N) (hP : ∀ j, P j (Prod.snd ⁻¹' N) = 0) :
    ∃ κ : Kernel Y (ℕ → X), IsMarkovKernel κ ∧
      ∀ j, ((B ⊗ₘ κ).restrict {ω | ω.2 j ∉ N}).map (fun ω => (ω.1, ω.2 j)) = P j := by
  choose k hk hkP using fun j => one_kernel B (P j) (h j) x₀ hN h0 (hP j)
  choose f hf hfk using fun j => (k j).exists_measurable_map_eq_unitInterval
  have hF : Measurable fun p : Y × unitInterval => fun j => f j p.1 p.2 := measurable_pi_iff.2 fun j => hf j
  let κ : Kernel Y (ℕ → X) := (Kernel.id ×ₖ Kernel.const Y (volume : Measure unitInterval)).map fun p j => f j p.1 p.2
  have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hF
  have e : ∀ j y, (κ y).map (fun x => x j) = k j y := fun j y => by
    show (((Kernel.id ×ₖ Kernel.const Y (volume : Measure unitInterval)).map fun p j => f j p.1 p.2) y).map _ = _
    rw [Kernel.map_apply _ hF, Measure.map_map (measurable_pi_apply j) hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map ((measurable_pi_apply j).comp hF) measurable_prodMk_left, ← hfk j y]
    rfl
  refine ⟨κ, hκ, fun j => Measure.ext fun A hA => ?_⟩
  have m1 : Measurable fun ω : Y × (ℕ → X) => (ω.1, ω.2 j) := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have m2 : MeasurableSet (A ∩ Prod.snd ⁻¹' Nᶜ) := hA.inter (measurable_snd hN.compl)
  rw [Measure.map_apply m1 hA, Measure.restrict_apply (m1 hA), ← hkP j A hA, Measure.compProd_apply m2]
  have : (fun ω : Y × (ℕ → X) => (ω.1, ω.2 j)) ⁻¹' A ∩ {ω | ω.2 j ∉ N} = (fun ω => (ω.1, ω.2 j)) ⁻¹' (A ∩ Prod.snd ⁻¹' Nᶜ) := rfl
  rw [this, Measure.compProd_apply (m1 m2)]
  refine lintegral_congr fun y => ?_
  rw [← e j y, Measure.map_apply (measurable_pi_apply j) (measurable_prodMk_left m2)]
  rfl

end CriticalFK.P935
