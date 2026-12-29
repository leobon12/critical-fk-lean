import CriticalFK.P1401Cond
import CriticalFK.P395Lift

/-! P1401: the conditional cost of a uniform mixture over levels is the mean of the costs; a sum
over an interval of levels splits into spaced lists. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped Classical ENNReal
namespace CriticalFK.P1401

section
variable {A A' B : Type*} [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B]
  [Countable A] [DiscreteMeasurableSpace A] [Countable A'] [DiscreteMeasurableSpace A']
  [Countable B] [DiscreteMeasurableSpace B]

theorem push_kernel (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] (f : A → A')
    (K' : Kernel A' B) [IsSFiniteKernel K'] (hK : ∀ a, K a = K' (f a)) :
    (μ ⊗ₘ K).map (Prod.map f id) = μ.map f ⊗ₘ K' := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.compProd_apply .of_discrete,
    Measure.compProd_apply hs, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun a => ?_
  rw [hK]; rfl

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [DiscreteMeasurableSpace Z]

theorem mixture (Λ : Measure Z) [IsProbabilityMeasure Λ] (L : Finset ℤ) (hL : L.Nonempty)
    (X : ℤ → Z → A) (Y : ℤ → Z → B) (K : Kernel A B) [IsMarkovKernel K] :
    klDiv (((S20.uniformOn L).prod Λ).map fun w => ((w.1, X w.1 w.2), Y w.1 w.2))
      ((((S20.uniformOn L).prod Λ).map fun w => (w.1, X w.1 w.2)) ⊗ₘ
        K.comap Prod.snd measurable_snd) ≤
      (∑ i ∈ L, klDiv (Λ.map fun z => (X i z, Y i z)) (Λ.map (X i) ⊗ₘ K)) / (L.card : ℝ≥0∞) := by
  have hρ := P395.uniformOn_prob hL
  set ρ := S20.uniformOn L with hρd
  have hm : ∀ {D : Type _} [MeasurableSpace D] (f : Z → D), IsProbabilityMeasure (Λ.map f) :=
    fun f => P397.map_probability (measurable_of_countable _).aemeasurable
  let κ : Kernel ℤ (A × B) := ⟨fun i => Λ.map fun z => (X i z, Y i z), measurable_of_countable _⟩
  let η : Kernel ℤ (A × B) := ⟨fun i => Λ.map (X i) ⊗ₘ K, measurable_of_countable _⟩
  have i1 : IsMarkovKernel κ := ⟨fun i => hm _⟩
  have i2 : IsMarkovKernel η := ⟨fun i => by
    have := P397.map_probability (μ := Λ) (measurable_of_countable (X i)).aemeasurable
    change IsProbabilityMeasure (Λ.map (X i) ⊗ₘ K); infer_instance⟩
  let g : ℤ × (A × B) → (ℤ × A) × B := fun w => ((w.1,w.2.1),w.2.2)
  have e1 : (ρ ⊗ₘ κ).map g = (ρ.prod Λ).map fun w => ((w.1, X w.1 w.2), Y w.1 w.2) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (measurable_of_countable _) hs, Measure.compProd_apply .of_discrete,
      Measure.map_apply (measurable_of_countable _) hs, Measure.prod_apply .of_discrete]
    refine lintegral_congr fun i => ?_
    change (Λ.map fun z => (X i z, Y i z)) _ = _
    rw [Measure.map_apply (measurable_of_countable _) .of_discrete]
    rfl
  have e2 : (ρ ⊗ₘ η).map g = ((ρ.prod Λ).map fun w => (w.1, X w.1 w.2)) ⊗ₘ
      K.comap Prod.snd measurable_snd := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (measurable_of_countable _) hs, Measure.compProd_apply .of_discrete,
      Measure.compProd_apply hs, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      lintegral_prod _ (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun i => ?_
    change (Λ.map (X i) ⊗ₘ K) _ = _
    rw [Measure.compProd_apply .of_discrete, lintegral_map (measurable_of_countable _)
      (measurable_of_countable _)]
    rfl
  have h := klDiv_map_le (ρ ⊗ₘ κ) (ρ ⊗ₘ η) (g := g) (measurable_of_countable _)
  rw [e1, e2, P395.klDiv_compProd_right] at h
  refine h.trans (le_of_eq ?_)
  rw [hρd]
  unfold S20.uniformOn
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_dirac]
  rfl

end

/-- One sorted class. -/
lemma sorted_sum (S : Finset ℤ) (m : ℕ) (D : ℤ → ℝ≥0∞) (H : ℝ≥0∞)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j)
    (h : ∀ (n : ℕ) (φ : ℕ → ℤ), (∀ j < n, φ j ∈ S) → (∀ i j, i < j → j < n → φ j + m ≤ φ i) →
      ∑ j ∈ Finset.range n, D (φ j) ≤ H) : ∑ i ∈ S, D i ≤ H := by
  let f := S.orderIsoOfFin rfl
  let φ : ℕ → ℤ := fun j => if hj : j < S.card then (f (Fin.rev ⟨j,hj⟩) : ℤ) else 0
  have hφ : ∀ j (hj : j < S.card), φ j = f (Fin.rev ⟨j,hj⟩) := fun j hj => dite_eq_left hj
  have h1 := h S.card φ (fun j hj => by rw [hφ j hj]; exact (f _).2) fun i j hij hj => by
    rw [hφ j hj, hφ i (hij.trans hj)]
    refine hS _ (f _).2 _ (f _).2 ?_
    rw [Subtype.coe_lt_coe, f.lt_iff_lt, Fin.rev_lt_rev]
    exact hij
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.sum_range, ← Finset.sum_coe_sort S, ← (Fin.revPerm.trans f.toEquiv).sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [hφ j.1 j.2]; rfl

/-- Residue classes. -/
theorem spaced_sum (L : Finset ℤ) (m : ℕ) (hm : 0 < m) (D : ℤ → ℝ≥0∞) (H : ℝ≥0∞)
    (h : ∀ (n : ℕ) (φ : ℕ → ℤ), (∀ j < n, φ j ∈ L) → (∀ i j, i < j → j < n → φ j + m ≤ φ i) →
      ∑ j ∈ Finset.range n, D (φ j) ≤ H) : ∑ i ∈ L, D i ≤ m * H := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have h1 : ∑ i ∈ L, D i = ∑ ρ ∈ Finset.range m, ∑ i ∈ L.filter fun i => (i % (m:ℤ)).toNat = ρ, D i := by
    refine (Finset.sum_fiberwise_of_maps_to (fun i _ => ?_) _).symm
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos i hm'
    have := Int.emod_nonneg i hm'.ne'
    omega
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ H fun ρ _ => ?_).trans (by simp)
  refine sorted_sum _ m D H (fun i hi j hj hij => ?_) fun n φ h1 h2 =>
    h n φ (fun j hj => (Finset.mem_filter.1 (h1 j hj)).1) h2
  have a1 := (Finset.mem_filter.1 hi).2
  have a2 := (Finset.mem_filter.1 hj).2
  have a3 := Int.emod_nonneg i hm'.ne'
  have a4 := Int.emod_nonneg j hm'.ne'
  have a5 : i % m = j % m := by omega
  have a6 : (m:ℤ) ∣ j - i := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 a5.symm)
  have := Int.le_of_dvd (by omega) a6
  omega

end CriticalFK.P1401
