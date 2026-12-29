import CriticalFK.P25L2
import IGBlueprint.Lib.N42_1CovSplit

/-! P25, existence: the Green energy is countably additive over disjoint open sets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.LocalSets (zeroGFFTestCov_self_nonneg tendsto_zeroGFFTestCov_iUnion)
namespace CriticalFK.P25

theorem green_empty (Φ : HT) : zeroGFFTestCov ∅ Φ Φ = 0 := by
  refine le_antisymm ?_ (zeroGFFTestCov_self_nonneg isOpen_empty (empty_subset _) Φ)
  have h := green_le isOpen_empty (empty_subset _) Φ
  simpa using h

/-- Additivity along the natural numbers. -/
theorem green_hasSum_nat {D : ℕ → Set ℂ} (ho : ∀ i, IsOpen (D i)) (hH : ∀ i, D i ⊆ H)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (Φ : HT) :
    HasSum (fun i => zeroGFFTestCov (D i) Φ Φ) (zeroGFFTestCov (⋃ i, D i) Φ Φ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => zeroGFFTestCov_self_nonneg (ho i) (hH i) Φ]
  set V : ℕ → Set ℂ := fun n => ⋃ i ∈ Finset.range n, D i
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_biUnion fun i _ => ho i
  have hVH : ∀ n, V n ⊆ H := fun n => iUnion₂_subset fun i _ => hH i
  have hm : Monotone V := fun m n h => biUnion_subset_biUnion_left fun i hi =>
    Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h)
  have hU : ⋃ n, V n = ⋃ i, D i := by
    ext z
    simp only [V, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i + 1, i, Nat.lt_succ_self i, h⟩⟩
  have h1 := tendsto_zeroGFFTestCov_iUnion hVo hm hVH Φ
  rw [hU] at h1
  refine h1.congr fun n => ?_
  induction n with
  | zero => simpa [V] using green_empty Φ
  | succ n ih =>
    have e : V (n + 1) = V n ∪ D n := by
      ext z
      simp only [V, mem_iUnion, Finset.mem_range, mem_union, exists_prop, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨i, hi | rfl, h⟩
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, Or.inl hi, h⟩
        · exact ⟨n, Or.inr rfl, h⟩
    have hdis : Disjoint (V n) (D n) := disjoint_iUnion₂_left.2 fun i hi =>
      hd (Finset.mem_range.1 hi).ne
    rw [e, Finset.sum_range_succ, ← ih]
    exact IGBlueprint.Lib.N42_1CovSplit.greenCov_union (hVo n) (ho n) (hVH n) (hH n) hdis Φ Φ

/-- **Countable additivity.** -/
theorem green_hasSum {ι : Type*} [Countable ι] {D : ι → Set ℂ} (ho : ∀ i, IsOpen (D i))
    (hH : ∀ i, D i ⊆ H) (hd : Pairwise fun i j => Disjoint (D i) (D j)) (Φ : HT) :
    HasSum (fun i => zeroGFFTestCov (D i) Φ Φ) (zeroGFFTestCov (⋃ i, D i) Φ Φ) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  set E : ℕ → Set ℂ := fun n => ⋃ i, ⋃ _ : f i = n, D i
  have hE : ∀ i, E (f i) = D i := fun i => by
    ext z
    simp only [E, mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, h⟩ => hf hj ▸ h, fun h => ⟨i, rfl, h⟩⟩
  have hE0 : ∀ n ∉ range f, E n = ∅ := fun n hn => by
    ext z
    simp only [E, mem_iUnion, exists_prop, mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, -⟩; exact hn ⟨j, hj⟩
  have hU : ⋃ n, E n = ⋃ i, D i := by
    ext z
    simp only [E, mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨f i, i, rfl, h⟩⟩
  have h := green_hasSum_nat (D := E) (fun n => isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i)
    (fun n => iUnion_subset fun i => iUnion_subset fun _ => hH i) (fun m n hmn => by
      refine disjoint_left.2 fun z hz hz' => ?_
      simp only [E, mem_iUnion, exists_prop] at hz hz'
      obtain ⟨i, rfl, h1⟩ := hz
      obtain ⟨j, rfl, h2⟩ := hz'
      exact disjoint_left.1 (hd fun h => hmn (congrArg f h)) h1 h2) Φ
  rw [hU, ← hf.hasSum_iff fun n hn => by rw [hE0 n hn]; exact green_empty Φ] at h
  refine h.congr_fun fun i => ?_
  simp only [Function.comp_apply, hE]

/-- The integral of a function against a test is countably additive. -/
theorem mean_hasSum {ι : Type*} [Countable ι] {D : ι → Set ℂ} (ho : ∀ i, IsOpen (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) {f : ℂ → ℝ} (hf : IntegrableOn f (⋃ i, D i)) :
    HasSum (fun i => ∫ z in D i, f z) (∫ z in ⋃ i, D i, f z) :=
  hasSum_integral_iUnion (fun i => (ho i).measurableSet) hd hf

end CriticalFK.P25
