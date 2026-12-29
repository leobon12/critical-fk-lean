import CriticalFK.P1262Tight
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P1262: Le Cam's lemma. A sequence of finite families of laws, all of whose
selections converge weakly to one law, is uniformly tight. No completeness. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1262
open S08

lemma compact_of_absorb {X : Type*} [TopologicalSpace X] {C K : Set X} (hC : IsCompact C)
    (hCK : C ⊆ K) (h : ∀ V : Set X, IsOpen V → C ⊆ V → ∃ L ⊆ K, IsCompact L ∧ K ⊆ V ∪ L) :
    IsCompact K := by
  refine isCompact_of_finite_subcover fun {ι} U hU hKU => ?_
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU (hCK.trans hKU)
  obtain ⟨L, hLK, hL, hK⟩ := h (⋃ i ∈ s, U i) (isOpen_biUnion fun i _ => hU i) hs
  obtain ⟨u, hu⟩ := hL.elim_finite_subcover U hU (hLK.trans hKU)
  refine ⟨s ∪ u, fun x hx => ?_⟩
  rcases hK hx with h | h
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hx⟩
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hu h)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_right _ hi, hx⟩

lemma weak_closed {ν : ℕ → Measure VectorPath} {μ : Measure VectorPath}
    (h : S03.WeakLimit ν μ) {F : Set VectorPath} (hF : IsClosed F) :
    limsup (fun k => ν k F) atTop ≤ μ F := by
  let νs : ℕ → FiniteMeasure VectorPath := fun k => ⟨ν k, h.1 k⟩
  let μs : FiniteMeasure VectorPath := ⟨μ, h.2.1⟩
  have ht : Tendsto νs atTop (𝓝 μs) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 h.2.2
  exact FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hF

theorem lecam {A : ℕ → Set (Measure VectorPath)} (hfin : ∀ n, (A n).Finite)
    (hA : ∀ n, ∀ ν ∈ A n, IsFiniteMeasure ν) {μ : Measure VectorPath} [IsFiniteMeasure μ]
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ℕ → Measure VectorPath,
      (∀ k, ν k ∈ A (φ k)) → S03.WeakLimit ν μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ' : δ ≠ ∞) :
    ∃ K : Set VectorPath, IsCompact K ∧ ∀ᶠ n in atTop, ∀ ν ∈ A n, ν Kᶜ ≤ δ + δ := by
  obtain ⟨C, hC, hCμ⟩ := exists_compact μ (ENNReal.half_pos hδ.ne')
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hsmall : ∀ k, ∀ᶠ n in atTop, ∀ ν ∈ A n, ν (Metric.cthickening (e k) C)ᶜ ≤ δ := by
    intro k
    by_contra hcon
    have hfr : ∃ᶠ n in atTop, ∃ ν ∈ A n, δ < ν (Metric.cthickening (e k) C)ᶜ := by
      refine hcon ∘ fun h => ?_
      filter_upwards [h] with n hn ν hν
      exact not_lt.1 fun hlt => hn ⟨ν, hν, hlt⟩
    obtain ⟨φ, hφ, hν⟩ := extraction_of_frequently_atTop hfr
    choose ν hνA hνδ using hν
    have hF : IsClosed (Metric.thickening (e k) C)ᶜ := Metric.isOpen_thickening.isClosed_compl
    have h1 := weak_closed (hlim φ hφ ν hνA) hF
    have h2 : δ ≤ limsup (fun k' => ν k' (Metric.thickening (e k) C)ᶜ) atTop :=
      le_limsup_of_frequently_le (Frequently.of_forall fun k' => (hνδ k').le.trans
        (measure_mono (compl_subset_compl.2 (Metric.thickening_subset_cthickening _ _))))
    have h3 : μ (Metric.thickening (e k) C)ᶜ ≤ δ / 2 :=
      (measure_mono (compl_subset_compl.2 (Metric.self_subset_thickening (he k) C))).trans hCμ
    exact absurd ((h2.trans h1).trans h3) (not_le.2 (ENNReal.half_lt_self hδ.ne' hδ'))
  choose N hN using fun k => eventually_atTop.1 (hsmall k)
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  have hF : ∀ (n : ℕ) (ν : Measure VectorPath), ∃ F : Set VectorPath, IsCompact F ∧
      F ⊆ Metric.cthickening (e (g n)) C ∧ (ν ∈ A n → N 0 ≤ n → ν Fᶜ ≤ δ + δ) := by
    intro n ν
    by_cases hν : ν ∈ A n ∧ N 0 ≤ n
    · have := hA n ν hν.1
      obtain ⟨F, hFc, hFν⟩ := exists_compact ν hδ
      refine ⟨F ∩ Metric.cthickening (e (g n)) C, hFc.inter_right Metric.isClosed_cthickening,
        inter_subset_right, fun _ _ => ?_⟩
      rw [compl_inter]
      exact (measure_union_le _ _).trans (add_le_add hFν
        (hN (g n) n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hν.2) ν hν.1))
    · exact ⟨∅, isCompact_empty, empty_subset _, fun h1 h2 => absurd ⟨h1, h2⟩ hν⟩
  choose F hFc hFs hFν using hF
  refine ⟨C ∪ ⋃ n, ⋃ ν ∈ A n, F n ν, ?_, ?_⟩
  · refine compact_of_absorb hC subset_union_left fun V hV hCV => ?_
    obtain ⟨η, hη, hηV⟩ := hC.exists_cthickening_subset_open hV hCV
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    refine ⟨⋃ n ∈ Finset.range (max k (N k)), ⋃ ν ∈ A n, F n ν, ?_, ?_, ?_⟩
    · refine subset_union_of_subset_right (iUnion₂_subset fun n _ => ?_) _
      exact subset_iUnion (fun n => ⋃ ν ∈ A n, F n ν) n
    · exact (Finset.range _).isCompact_biUnion fun n _ => (hfin n).isCompact_biUnion fun ν _ => hFc n ν
    · refine union_subset (hCV.trans subset_union_left) (iUnion_subset fun n => ?_)
      by_cases hn : n < max k (N k)
      · exact subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun n => ⋃ ν ∈ A n, F n ν) (Finset.mem_range.2 hn)) _
      · have hn' := max_le_iff.1 (not_lt.1 hn)
        have hkg : k ≤ g n := Nat.le_findGreatest hn'.1 hn'.2
        refine subset_union_of_subset_left (iUnion₂_subset fun ν _ => (hFs n ν).trans
          ((Metric.cthickening_mono ?_ C).trans hηV)) _
        refine le_trans ?_ hk.le
        have : (k : ℝ) ≤ g n := by exact_mod_cast hkg
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn ν hν
    refine (measure_mono (compl_subset_compl.2 ?_)).trans (hFν n ν hν hn)
    exact (subset_biUnion_of_mem (u := fun ν => F n ν) hν).trans
      ((subset_iUnion (fun n => ⋃ ν ∈ A n, F n ν) n).trans subset_union_right)

end CriticalFK.P1262
