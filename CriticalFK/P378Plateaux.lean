import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Complex.Basic

/-! P378: the smooth plateaux of U9.4c (p. 164). -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace CriticalFK.P378

/-- A smooth function with compact support in `V` which is 1 on `K`. -/
lemma exists_plateau {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ V ∧
      ∀ z ∈ K, f z = 1 := by
  obtain ⟨W, hW, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) hW.isClosed_compl hK.isClosed
    (disjoint_left.2 fun z hz hz' => hz (hKW hz'))
  have hs : tsupport f ⊆ closure W := closure_mono fun z hz => by
    by_contra h
    exact hz (hf0 h)
  exact ⟨f, f.contMDiff.contDiff, hWc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hWV, fun z hz => hf1 hz⟩

/-- Finitely many plateaux with prescribed heights in disjoint open sets. -/
theorem plateaux (n : ℕ) (K : Fin n → Set ℂ) (V : Fin n → Set ℂ) (b : Fin n → ℝ)
    (hKV : ∀ j, IsCompact (K j) ∧ IsOpen (V j) ∧ K j ⊆ V j)
    (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    ∃ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ⋃ j, V j ∧ ∀ j z, z ∈ K j → f z = b j := by
  choose g hg hgc hgs hg1 using fun j => exists_plateau (hKV j).1 (hKV j).2.1 (hKV j).2.2
  have hsub : tsupport (fun z => ∑ j, b j * g j z) ⊆ ⋃ j, tsupport (g j) := by
    refine closure_minimal (fun z hz => ?_) (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    exact hz (Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport (f := g j) (h j), mul_zero])
  refine ⟨fun z => ∑ j, b j * g j z, ContDiff.sum fun j _ => contDiff_const.mul (hg j), ?_,
    hsub.trans (iUnion_mono hgs), fun j z hz => ?_⟩
  · exact (isCompact_iUnion fun j => hgc j).of_isClosed_subset (isClosed_tsupport _) hsub
  · change ∑ i, b i * g i z = b j
    rw [Finset.sum_eq_single j, hg1 j z hz, mul_one]
    · intro i _ hij
      rw [image_eq_zero_of_notMem_tsupport (f := g i), mul_zero]
      exact fun h => disjoint_left.1 (hV i j hij) (hgs i h) ((hKV j).2.2 hz)
    · simp

end CriticalFK.P378
