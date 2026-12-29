import CriticalFK.P420PairBins

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P420

def PairFits {n : ℕ} (y : Fin 2 → ℤ) (k : Fin 2 → ℕ)
    (v : Fin n → Fin 2 × ℤ) : Prop :=
  ∀ a, P419.Fits n (y a) (k a) (S22.shellCoordinate v a 1)

theorem raw_pair_bins (n : ℕ) (y : Fin 2 → ℤ) (k : Fin 2 → ℕ) :
    S21.rawIntegral n (fun v => if PairFits y k v then 1 else 0) =
      pairChunkMass n y k := by
  let E (m : ℕ) : Set (Fin n → S08.RawMove) :=
    {x | (P419.sideSet (fun t => (S22.shellEncoding x t).1) 0).card = m ∧
      PairFits y k (S22.shellEncoding x)}
  have hcount (x : Fin n → S08.RawMove) :
      (P419.sideSet (fun t => (S22.shellEncoding x t).1) 0).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have heq : {x : Fin n → S08.RawMove | PairFits y k (S22.shellEncoding x)} =
      ⋃ m ∈ Finset.range (n+1), E m := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨_, Finset.mem_range.mpr (by have := hcount x; omega), rfl, hx⟩
    · rintro ⟨m, hm, he, hx⟩
      exact hx
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n+1))) E := by
    intro m hm l hl hml
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, _⟩ ⟨hy, _⟩
    exact hml (hx.symm.trans hy)
  calc
    _ = S08.rawWordLaw S03.cStar S03.f S03.gTilde n
        {x | PairFits y k (S22.shellEncoding x)} := by
      rw [← P419.wordLaw_lintegral, ← lintegral_indicator_one (.of_discrete)]
      apply lintegral_congr
      intro x
      simp [Set.indicator_apply]
    _ = ∑ m ∈ Finset.range (n+1),
        S08.rawWordLaw S03.cStar S03.f S03.gTilde n (E m) := by
      rw [heq, measure_biUnion_finset hd (fun _ _ => .of_discrete)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      exact P419.RawAllocationIdentification_of n m (by have := Finset.mem_range.mp hm; omega) y k

theorem pair_bins_envelope (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ y k,
      S21.rawIntegral n (fun v => if PairFits y k v then 1 else 0) ≤
        ∏ a : Fin 2, ENNReal.ofReal
          (C*(F10.chunkScale n)⁻¹*((2 : ℝ)^k a)^(-1-β)) := by
  obtain ⟨D, hD, hd⟩ := pairChunkMass_bound β hβ hβ1
  let C := max 1 D
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, le_max_left _ _, fun n hn y k => ?_⟩
  rw [raw_pair_bins]
  refine (hd n hn y k).trans ?_
  have hp : 0 ≤ (F10.chunkScale n)⁻¹ := by
    apply inv_nonneg.mpr
    exact (P421.scale_pos (by exact_mod_cast (show 1 < n by omega))).le
  have hD2 : D ≤ C^2 := by
    have h1 := le_max_left (1 : ℝ) D
    have h2 := le_max_right (1 : ℝ) D
    change 1 ≤ C at h1
    change D ≤ C at h2
    nlinarith
  calc
    _ ≤ ENNReal.ofReal (C^2*(F10.chunkScale n)⁻¹^2)*binPower β k := by
      gcongr
    _ = _ := by
      simp only [Fin.prod_univ_two, binPower]
      rw [← mul_pow]
      have hcs : 0 ≤ C*(F10.chunkScale n)⁻¹ := mul_nonneg hC.le hp
      rw [pow_two, ENNReal.ofReal_mul hcs, ENNReal.ofReal_mul hcs,
        ENNReal.ofReal_mul hcs]
      ring

end CriticalFK.P420
