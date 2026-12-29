import CriticalFK.P2021

/-! P2021. How the users of `TargetsKnown` get its new hypothesis near a typical scale: `fits_of_cells`, from the clauses of `P1925.CellsFixed`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2021
open I01 P1925
open P1893 (Draft Loose codeAt)
open P1302 (callers)
open P1751 (rimLen)

/-- A long cell contains the place of a slot. -/
theorem slot_between {P d u v : ℝ} (hP : 0 < P) (hd : 1 / P ≤ d) (hu : 0 ≤ u) (h : u + 3 * d < v) :
    ∃ w : ℕ, u + d < (w : ℝ) / P ∧ (w : ℝ) / P < v - d := by
  have h0 : 0 < 1 / P := by positivity
  refine ⟨⌊(u + d) * P⌋₊ + 1, ?_, ?_⟩
  · rw [lt_div_iff₀ hP]; push_cast; exact Nat.lt_floor_add_one _
  · have h1 : (⌊(u + d) * P⌋₊ : ℝ) ≤ (u + d) * P := Nat.floor_le (mul_nonneg (by linarith) hP.le)
    have h2 : ((⌊(u + d) * P⌋₊ + 1 : ℕ) : ℝ) / P ≤ u + d + 1 / P := by
      rw [div_le_iff₀ hP, add_mul _ (1 / P), one_div_mul_cancel hP.ne', Nat.cast_add, Nat.cast_one]; linarith
    linarith

/-- **The new hypothesis from the cells of a chart**, if the tolerance d is small against the cells. -/
theorem fits_of_cells {c : FiniteChartCode} {x : PalmSample} {P d : ℝ} (hP : 0 < P) (hd : 1 / P ≤ d) {n : S12.Address → ℕ}
    {e : S12.Address → ℕ → ℝ} {E : S12.Address → Set ℕ} (h0 : ∀ b, e b 0 = 0) 
    (hlong : ∀ a, Loose c x a → ∀ i < n (poolBirth x a), e (poolBirth x a) i + 3 * d < e (poolBirth x a) (i + 1))
    (hrim : ∀ a, Loose c x a → |(rimLen x (poolBirth x a) : ℝ) / P - e (poolBirth x a) (n (poolBirth x a))| ≤ d)
    (hmay : ∀ a ∈ callers c, ∀ v < rimLen x (poolBirth x a), ∀ i < n (poolBirth x a), e (poolBirth x a) i + d < (v : ℝ) / P →
        (v : ℝ) / P < e (poolBirth x a) (i + 1) - d → (May x (poolBirth x a) a v ↔ i ∈ E a))
    (hcell : ∀ a, Loose c x a → ∃ i < n (poolBirth x a), i ∈ E a) : ∃ τ, Fits c x τ := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have key : ∀ a, Loose c x a → ∃ v, May x (poolBirth x a) a v := by
    intro a ha
    obtain ⟨i, hi, hE⟩ := hcell a ha
    have hl := hlong a ha
    generalize hb : poolBirth x a = b at hi hl
    have up : ∀ j ≤ n b, ∀ i ≤ j, e b i ≤ e b j := by
      intro j hj i hij
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => have := hl j (by omega); linarith [ih (by omega)]
    obtain ⟨w, h1, h2⟩ := slot_between hP hd ((h0 b).symm.le.trans (up i hi.le 0 (Nat.zero_le _))) (hl i hi)
    have h3 := hrim a ha
    have h4 := hmay a ha.1 w
    rw [hb] at h3 h4
    refine ⟨w, (h4 ?_ i hi h1 h2).2 hE⟩
    have h5 := (abs_le.1 h3).1
    have h6 := up (n b) le_rfl (i + 1) hi
    have h7 : (w : ℝ) / P < (rimLen x b : ℝ) / P := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 h7
  choose! τ hτ using key
  exact ⟨τ, hτ⟩

end CriticalFK.P2021
#print axioms CriticalFK.P2021.fits_of_cells
