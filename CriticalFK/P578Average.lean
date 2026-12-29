import CriticalFK.P578InnerBox

/-! Average over the sources in the allowed interval. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem sources_average {e : PassageCase} {r P : ℝ} {R : PassageRecord} {y d₀ d₁ : ℤ} {l : ℕ}
    (hw : 0 < (sourceWidth e : ℝ)) (hj : 0 < (jump e : ℝ)) (hP : 0 < P) (hl0 : l ≠ 0)
    (hl2 : (l : ℝ) ≤ 4 * jump e * P)
    (hy1 : (sourceWidth e : ℝ) * P ≤ y) (hy2 : (y : ℝ) + sourceWidth e * P + 1 ≤ l)
    (T : ℝ≥0∞) (hone : ∀ s : ℕ, |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P → s ≤ l →
      T ≤ ∫⁻ D, ∫⁻ x, coinTape D {c | InnerSeen e r P R y d₀ d₁ ⟨l,D⟩ s (x+1) c}
        ∂uniformBelow (l-1) ∂S03.criticalDisk l) :
    ENNReal.ofReal (sourceWidth e / (4 * jump e)) * T ≤
      ∫⁻ D, innerProb e r P R y d₀ d₁ ⟨l,D⟩ ∂S03.criticalDisk l := by
  have hwP : 0 < (sourceWidth e : ℝ) * P := by positivity
  have hswap : ∫⁻ D, innerProb e r P R y d₀ d₁ ⟨l,D⟩ ∂S03.criticalDisk l =
      (l : ℝ≥0∞)⁻¹ * ∑ s ∈ Finset.range l, ∫⁻ D, ∫⁻ x,
        coinTape D {c | InnerSeen e r P R y d₀ d₁ ⟨l,D⟩ s (x+1) c}
          ∂uniformBelow (l-1) ∂S03.criticalDisk l := by
    unfold innerProb
    simp only [uniformBelow_eq hl0, lintegral_uniform, Finset.card_range]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hl0)),
      lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
  rw [hswap]
  set m := ⌊(sourceWidth e : ℝ) * P⌋₊ with hm
  have hm1 : (m : ℝ) ≤ sourceWidth e * P := Nat.floor_le hwP.le
  have hm2 : (sourceWidth e : ℝ) * P < m + 1 := Nat.lt_floor_add_one _
  have hy0 : 0 ≤ y := by
    have : (0 : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hyN : ((y.toNat : ℕ) : ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hy0
  have hsub : Finset.Icc y.toNat (y.toNat + m) ⊆ Finset.range l := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    have : (s : ℝ) ≤ y.toNat + m := by exact_mod_cast hs.2
    have : (s : ℝ) < l := by linarith
    exact_mod_cast this
  calc _ ≤ (l : ℝ≥0∞)⁻¹ * ∑ s ∈ Finset.Icc y.toNat (y.toNat + m), T := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        gcongr
        rw [Nat.card_Icc, show y.toNat + m + 1 - y.toNat = m + 1 by omega]
        have hlR : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl0
        have e1 : (l : ℝ≥0∞)⁻¹ * ((m+1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((l : ℝ)⁻¹ * (m+1 : ℕ)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hlR,
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [e1]
        apply ENNReal.ofReal_le_ofReal
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hlR]
        push_cast
        calc (sourceWidth e : ℝ) * l ≤ sourceWidth e * (4 * jump e * P) := by gcongr
          _ = (sourceWidth e * P) * (4 * jump e) := by ring
          _ ≤ _ := by gcongr
    _ ≤ _ := by
        gcongr
        refine (Finset.sum_le_sum fun s hs => ?_).trans (Finset.sum_le_sum_of_subset hsub)
        rw [Finset.mem_Icc] at hs
        have a1 : (y : ℝ) ≤ s := by rw [← hyN]; exact_mod_cast hs.1
        have a2 : (s : ℝ) ≤ y + m := by rw [← hyN]; exact_mod_cast hs.2
        refine hone s ?_ ?_
        · push_cast; rw [abs_le]; constructor <;> linarith
        · have := Finset.mem_range.1 (hsub (Finset.mem_Icc.2 hs)); omega

end CriticalFK.P578
