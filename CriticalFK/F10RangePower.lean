import CriticalFK.F10RangeDecomposition
import CriticalFK.F10HalfConcentration
import CriticalFK.F10CutoffEstimates

/-! The uniform endpoint estimate with a lower bound on the full range. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem raw_pointMass_range_power (p : ℝ) (hp : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 256 ≤ s₀ ∧
      ∀ s n : ℕ, s₀ ≤ s → s ≤ 4 * n → 4 * n ≤ 3 * s →
      ∀ (y : ℤ) (B : ℝ), 1 ≤ B →
        wordMass rawWeight n (fun v => partialSum v n = y ∧ B * chunkScale s / 2 < oscillation v) ≤
          ENNReal.ofReal (C * (chunkScale s)⁻¹ * B ^ (-p)) := by
  obtain ⟨A, hA, hmgf⟩ := truncated_mgf_logarithmic
  obtain ⟨T, hT, htail⟩ := rawWeight_tail_supremum
  obtain ⟨D, hD, s₀, hs₀, hdensity⟩ := raw_pointMass_chunkScale_sixteen
  let a : ℝ := (p + 2) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hpa : p < 2 * a := by dsimp [a]; linarith
  have hgap : 0 < 2 * a - p := by linarith
  let d : ℝ := 1 / (4 * Real.pi ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨J, hJ, hexp⟩ := range_cutoff_exponential_bound ha ha1 hp hA.le hd
  let L : ℝ := 4 * T * (5 + 2 / (2 * a - p))
  have hL : 0 < L := by dsimp [L]; positivity
  let C : ℝ := 2 * L / Real.pi ^ 2 + 4 * D * J
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, s₀, hs₀, ?_⟩
  intro s n hs hsn hns y B hB
  have hs256 : 256 ≤ s := hs₀.trans hs
  have hsr : (8 : ℝ) ≤ s := by exact_mod_cast (show 8 ≤ s by omega)
  have hnnon : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnle : (n : ℝ) ≤ s := by exact_mod_cast (show n ≤ s by omega)
  have hsp : (0 : ℝ) < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hscale : 0 < chunkScale s := by dsimp [chunkScale]; positivity
  have hBp : 0 < B := by linarith
  let N := ⌊(s : ℝ) * Real.log s * B ^ a⌋₊
  obtain ⟨hN1, hNlo, hNhi, hNlog⟩ := range_cutoff_geometry hsr hB ha ha1.le
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let K : ℝ := A * Real.log ((N : ℝ) + 2) / N
  have hK : 0 ≤ K := by
    have hh : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    dsimp [K]; positivity
  let H : ℝ := d * (s : ℝ) * Real.log s * B
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hheight : 4 * H = B * chunkScale s / 2 := by dsimp [H, d, chunkScale]; ring
  obtain ⟨hleft, hright⟩ := half_counts_typical (show 16 ≤ s by omega) hsn
  have hsum : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hcut := raw_pointMass_range_cutoff hN1 hK
    (fun θ hθ => hmgf N hN1 θ hθ) (n / 2) (n - n / 2) y hH
    (ENNReal.ofReal (D * (chunkScale s)⁻¹))
    (ENNReal.ofReal (T * (Real.log ((N : ℝ) + 2) + 1) / (N : ℝ) ^ 2))
    (hdensity s (n / 2) hs hleft) (hdensity s (n - n / 2) hs hright)
    (htail N hN1)
  rw [hsum, hheight] at hcut
  have hb := range_cutoff_tail_bound hsr hnnon hnle hB ha ha1.le hpa hT.le
  have he := hexp s n B hsr hnnon hnle hB
  have hbig : (n : ℝ≥0∞) * ENNReal.ofReal
      (T * (Real.log ((N : ℝ) + 2) + 1) / (N : ℝ) ^ 2) ≤
      ENNReal.ofReal (L / ((s : ℝ) * Real.log s) * B ^ (-p)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnnon]
    exact ENNReal.ofReal_le_ofReal hb
  have hsmall : 4 * ENNReal.ofReal (D * (chunkScale s)⁻¹) *
      ENNReal.ofReal (Real.exp ((n : ℝ) * K - H / N)) ≤
      ENNReal.ofReal (4 * D * J * (chunkScale s)⁻¹ * B ^ (-p)) := by
    calc
      _ ≤ 4 * ENNReal.ofReal (D * (chunkScale s)⁻¹) * ENNReal.ofReal (J * B ^ (-p)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal he)
      _ = _ := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hconv : L / ((s : ℝ) * Real.log s) = (2 * L / Real.pi ^ 2) * (chunkScale s)⁻¹ := by
    dsimp [chunkScale]
    field_simp
  calc
    _ ≤ _ := hcut
    _ ≤ ENNReal.ofReal (L / ((s : ℝ) * Real.log s) * B ^ (-p)) +
        ENNReal.ofReal (4 * D * J * (chunkScale s)⁻¹ * B ^ (-p)) := add_le_add hbig hsmall
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hconv]
      congr 1
      dsimp [C]
      ring

end CriticalFK.F10
