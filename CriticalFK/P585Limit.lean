import CriticalFK.P585Entropy

/-! P585: arithmetic of the constants and errors of p.210. -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal
namespace CriticalFK.P585

/-- Number of codes times the largest mass. -/
theorem count_mul {ι : Type*} (S : Finset ι) (m : ι → ℝ≥0∞) {x y : ℝ}
    (hS : (S.card : ℝ) ≤ Real.exp x) (hm : ∀ c ∈ S, m c ≤ ENNReal.ofReal (Real.exp y)) :
    ∑ c ∈ S, m c ≤ ENNReal.ofReal (Real.exp (x + y)) := by
  calc ∑ c ∈ S, m c ≤ S.card • ENNReal.ofReal (Real.exp y) := Finset.sum_le_card_nsmul _ _ _ hm
    _ = ENNReal.ofReal S.card * ENNReal.ofReal (Real.exp y) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hS) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- The error of (11.9) per unit of `N`. -/
def covErr (C g : ℝ) (N K : ℕ) (η : ℝ) : ℝ := C * (g * K / N + 1 / K + η + 1 / N)

theorem covErr_uniform {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) {N K : ℕ → ℕ} {η : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop)
    (hKN : Tendsto (fun n => g * K n / N n) atTop (𝓝 0)) (hη : S21.UniformError η) :
    S21.UniformError fun n => covErr C g (N n) (K n) (η n) := by
  refine ⟨fun n => ?_, ?_⟩
  · have := hη.1 n
    unfold covErr; positivity
  · have h1 : Tendsto (fun n => 1 / (K n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hK)
    have h2 : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa [covErr] using (((hKN.add h1).add hη.2).add h2).const_mul C

/-- The error of (11.9) is `o(N)` when at most `ηN/(gK)` probes fail. -/
theorem covErr_le {C g η : ℝ} {N K k : ℕ} (hC : 0 ≤ C) (hg : 0 < g) (hN : 0 < N) (hK : 0 < K)
    (hk : (k : ℝ) ≤ η * N / (g * K)) :
    C * (g * K + N / K + k * (g * K) + 1) ≤ covErr C g N K η * N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : (k : ℝ) * (g * K) ≤ η * N := (le_div_iff₀ (by positivity)).1 hk
  have h2 : covErr C g N K η * N = C * (g * K + N / K + η * N + 1) := by
    unfold covErr; field_simp
  rw [h2]
  gcongr

/-- `R` large makes `C/R`, `C/log R` small. -/
theorem large_ratio (C₁ C₂ C₃ ε : ℝ) (hε : 0 < ε) : ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    C₁ * (R:ℝ)⁻¹ ≤ ε ∧ C₂ / R ≤ ε ∧ C₃ / Real.log R ≤ ε := by
  have hR : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun R : ℕ => C₁ * (R:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hR).const_mul C₁
  have h2 : Tendsto (fun R : ℕ => C₂ / (R:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have h3 : Tendsto (fun R : ℕ => C₃ / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hR)
  obtain ⟨R₀, h⟩ := eventually_atTop.1 ((h1.eventually (ge_mem_nhds hε)).and
    ((h2.eventually (ge_mem_nhds hε)).and (h3.eventually (ge_mem_nhds hε))))
  exact ⟨max 64 R₀, le_max_left _ _, fun R hR => h R ((le_max_right _ _).trans hR)⟩

/-- The final exponent. `V = log R · v`; the hypotheses are in the order: entropy, integrated
cost, total count minus cost, smallness of the constants, errors. -/
theorem exponent {N V v L M cost Cabs C Cs Rinv s μ tol ε' X₁ X₂ Q E a₀ a₁ a₂ a₃ a₄ ab m : ℝ}
    (hN : 0 ≤ N) (hV0 : 0 ≤ V) (hL : 0 < L) (hV : V = L * v)
    (hgain : V - cost ≤ -(1/2) * M + X₁ + 1/4 * X₂ + 3/2 * μ * V + 3/2 * (ab + s * V) + E)
    (hX₁ : X₁ = Cabs * N + Q + a₂ * N) (hX₂ : X₂ = m + a₂ * N)
    (hab : ab ≤ a₃ * N) (hE : E ≤ a₄ * N) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (hμ : 3/2 * μ ≤ ε'/8) (htol : C * tol ≤ ε'/8) (hRi : C * Rinv ≤ ε'/8)
    (hs : s ≤ ε'/12) (hC : (Cs + 3) / L ≤ ε'/8) (hε : 0 ≤ ε') :
    (V + 3 * v + a₁ * (N + V)) + (-cost + 2 * N + C * (tol + Rinv) * (N + V) + Cs * V / L +
        a₀ * (N + V)) ≤
      ((Cabs + 2) * N + Q + 1/4 * m - 1/2 * M) + ε' * (N + V) +
        (a₀ + a₁ + 5/4 * a₂ + 3/2 * a₃ + a₄) * (N + V) := by
  have hNV : N ≤ N + V := by linarith
  have hVN : V ≤ N + V := by linarith
  have hT : 0 ≤ N + V := by linarith
  have e1 : 3 * v + Cs * V / L = (Cs + 3) / L * V := by rw [hV]; field_simp; ring
  have b1 := mul_le_mul_of_nonneg_right hC hV0
  have b2 := mul_le_mul_of_nonneg_right hμ hV0
  have b3 := mul_le_mul_of_nonneg_right hs hV0
  have b4 := mul_le_mul_of_nonneg_right htol hT
  have b5 := mul_le_mul_of_nonneg_right hRi hT
  have b6 := mul_le_mul_of_nonneg_left hNV h2
  have b7 := mul_le_mul_of_nonneg_left hNV h3
  have b8 := mul_le_mul_of_nonneg_left hNV h4
  have b9 := mul_le_mul_of_nonneg_left hVN hε
  have b0 := mul_nonneg hε hT
  subst hX₁ hX₂
  linarith

end CriticalFK.P585
