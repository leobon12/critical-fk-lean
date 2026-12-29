import CriticalFK.P583Limit

/-! P584: the error sequence of the deterministic gain is `o(1)` (p.210). -/
noncomputable section
open Filter Topology
namespace CriticalFK.P584

/-- All losses per unit of `N`: `L = gK` is the logarithmic stride. -/
def gainErr (d : ℕ) (b g : ℝ) (N K : ℕ) : ℝ :=
  2 * (d * (b / Real.sqrt (g * K) + g * K / N)) +
    (2 * (Real.log 4 + 2 * g) + 995 * g) * P583.labelErr d b g N K + 3/2 * g / N

theorem gainErr_uniform (d : ℕ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) {N K : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n => g * K n / N n) atTop (𝓝 0)) :
    S21.UniformError fun n => gainErr d b g (N n) (K n) := by
  have hx := P583.labelErr_uniform d hb hg hN hK
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨fun n => ?_, ?_⟩
  · have := hx.1 n
    unfold gainErr
    positivity
  · have h1 : Tendsto (fun n => b / Real.sqrt (g * (K n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hK).const_mul_atTop hg))
    have h2 : Tendsto (fun n => 3/2 * g / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    have h3 := ((((h1.add hs).const_mul (d:ℝ)).const_mul 2).add
      (hx.2.const_mul (2 * (Real.log 4 + 2 * g) + 995 * g))).add h2
    simpa [gainErr] using h3

/-- The losses of `choice_gain` are at most `2N + gainErr N`. -/
theorem losses_le {d N K J p m : ℕ} {b g : ℝ} (hb : 0 < b) (hb1 : b ≤ 4/3) (hg : 1 ≤ g) (hN : 0 < N)
    (hK : 0 < K) (hJ : J = ⌊b * N / g⌋₊) (hp : p ≤ J / K + 1) (hm : m ≤ p * d) :
    m * (2 * (Real.sqrt (g * K) + Real.log 4 + 2 * g)) + g * (995 * ((d + m : ℕ) : ℝ)) +
      3/2 * (g * (J+1)) ≤ 2 * N + gainErr d b g N K * N := by
  have hg0 : 0 < g := by linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hL : 1 ≤ g * K := by nlinarith
  have hlab := P583.labels_le (d := d) hb hg0 hN hK hJ hp
  have hm' : (m:ℝ) ≤ p * d := by exact_mod_cast hm
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hJ' : g * J ≤ b * N := by
    have : (J:ℝ) ≤ b * N / g := by rw [hJ]; exact Nat.floor_le (by positivity)
    rw [le_div_iff₀ hg0] at this; linarith
  have hp' : (p:ℝ) ≤ b * N / (g * K) + 1 := by
    have h2 : (p : ℝ) ≤ ((J / K : ℕ) : ℝ) + 1 := by exact_mod_cast hp
    have h3 : ((J / K : ℕ) : ℝ) ≤ J / K := Nat.cast_div_le
    have h5 : (J : ℝ) / K ≤ b * N / (g * K) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    linarith
  -- the terms with the square root
  have hsq0 : 0 < Real.sqrt (g * K) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (g * K) * Real.sqrt (g * K) = g * K := Real.mul_self_sqrt (by linarith)
  have hsq1 : Real.sqrt (g * K) ≤ g * K := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have e1 : m * Real.sqrt (g * K) ≤ d * (b / Real.sqrt (g * K) + g * K / N) * N := by
    calc m * Real.sqrt (g * K) ≤ ((b * N / (g * K) + 1) * d) * Real.sqrt (g * K) :=
          mul_le_mul_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_right hp' hd0)) hsq0.le
      _ = d * (b * N * (Real.sqrt (g * K) / (g * K)) + Real.sqrt (g * K)) := by ring
      _ = d * (b * N / Real.sqrt (g * K) + Real.sqrt (g * K)) := by
          rw [Real.sqrt_div_self, ← div_eq_mul_inv]
      _ ≤ d * (b * N / Real.sqrt (g * K) + g * K) := by gcongr
      _ = _ := by field_simp
  have hxN : (d:ℝ) + m ≤ P583.labelErr d b g N K * N := by
    have : (0:ℝ) ≤ p * d := by positivity
    linarith
  have e2 : (m:ℝ) * (2 * (Real.log 4 + 2 * g)) ≤
      2 * (Real.log 4 + 2 * g) * (P583.labelErr d b g N K * N) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : g * (995 * ((d + m : ℕ) : ℝ)) ≤ 995 * g * (P583.labelErr d b g N K * N) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hxN hg0.le]
  have e4 : 3/2 * (g * ((J:ℝ)+1)) ≤ 2 * N + 3/2 * g := by nlinarith
  have e5 : gainErr d b g N K * N = 2 * (d * (b / Real.sqrt (g * K) + g * K / N) * N) +
      (2 * (Real.log 4 + 2 * g) + 995 * g) * (P583.labelErr d b g N K * N) + 3/2 * g := by
    unfold gainErr; field_simp
  rw [e5]
  linarith

end CriticalFK.P584
