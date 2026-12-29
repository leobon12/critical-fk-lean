import CriticalFK.P82Ring
import CriticalFK.S03StatementsVolume
import Mathlib.Analysis.PSeries

/-! U3.smooth from the exact critical integral and the critical bounds. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P82
open S03

/-- The scale `log (2i)/i²` is at most a constant times `f i`. -/
lemma scale_le (h2 : CriticalFK.S03.U3_criticalDisk) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 2 ≤ i → log (2*(i:ℝ))/(i:ℝ)^2 ≤ c*f i := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, -, h⟩, -⟩ := h2
  refine ⟨8/C₁, by positivity, fun i hi => ?_⟩
  have hi2 : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hf := (h i).1
  have hl : log (2*(i:ℝ)) ≤ 2*log ((i:ℝ)+2) := by
    rw [← Nat.cast_ofNat (n := 2), ← log_pow]
    apply log_le_log (by positivity)
    push_cast; nlinarith
  have hl0 : 0 < log ((i:ℝ)+2) := log_pos (by linarith)
  have hs : ((i:ℝ)+1)^2 ≤ 4*(i:ℝ)^2 := by nlinarith
  calc log (2*(i:ℝ))/(i:ℝ)^2 ≤ 2*log ((i:ℝ)+2)/(((i:ℝ)+1)^2/4) := by
        gcongr
        linarith
    _ = 8/C₁*(C₁*log ((i:ℝ)+2)/((i:ℝ)+1)^2) := by field_simp; norm_num
    _ ≤ _ := by gcongr

lemma one_step (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 2 ≤ i →
      |f (i+1)-f i| ≤ C*f i/i ∧ |gTilde i-2*f i| ≤ C*f i/i := by
  obtain ⟨c, hc, h⟩ := scale_le h2
  have k1 := K_pos 1
  have k2 := K_pos 2
  have key : ∀ (M : ℝ), 0 < M → M ≤ 2*K 1+8*K 2 → ∀ i : ℕ, 2 ≤ i →
      M*log (2*(i:ℝ))/(i:ℝ)^3 ≤ (2*K 1+8*K 2)*c*f i/i := by
    intro M hM hle i hi
    have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    calc M*log (2*(i:ℝ))/(i:ℝ)^3 = M*(log (2*(i:ℝ))/(i:ℝ)^2)/i := by field_simp
      _ ≤ (2*K 1+8*K 2)*(c*f i)/i := by
        have := h i hi
        have hl := one_le_log hi
        gcongr
      _ = _ := by ring
  refine ⟨(2*K 1+8*K 2)*c, by positivity, fun i hi => ⟨?_, ?_⟩⟩
  · exact (f_step h1 hi).trans (key _ (by positivity) (by linarith) i hi)
  · exact (g_step h1 h2 hi).trans (key _ (by positivity) (by linarith) i hi)

lemma ratio_bound (h2 : CriticalFK.S03.U3_criticalDisk) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i → a*i ≤ j → (j:ℝ) ≤ b*i → f j/f i ≤ C := by
  obtain ⟨hpos, -, ⟨C₁, C₂, h1, h2, h⟩, -⟩ := h2
  have hb : 0 < b := ha.trans hab
  have hlb : 0 < log (b+1) := log_pos (by linarith)
  refine ⟨C₂*(log (b+1)+1)*(1/a+1)^2/C₁, by positivity, fun i j hi hj hj' => ?_⟩
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
  have hli : 1 ≤ log ((i:ℝ)+2) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have hlj : log ((j:ℝ)+2) ≤ (log (b+1)+1)*log ((i:ℝ)+2) := by
    have : log ((j:ℝ)+2) ≤ log ((b+1)*((i:ℝ)+2)) :=
      log_le_log (by positivity) (by nlinarith)
    rw [log_mul (by positivity) (by positivity)] at this
    nlinarith
  have hij : (i:ℝ)+1 ≤ (1/a+1)*((j:ℝ)+1) := by
    have : (i:ℝ) ≤ 1/a*j := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha]; linarith
    have h3 : 0 < 1/a := by positivity
    nlinarith
  rw [div_le_iff₀ (hpos i).2.2]
  have hf := (h i).1
  calc f j ≤ C₂*log ((j:ℝ)+2)/((j:ℝ)+1)^2 := (h j).2
    _ ≤ C₂*((log (b+1)+1)*log ((i:ℝ)+2))/(((i:ℝ)+1)/(1/a+1))^2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = C₂*(log (b+1)+1)*(1/a+1)^2/C₁*(C₁*log ((i:ℝ)+2)/((i:ℝ)+1)^2) := by field_simp
    _ ≤ _ := by gcongr

lemma chain {φ : ℕ → ℝ} {E : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → |φ (k+1)-φ k| ≤ E) : |φ n-φ m| ≤ ((n:ℝ)-m)*E := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 := ih fun k hk hk' => h k hk (by omega)
    have h2 := h n hmn (by omega)
    have h3 := abs_sub_le (φ (n+1)) (φ n) (φ m)
    push_cast
    linarith

lemma near_ratio (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i → |(j:ℝ)-i| ≤ (i:ℝ)/2 →
      |f j/f i-1| ≤ C*|(j:ℝ)-i|/i := by
  obtain ⟨C, hC, hs⟩ := one_step h1 h2
  obtain ⟨R, hR, hr⟩ := ratio_bound h2 (1/2) (3/2) (by norm_num) (by norm_num)
  have hf : ∀ p, 0 < f p := fun p => (h2.1 p).2.2
  let C' := C+|f 2-f 1|/f 1
  have h0 : 0 ≤ |f 2-f 1|/f 1 := div_nonneg (abs_nonneg _) (hf 1).le
  have hC' : 0 < C' := by dsimp [C']; linarith
  have hs' : ∀ k : ℕ, 1 ≤ k → |f (k+1)-f k| ≤ C'*f k/k := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hk
    · have : |f 2-f 1| = |f 2-f 1|/f 1*f 1 := by rw [div_mul_cancel₀ _ (hf 1).ne']
      have := (hf 1)
      norm_num
      dsimp [C']
      nlinarith
    · refine (hs k hk).1.trans ?_
      have := hf k
      gcongr
      dsimp [C']; linarith
  refine ⟨2*C'*R, by positivity, fun i j hi hij => ?_⟩
  have hi0 : (0:ℝ) < i := by exact_mod_cast hi
  obtain ⟨hl, hu⟩ := abs_le.1 hij
  have hstep : ∀ k : ℕ, (i:ℝ)/2 ≤ k → (k:ℝ) ≤ 3/2*i →
      |f (k+1)-f k| ≤ 2*C'*R*f i/i := by
    intro k hk hk'
    have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
    have h3 := hr i k hi (by linarith) hk'
    rw [div_le_iff₀ (hf i)] at h3
    calc |f (k+1)-f k| ≤ C'*f k/k := hs' k (by exact_mod_cast hk0)
      _ ≤ C'*(R*f i)/((i:ℝ)/2) := by
        have := hf i
        gcongr
      _ = _ := by field_simp
  have hmain : |f j-f i| ≤ abs ((j:ℝ)-i)*(2*C'*R*f i/i) := by
    rcases le_total i j with hle | hle
    · have hle' : (i:ℝ) ≤ j := by exact_mod_cast hle
      rw [abs_of_nonneg (sub_nonneg.2 hle')]
      refine chain hle fun k hk hk' => hstep k ?_ ?_
      · have : (i:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · have : (k:ℝ) ≤ j := by exact_mod_cast hk'.le
        linarith
    · have hle' : (j:ℝ) ≤ i := by exact_mod_cast hle
      rw [abs_sub_comm (f j), abs_sub_comm (j:ℝ), abs_of_nonneg (sub_nonneg.2 hle')]
      refine chain hle fun k hk hk' => hstep k ?_ ?_
      · have : (j:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · have : (k:ℝ) ≤ i := by exact_mod_cast hk'.le
        linarith
  rw [div_sub_one (hf i).ne', abs_div, abs_of_pos (hf i), div_le_iff₀ (hf i)]
  exact hmain.trans (le_of_eq (by ring))

lemma summable_error (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk) :
    Summable (fun i : ℕ => (i:ℝ)*|gTilde i-2*f i|) := by
  have hs : Summable (fun i : ℕ => 32*K 2*(1/(i:ℝ)^(3/2:ℝ))) :=
    (summable_one_div_nat_rpow.2 (by norm_num)).mul_left _
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [eventually_ge_atTop 2] with i hi
  have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have k2 := K_pos 2
  have hl : log (2*(i:ℝ)) ≤ 4*(i:ℝ)^(1/2:ℝ) := by
    have h := log_le_rpow_div (x := 2*(i:ℝ)) (ε := 1/2) (by positivity) (by norm_num)
    rw [mul_rpow (by norm_num) hi0.le, ← sqrt_eq_rpow 2] at h
    have h3 : sqrt 2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have h4 : 0 ≤ (i:ℝ)^(1/2:ℝ) := by positivity
    nlinarith
  have hp : (i:ℝ)^(3/2:ℝ)*(i:ℝ)^(1/2:ℝ) = (i:ℝ)^2 := by
    rw [← rpow_add hi0]; norm_num
  rw [Real.norm_of_nonneg (by positivity)]
  calc (i:ℝ)*|gTilde i-2*f i| ≤ i*(8*K 2*(4*(i:ℝ)^(1/2:ℝ))/(i:ℝ)^3) := by
        gcongr
        exact (g_step h1 h2 hi).trans (by gcongr)
    _ = 32*K 2*((i:ℝ)^(1/2:ℝ)/(i:ℝ)^2) := by field_simp; ring
    _ = _ := by rw [← hp]; field_simp

/-- U3.smooth, p.32. The gasket-weight statement is not needed: the ring sum is
evaluated inside the critical integral. -/
theorem U3_smooth_of (h1 : CriticalFK.S03.U3_endpoint) (h2 : CriticalFK.S03.U3_criticalDisk) :
    CriticalFK.S03.U3_smooth := by
  refine ⟨?_, summable_error h1 h2, ratio_bound h2, near_ratio h1 h2⟩
  obtain ⟨C, hC, h⟩ := one_step h1 h2
  refine ⟨C, 2, hC, by norm_num, fun i hi => ⟨(h i hi).1, (h i hi).2.trans ?_⟩⟩
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hf := (h2.1 i).2.2
  have hq : sqrt (i:ℝ) ≤ i := by
    rw [sqrt_le_left (by positivity)]; nlinarith
  have hq0 : 0 < sqrt (i:ℝ) := sqrt_pos.2 (by linarith)
  gcongr

end CriticalFK.P82
