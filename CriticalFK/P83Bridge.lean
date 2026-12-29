import CriticalFK.P83Step
import CriticalFK.S03StatementsAnalytic

/-! Lower bounds for the probability that a bridge step splits off a disk of given
perimeter, from the two-sided bounds on the critical weights only. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

/-- A bridge to perimeter `i ≤ m/5` has probability at least a constant times `f i`. -/
lemma bridge_lower (hc : U3_criticalDisk) : ∃ r : ℝ, 0 < r ∧ ∀ m i : ℕ, 30 ≤ m → 5*i ≤ m →
    r * f i ≤ peelProbability m (.bridge i) := by
  obtain ⟨hpos, -, ⟨C₁, C₂, h1, h2, hb⟩, -⟩ := hc
  refine ⟨C₁/(8*C₂), by positivity, fun m i hm hi => ?_⟩
  have hfi := (hpos i).2.2
  have hfm := (hpos m).2.2
  obtain ⟨n, hn⟩ : ∃ n, n = m-i-2 := ⟨_, rfl⟩
  have hnm : n + i + 2 = m := by omega
  have hc8 : cStar^(-2:ℤ) = 1/8 := by
    have : cStar^2 = 8 := Real.sq_sqrt (by norm_num)
    rw [zpow_neg]; norm_cast; rw [this]; norm_num
  have hratio : C₁/(2*C₂) * f m ≤ f n := by
    have hlog : Real.log (m+2) ≤ 2*Real.log (n+2) := by
      have : 2*Real.log ((n:ℝ)+2) = Real.log (((n:ℝ)+2)^2) := by rw [Real.log_pow]; norm_num
      rw [this]
      apply Real.log_le_log (by positivity)
      have a1 : (5:ℝ)*i ≤ m := by exact_mod_cast hi
      have a2 : (30:ℝ) ≤ m := by exact_mod_cast hm
      have a3 : (n:ℝ)+i+2 = m := by exact_mod_cast hnm
      have a4 : 4/5*(m:ℝ) ≤ n+2 := by linarith
      nlinarith
    have hnm' : (n:ℝ)+1 ≤ m+1 := by
      have : n ≤ m := by omega
      have : (n:ℝ) ≤ m := by exact_mod_cast this
      linarith
    have hl0 : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    calc C₁/(2*C₂) * f m ≤ C₁/(2*C₂) * (C₂*Real.log (m+2)/(m+1:ℝ)^2) := by
          gcongr; exact (hb m).2
      _ = C₁*(Real.log (m+2)/2)/(m+1:ℝ)^2 := by field_simp
      _ ≤ C₁*Real.log (n+2)/(n+1:ℝ)^2 := by gcongr; linarith
      _ ≤ f n := (hb n).1
  simp only [peelProbability]
  rw [ite_eq_left (by omega : 2*i+2 ≤ m), ite_eq_right (by omega : ¬ 2*i+2 = m), hc8, ← hn,
    le_div_iff₀ hfm]
  calc C₁/(8*C₂) * f i * f m = 1/4 * f i * (C₁/(2*C₂) * f m) := by field_simp; ring
    _ ≤ 1/4 * f i * f n := by gcongr
    _ = 1/8*2*f i*f n := by ring

/-- Perimeters between `q` and `2q`. -/
def window (q : ℝ) : Finset ℕ := Finset.Icc ⌈q⌉₊ ⌊2*q⌋₊

lemma mem_window {q : ℝ} (hq : 0 ≤ q) {i : ℕ} : i ∈ window q ↔ q ≤ i ∧ (i:ℝ) ≤ 2*q := by
  rw [window, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)]

lemma window_mass (hc : U3_criticalDisk) : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ (q : ℝ) (m : ℕ),
    3 ≤ q → 10*q ≤ m → c₁*Real.log q/q ≤ ∑ i ∈ window q, peelProbability m (.bridge i) := by
  obtain ⟨r, hr, hbr⟩ := bridge_lower hc
  obtain ⟨hpos, -, ⟨C₁, C₂, h1, h2, hb⟩, -⟩ := hc
  refine ⟨min (r*C₁/18) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun q m hq hm => ?_⟩
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hterm : ∀ i ∈ window q, r*(C₁*Real.log q/(9*q^2)) ≤ peelProbability m (.bridge i) := by
    intro i hi
    obtain ⟨a1, a2⟩ := (mem_window hq0.le).mp hi
    have hm30 : 30 ≤ m := by
      have : (30:ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hi5 : 5*i ≤ m := by
      have : (5:ℝ)*i ≤ m := by linarith
      exact_mod_cast this
    refine le_trans ?_ (hbr m i hm30 hi5)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb i).1) hr.le
    have : ((i:ℝ)+1)^2 ≤ 9*q^2 := by nlinarith
    have hi0 : (0:ℝ) ≤ i := i.cast_nonneg
    have hl2 : Real.log q ≤ Real.log ((i:ℝ)+2) := Real.log_le_log hq0 (by linarith)
    have hl3 : 0 ≤ Real.log ((i:ℝ)+2) := hlq.trans hl2
    gcongr
  have hcard : q/2 ≤ (window q).card := by
    rw [window, Nat.card_Icc]
    have b1 := Nat.ceil_lt_add_one hq0.le
    have b2 := Nat.lt_floor_add_one (2*q)
    have b3 : ⌈q⌉₊ ≤ ⌊2*q⌋₊ + 1 := by
      have : (⌈q⌉₊:ℝ) ≤ ⌊2*q⌋₊ + 1 := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub b3]; push_cast; linarith
  have hs := Finset.card_nsmul_le_sum _ _ _ hterm
  refine le_trans ?_ hs
  rw [nsmul_eq_mul]
  calc min (r*C₁/18) 1*Real.log q/q ≤ (r*C₁/18)*Real.log q/q := by
        gcongr; exact min_le_left _ _
    _ = q/2 * (r*(C₁*Real.log q/(9*q^2))) := by field_simp; ring
    _ ≤ _ := by gcongr

end CriticalFK.P83
