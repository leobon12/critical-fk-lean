import CriticalFK.S19StatementsAnalytic2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform exact-volume ratios on compact positive perimeter windows. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P385

def ratioWindow (a A : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {pq | (pq.2 : ℝ) / pq.1 ∈ Icc a A}

lemma eventually_ratioWindow {a A : ℝ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ pq in ratioWindow a A, P pq) ↔
      ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, (q : ℝ) / p ∈ Icc a A → P (p, q) := by
  unfold ratioWindow
  rw [eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with p hp q hq
    exact hp (p, q) rfl hq
  · intro h
    filter_upwards [h] with p hp pq hpq hq
    subst p
    exact hp pq.2 hq

lemma ratioWindow_fst (a A : ℝ) :
    Tendsto (fun pq : ℕ × ℕ => pq.1) (ratioWindow a A) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma ratioWindow_mem (a A : ℝ) :
    ∀ᶠ pq : ℕ × ℕ in ratioWindow a A, (pq.2 : ℝ) / pq.1 ∈ Icc a A :=
  mem_inf_of_right (mem_principal_self _)

lemma ratioWindow_pos {a A : ℝ} (ha : 0 < a) :
    ∀ᶠ pq : ℕ × ℕ in ratioWindow a A,
      1 < (pq.1 : ℝ) ∧ 0 < (pq.2 : ℝ) ∧
      a * pq.1 ≤ pq.2 ∧ (pq.2 : ℝ) ≤ A * pq.1 := by
  filter_upwards [(ratioWindow_fst a A).eventually (eventually_ge_atTop 2),
    ratioWindow_mem a A] with pq hp hq
  have hp' : (1 : ℝ) < pq.1 := by exact_mod_cast (by omega : 1 < pq.1)
  have hlow := (le_div_iff₀ (by linarith : (0 : ℝ) < pq.1)).mp hq.1
  exact ⟨hp', (mul_pos ha (by linarith)).trans_le hlow, hlow,
    (div_le_iff₀ (by linarith : (0 : ℝ) < pq.1)).mp hq.2⟩

lemma ratioWindow_snd {a A : ℝ} (ha : 0 < a) :
    Tendsto (fun pq : ℕ × ℕ => pq.2) (ratioWindow a A) atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply tendsto_atTop_mono' _ _
    ((tendsto_natCast_atTop_atTop.comp (ratioWindow_fst a A)).const_mul_atTop ha)
  filter_upwards [ratioWindow_pos (A := A) ha] with pq hpq
  exact hpq.2.2.1

lemma log_mul_nat_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun p : ℕ => log (b * p) / log p) atTop (𝓝 1) := by
  have hlog : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hlog.const_div_atTop (log b)).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [log_mul hb.ne' (by linarith : (p : ℝ) ≠ 0), add_div,
    div_self (log_pos hp').ne']

lemma log_ratio_window {a A : ℝ} (ha : 0 < a) (hA : a < A) :
    Tendsto (fun pq : ℕ × ℕ => log pq.2 / log pq.1)
      (ratioWindow a A) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((log_mul_nat_ratio ha).comp (ratioWindow_fst a A))
    ((log_mul_nat_ratio (ha.trans hA)).comp (ratioWindow_fst a A))
  · filter_upwards [ratioWindow_pos (A := A) ha] with pq hpq
    exact div_le_div_of_nonneg_right
      (log_le_log (mul_pos ha (by linarith [hpq.1])) hpq.2.2.1)
      (log_pos hpq.1).le
  · filter_upwards [ratioWindow_pos (A := A) ha] with pq hpq
    exact div_le_div_of_nonneg_right (log_le_log hpq.2.1 hpq.2.2.2)
      (log_pos hpq.1).le

lemma volume_pos (h : S19.U10_5_volume) (p : ℕ) (hp : 0 < p) : 0 < S19.V p :=
  ENNReal.toReal_pos (h.2.1 p hp).1.ne' (h.2.1 p hp).2.ne

/-- The exact expected volume has uniform quadratic ratios on every compact
positive ratio window. No probability or stopping-time input is used. -/
theorem volume_ratio_compact_of (h : S19.U10_5_volume) :
    ∀ a > 0, ∀ A > a, ∀ ε > 0, ∀ᶠ p : ℕ in atTop, ∀ q : ℕ,
      (q : ℝ) / p ∈ Icc a A →
        |S19.V q / S19.V p / (((q : ℝ) / p) ^ 2) - 1| < ε := by
  intro a ha A hA ε hε
  have hv := h.2.2.2.2.2
  have hlim := ((hv.comp (ratioWindow_snd (A := A) ha)).div
    (hv.comp (ratioWindow_fst a A)) (by norm_num : (1 : ℝ) ≠ 0)).div
      (log_ratio_window ha hA) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at hlim
  have ht : Tendsto (fun pq : ℕ × ℕ =>
      S19.V pq.2 / S19.V pq.1 / (((pq.2 : ℝ) / pq.1) ^ 2))
      (ratioWindow a A) (𝓝 1) := by
    apply hlim.congr'
    filter_upwards [ratioWindow_pos (A := A) ha,
      (ratioWindow_snd (A := A) ha).eventually (eventually_ge_atTop 2)] with pq hpq hq
    have hq' : (1 : ℝ) < pq.2 := by exact_mod_cast (by omega : 1 < pq.2)
    dsimp
    field_simp [pi_ne_zero, (log_pos hpq.1).ne', (log_pos hq').ne',
      (show (pq.1 : ℝ) ≠ 0 by linarith [hpq.1]), hpq.2.1.ne']
  apply (eventually_ratioWindow (a := a) (A := A) (P := fun pq =>
    |S19.V pq.2 / S19.V pq.1 / (((pq.2 : ℝ) / pq.1) ^ 2) - 1| < ε)).mp
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ht ε hε)

end CriticalFK.P385
