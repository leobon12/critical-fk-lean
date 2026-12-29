import CriticalFK.P189Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-! P189, page 83: the sum over the red perimeter, and a sum as an integral over the scale. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Classical
namespace CriticalFK.P189
open S03 P82

lemma central_self (k : ℕ) : centralWindow k k := by
  unfold centralWindow; simp only [sub_self, abs_zero]; positivity

lemma row_bound (hd : U3_criticalDisk) (hr : U3_ringConcentration) (hz : E3_1a) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n k : ℕ, N ≤ n → scaleWindow a b n k →
      ∀ q : ℕ → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ l, |q l| ≤ M) →
        |∑' l, ringKernel k l * rho n k l * q l| ≤ D * M := by
  obtain ⟨C, hC, N₁, hN₁, hcr⟩ := rho_crude hd hz
  obtain ⟨N₂, h2⟩ := eventually_W3.1 ((rho_tendsto hd hr hz ha hab).eventually
    (gt_mem_nhds (show 1 / (4 * π ^ 2) < 1 by rw [div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three])))
  obtain ⟨N₃, h3⟩ := eventually_W.1 (((tail_tendsto hr ha hab).eventually (gt_mem_nhds one_pos)).and
    ((pos_W (b := b) ha)))
  refine ⟨2 / a ^ 5 + C, by positivity, max N₁ (max N₂ N₃), hN₁.trans (le_max_left _ _), fun n k hn hk q M hM hq => ?_⟩
  have g1 := (le_max_left _ _).trans hn
  have g2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have g3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨t1, -, hB, t3, -, t5⟩ := h3 n k g3 hk
  dsimp only at t1 hB t3 t5
  have hk0 : 0 < k := by exact_mod_cast t5
  have hs := hr.1 k
  have hso : Summable (fun l => if ¬centralWindow k l then ringKernel k l else 0) :=
    Summable.of_nonneg_of_le (off_nonneg k) (off_le k) hs.summable
  have hterm : ∀ l, |ringKernel k l * rho n k l * q l| ≤
      (ringKernel k l * (1 / a ^ 5) + C * B n ^ 5 * (if ¬centralWindow k l then ringKernel k l else 0)) * M := by
    intro l
    obtain ⟨r0, r1⟩ := hcr n k l g1 hk0
    have hK := ringKernel_nonneg k l
    rw [abs_mul, abs_of_nonneg (mul_nonneg hK r0)]
    refine mul_le_mul ?_ (hq l) (abs_nonneg _) (add_nonneg (by positivity) (mul_nonneg (by positivity) (off_nonneg k l)))
    by_cases hl : centralWindow k l
    · have h4 := h2 n k l g2 hk hl
      dsimp only at h4
      have h5 : a ^ 5 ≤ (k / B n) ^ 5 := by have := hk.1; gcongr
      have h6 : rho n k l ≤ 1 / a ^ 5 := by
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h5 r0).trans h4.le
      simp only [hl, not_true_eq_false, ite_false, mul_zero, add_zero]
      gcongr
    · simp only [hl, not_false_eq_true, ite_true]
      have : 0 ≤ ringKernel k l * (1 / a ^ 5) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left r1 hK]
  have hsum : Summable (fun l => (ringKernel k l * (1 / a ^ 5) +
      C * B n ^ 5 * (if ¬centralWindow k l then ringKernel k l else 0)) * M) :=
    ((hs.summable.mul_right _).add (hso.mul_left _)).mul_right _
  have h7 := tsum_of_norm_bounded hsum.hasSum (fun l => (Real.norm_eq_abs _).trans_le (hterm l))
  rw [Real.norm_eq_abs] at h7
  refine h7.trans ?_
  rw [tsum_mul_right, (hs.summable.mul_right _).tsum_add (hso.mul_left _), tsum_mul_right, tsum_mul_left, hs.tsum_eq]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have e : C * B n ^ 5 * (∑' l, if ¬centralWindow k l then ringKernel k l else 0) =
    C * (B n ^ 5 * (∑' l, if ¬centralWindow k l then ringKernel k l else 0)) := by ring
  rw [e]
  have : C * (B n ^ 5 * (∑' l, if ¬centralWindow k l then ringKernel k l else 0)) ≤ C * 1 := by gcongr
  have e2 : 2 * (1 / a ^ 5) = 2 / a ^ 5 := by ring
  linarith

/-- The limit of one row. -/
lemma row_limit (hd : U3_criticalDisk) (hr : U3_ringConcentration) (hz : E3_1a) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k : ℕ → ℕ} {s Ψ M : ℝ} (hs : 0 < s) (hk : ∀ᶠ n in atTop, scaleWindow a b n (k n))
    (hks : Tendsto (fun n => k n / B n) atTop (𝓝 s)) (q : ℕ → ℕ → ℝ) (hM : ∀ n l, |q n l| ≤ M)
    (hq : ∀ l : ℕ → ℕ, Tendsto (fun n => l n / B n) atTop (𝓝 s) → Tendsto (fun n => q n (l n)) atTop (𝓝 Ψ)) :
    Tendsto (fun n => ∑' l, ringKernel (k n) l * rho n (k n) l * q n l) atTop
      (𝓝 (1 / (2 * π ^ 2) * s ^ (-5 : ℤ) * Ψ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  set X := 1 / (4 * π ^ 2) * s ^ (-5 : ℤ) * Ψ with hX
  have hW : Tendsto (fun n => (n, k n)) atTop (W a b) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 hk⟩
  obtain ⟨C, hC, N₁, hN₁, hcr⟩ := rho_crude hd hz
  -- along every central choice
  have hsel : ∀ l : ℕ → ℕ, (∀ n, centralWindow (k n) (l n)) →
      Tendsto (fun n => rho n (k n) (l n) * q n (l n)) atTop (𝓝 X) := by
    intro l hl
    have h3 : Tendsto (fun n => (n, k n, l n)) atTop (W3 a b) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (hk.mono fun n hn => ⟨hn, hl n⟩)⟩
    have h4 : Tendsto (fun n => l n / B n) atTop (𝓝 s) := by
      have := ((W3_ratio hr ha hab).comp h3).mul hks
      rw [one_mul] at this
      refine this.congr' ?_
      filter_upwards [hW.eventually (pos_W ha)] with n ⟨_, hB, _, _, h5⟩
      simp only [Function.comp_apply] at *
      field_simp
    have h5 := (((rho_tendsto hd hr hz ha hab).comp h3).mul ((hks.pow 5).inv₀ (by positivity))).mul (hq l h4)
    have e : 1 / (4 * π ^ 2) * (s ^ 5)⁻¹ * Ψ = X := by
      rw [hX, zpow_neg]; norm_cast
    rw [e] at h5
    refine h5.congr' ?_
    filter_upwards [hW.eventually (pos_W ha)] with n ⟨_, hB, _, _, h5⟩
    simp only [Function.comp_apply] at *
    field_simp
  -- uniformly
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ l, centralWindow (k n) l → |rho n (k n) l * q n l - X| ≤ ε := by
    intro ε hε
    let l : ℕ → ℕ := fun n => if h : ∃ l, centralWindow (k n) l ∧ ε < |rho n (k n) l * q n l - X| then h.choose else k n
    have hl : ∀ n, centralWindow (k n) (l n) := by
      intro n
      by_cases h : ∃ l, centralWindow (k n) l ∧ ε < |rho n (k n) l * q n l - X|
      · simp only [l, h, dite_true]; exact h.choose_spec.1
      · simp only [l, h, dite_false]; exact central_self _
    filter_upwards [(Metric.tendsto_nhds.1 (hsel l hl)) ε hε] with n hn j hj
    by_contra hc
    have h : ∃ l, centralWindow (k n) l ∧ ε < |rho n (k n) l * q n l - X| := ⟨j, hj, not_le.1 hc⟩
    have e : l n = h.choose := by simp only [l, h, dite_true]
    rw [e, Real.dist_eq] at hn
    exact absurd hn (not_lt.2 h.choose_spec.2.le)
  rw [show 1 / (2 * π ^ 2) * s ^ (-5 : ℤ) * Ψ = 2 * X by rw [hX]; ring, Metric.tendsto_nhds]
  intro ε hε
  have ht := ((tail_tendsto hr ha hab).comp hW).const_mul (C * M + |X|)
  rw [mul_zero] at ht
  filter_upwards [hunif (ε / 4) (by positivity), ht.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hW.eventually (pos_W ha), eventually_ge_atTop N₁, P70.B_tendsto.eventually (eventually_ge_atTop 1)]
    with n h1 h2 ⟨_, hB, _, _, h5⟩ hn hB1
  simp only [Function.comp_apply] at h2 h5 hB
  have hk0 : 0 < k n := by exact_mod_cast h5
  have hsK := hr.1 (k n)
  have hso : Summable (fun l => if ¬centralWindow (k n) l then ringKernel (k n) l else 0) :=
    Summable.of_nonneg_of_le (off_nonneg _) (off_le _) hsK.summable
  have hterm : ∀ l, |ringKernel (k n) l * (rho n (k n) l * q n l - X)| ≤ ringKernel (k n) l * (ε / 4) +
      (C * M + |X|) * B n ^ 5 * (if ¬centralWindow (k n) l then ringKernel (k n) l else 0) := by
    intro l
    have hK := ringKernel_nonneg (k n) l
    rw [abs_mul, abs_of_nonneg hK]
    by_cases hl : centralWindow (k n) l
    · simp only [hl, not_true_eq_false, ite_false, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (h1 l hl) hK
    · simp only [hl, not_false_eq_true, ite_true]
      obtain ⟨r0, r1⟩ := hcr n (k n) l hn hk0
      have hB5 : 1 ≤ B n ^ 5 := one_le_pow₀ hB1
      have h6 : |rho n (k n) l * q n l - X| ≤ (C * M + |X|) * B n ^ 5 := by
        calc |rho n (k n) l * q n l - X| ≤ |rho n (k n) l * q n l| + |X| := abs_sub _ _
          _ ≤ C * B n ^ 5 * M + |X| * B n ^ 5 := by
              rw [abs_mul, abs_of_nonneg r0]
              have := hM n l
              have h7 : |X| ≤ |X| * B n ^ 5 := le_mul_of_one_le_right (abs_nonneg _) hB5
              gcongr
          _ = _ := by ring
      have h8 : 0 ≤ ringKernel (k n) l * (ε / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h6 hK]
  have hsum := (hsK.summable.mul_right (ε / 4)).add (hso.mul_left ((C * M + |X|) * B n ^ 5))
  have hsd : Summable (fun l => ringKernel (k n) l * (rho n (k n) l * q n l - X)) :=
    Summable.of_norm_bounded hsum (fun l => (Real.norm_eq_abs _).trans_le (hterm l))
  have h7 := tsum_of_norm_bounded hsum.hasSum (fun l => (Real.norm_eq_abs _).trans_le (hterm l))
  have e : ∑' l, ringKernel (k n) l * rho n (k n) l * q n l =
      (∑' l, ringKernel (k n) l * (rho n (k n) l * q n l - X)) + 2 * X := by
    rw [← hsK.tsum_eq, ← tsum_mul_right, ← hsd.tsum_add (hsK.summable.mul_right X)]
    refine tsum_congr fun l => ?_
    ring
  rw [e, dist_eq_norm, add_sub_cancel_right]
  refine h7.trans_lt ?_
  rw [(hsK.summable.mul_right _).tsum_add (hso.mul_left _), tsum_mul_right, tsum_mul_left, hsK.tsum_eq]
  have e3 : (C * M + |X|) * B n ^ 5 * (∑' l, if ¬centralWindow (k n) l then ringKernel (k n) l else 0) =
    (C * M + |X|) * (B n ^ 5 * (∑' l, if ¬centralWindow (k n) l then ringKernel (k n) l else 0)) := by ring
  rw [e3]
  linarith

/-- A finite sum over the integers as an integral over the scale. -/
lemma step_integral (h : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (hN : ∀ k, N ≤ k → h k = 0) {β : ℝ} (hβ : 0 < β) :
    ∫ s : ℝ, β * h ⌊s * β⌋₊ = ∑' k, h k := by
  have e1 : ∀ x : ℝ, h ⌊x⌋₊ = ∑ k ∈ Finset.range N, (Ico (k : ℝ) (k + 1)).indicator (fun _ => h k) x := by
    intro x
    by_cases hx : 0 ≤ x
    · have hiff : ∀ k : ℕ, x ∈ Ico (k : ℝ) (k + 1) ↔ ⌊x⌋₊ = k := fun k => by
        rw [Nat.floor_eq_iff hx]; rfl
      by_cases hm : ⌊x⌋₊ ∈ Finset.range N
      · rw [Finset.sum_eq_single_of_mem _ hm fun k _ hk => indicator_of_notMem (fun hh => hk ((hiff k).1 hh).symm) _,
          indicator_of_mem ((hiff _).2 rfl)]
      · rw [hN _ (by simpa using hm)]
        refine (Finset.sum_eq_zero fun k hk => indicator_of_notMem (fun hh => hm ?_) _).symm
        rw [(hiff k).1 hh]; exact hk
    · rw [Nat.floor_of_nonpos (not_le.1 hx).le, h0]
      refine (Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun hh => hx ?_) _).symm
      exact (Nat.cast_nonneg k).trans hh.1
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun x => h ⌊x⌋₊) β]
  simp only [e1]
  rw [integral_finsetSum _ fun k _ => (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))]
  rw [tsum_eq_sum (s := Finset.range N) fun k hk => hN k (by simpa using hk), abs_of_pos (inv_pos.2 hβ), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator measurableSet_Ico]
  simp

end CriticalFK.P189
