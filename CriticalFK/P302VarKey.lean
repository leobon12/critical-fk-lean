import CriticalFK.P302VarStep
import CriticalFK.P302VarSet

/-!
# P302: a long piece of the trace contains a time at which the inverse map is large

If a time interval `J` has a piece of the trace of size `D`, then some mesh time `t = k 4^{-m}` in `J` has
`y |f̂_t'(iy)| ≥ β D y^{1/16}`, `y = 2^{1-m}`. This is the telescoping of `F(t_m, y_m)` along mesh times which stay in `J`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology QuantumZipper QuantumZipper.RS

namespace CriticalFK.P302

def ym (m : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ m

theorem ym_pos (m : ℕ) : 0 < ym m := by unfold ym; positivity

theorem ym_succ (m : ℕ) : ym (m + 1) = ym m / 2 := by unfold ym; rw [pow_succ]; ring

theorem ym_sq (m : ℕ) : ym m ^ 2 = 4 * (1 / 4 : ℝ) ^ m := by
  unfold ym; rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num

theorem ym_le {m : ℕ} (hm : 2 ≤ m) : ym m ≤ 1 / 2 := by
  unfold ym
  have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  linarith

theorem ym_rpow (m : ℕ) (s : ℝ) : ym m ^ s = 2 ^ s * ((1 / 2 : ℝ) ^ s) ^ m := by
  unfold ym
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) s,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem summable_ym {s : ℝ} (hs : 0 < s) : Summable fun m => ym m ^ s := by
  simp only [ym_rpow]
  exact (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hs)).mul_left _

theorem tendsto_ym : Tendsto ym atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2
  rwa [mul_zero] at this

/-- Mesh points near `t` on the side of a mesh point `τ` of a coarser level. -/
theorem grid_near {J : Set ℝ} (hJ : J.OrdConnected) {j κ : ℕ} (hτ : (κ : ℝ) * (1 / 4 : ℝ) ^ j ∈ J) {t : ℝ} (ht : t ∈ J)
    (ht0 : 0 ≤ t) {m : ℕ} (hm : j ≤ m) : ∃ k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J ∧ |(k : ℝ) * (1 / 4 : ℝ) ^ m - t| ≤ (1 / 4 : ℝ) ^ m := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  set h := (1 / 4 : ℝ) ^ (j + i) with hh
  have h0 : 0 < h := by positivity
  have e : (κ : ℝ) * (1 / 4 : ℝ) ^ j = ((κ * 4 ^ i : ℕ) : ℝ) * h := by
    rw [hh, pow_add]; push_cast
    have : (4 : ℝ) ^ i * (1 / 4) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(κ : ℝ) * (1 / 4) ^ j) * this
  rw [e] at hτ
  rcases le_total (((κ * 4 ^ i : ℕ) : ℝ) * h) t with hle | hle
  · have h1 : ((⌊t / h⌋₊ : ℕ) : ℝ) * h ≤ t := (le_div_iff₀ h0).1 (Nat.floor_le (div_nonneg ht0 h0.le))
    have h2 : t < ((⌊t / h⌋₊ : ℕ) + 1 : ℝ) * h := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one _)
    have h3 : κ * 4 ^ i ≤ ⌊t / h⌋₊ := Nat.le_floor ((le_div_iff₀ h0).2 hle)
    refine ⟨⌊t / h⌋₊, hJ.out hτ ht ⟨?_, h1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    gcongr
  · have h1 : t ≤ ((⌈t / h⌉₊ : ℕ) : ℝ) * h := (div_le_iff₀ h0).1 (Nat.le_ceil _)
    have h2 : ((⌈t / h⌉₊ : ℕ) : ℝ) * h < t + h := by
      have : ((⌈t / h⌉₊ : ℕ) : ℝ) * h < (t / h + 1) * h := by gcongr; exact Nat.ceil_lt_add_one (div_nonneg ht0 h0.le)
      rwa [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at this
    have h3 : ⌈t / h⌉₊ ≤ κ * 4 ^ i := Nat.ceil_le.2 ((div_le_iff₀ h0).2 hle)
    refine ⟨⌈t / h⌉₊, hJ.out ht hτ ⟨h1, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    gcongr

/-- The time step for a driver which is Hölder of every exponent below `1/2`. -/
theorem time_step_holder {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {N : ℕ}
    (hol : ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, |s - t| ≤ 1 / 2 →
      |W s - W t| ≤ Ch * |s - t| ^ a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → |s - t| ≤ y ^ 2 →
      ‖tip W s y - tip W t y‖ ≤ L * y ^ (-(1 / 32) : ℝ) * siz W t y := by
  obtain ⟨A, hA, hstep⟩ := time_step
  have hA0 : 0 < A := by linarith
  have hq : 0 < 1 / (128 * A) := by positivity
  have hq1 : 1 / (128 * A) ≤ 1 / 128 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  obtain ⟨Ch, hCh, hC⟩ := hol (1 / 2 - 1 / (128 * A)) (by linarith)
  refine ⟨A * (1 + Ch ^ 2) ^ A, by positivity, fun s hs t ht y hy hy1 hst => ?_⟩
  have h1 : |W s - W t| ≤ Ch * y ^ (2 * (1 / 2 - 1 / (128 * A))) := by
    refine (hC s hs t ht (hst.trans (by nlinarith))).trans ?_
    rw [Real.rpow_mul hy.le, Real.rpow_two]
    have h12 : 0 ≤ 1 / 2 - 1 / (128 * A) := by linarith
    gcongr
  have h2 := horiz_factor_le hy (by linarith) (by linarith : 1 / 2 - 1 / (128 * A) ≤ 1 / 2) hA0.le h1
  have h3 : (4 * (1 / 2 - 1 / (128 * A)) - 2) * A = -(1 / 32) := by field_simp; ring
  rw [h3] at h2
  refine (hstep W hW hW0 s t y hs.1 ht.1 hy hst).trans ?_
  have := siz_nonneg W t hy
  calc _ ≤ A * ((1 + Ch ^ 2) ^ A * y ^ (-(1 / 32) : ℝ)) * siz W t y := by gcongr
    _ = _ := by ring

/-- **A long piece contains a large value at a mesh time.** -/
theorem exists_large {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {N : ℕ}
    (hol : ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, |s - t| ≤ 1 / 2 →
      |W s - W t| ≤ Ch * |s - t| ^ a)
    (hc : ContinuousOn (trace W) (Icc 0 N)) {δ C : ℝ} (hδ : 0 < δ)
    (htip : ∀ t ∈ Icc (0 : ℝ) N, ∀ y ∈ Ioc (0 : ℝ) 1, ‖tip W t y - trace W t‖ ≤ C * y ^ δ) :
    ∃ β > (0 : ℝ), ∀ J : Set ℝ, J.OrdConnected → J ⊆ Icc 0 N → ∀ m₀ : ℕ, 2 ≤ m₀ →
      (∀ k ∈ Finset.range (N * 4 ^ m₀ + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m₀ ∉ J) → ∀ D > (0 : ℝ), ∀ x₁ ∈ J, ∀ x₂ ∈ J,
        D ≤ dist (trace W x₁) (trace W x₂) →
          ∃ m ≥ m₀, ∃ k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J ∧ β * D * ym m ^ (1 / 16 : ℝ) ≤ siz W (k * (1 / 4 : ℝ) ^ m) (ym m) := by
  classical
  obtain ⟨L, hL, hT⟩ := time_step_holder hW hW0 hol
  obtain ⟨A, hA, hH⟩ := height_step
  set S := ∑' m, ym m ^ (1 / 32 : ℝ) with hS
  have hSs := summable_ym (s := 1 / 32) (by norm_num)
  have hS0 : 0 ≤ S := tsum_nonneg fun m => Real.rpow_nonneg (ym_pos m).le _
  set E := A ^ 2 + L with hE
  have hE0 : 0 < E := by positivity
  refine ⟨1 / (4 * E * (S + 1)), by positivity, fun J hJ hJN m₀ hm₀ hno D hD x₁ hx₁ x₂ hx₂ hx => ?_⟩
  set η := 1 / (4 * E * (S + 1)) * D with hη
  have hη0 : 0 < η := by positivity
  have hηD : E * η * (S + 1) = D / 4 := by rw [hη]; field_simp
  by_contra hcon
  push Not at hcon
  have hNh : ∀ m : ℕ, (N : ℝ) ≤ ((N * 4 ^ m : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m := fun m => by
    push_cast
    rw [mul_assoc, ← mul_pow]; norm_num
  -- the first level with a mesh point in `J`
  have hex : ∃ m, m₀ ≤ m ∧ ∃ k ∈ Finset.range (N * 4 ^ m + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J := by
    have hne : x₁ ≠ x₂ := fun h => by rw [h, dist_self] at hx; linarith
    have h0 : 0 < |x₁ - x₂| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨max m₀ n, le_max_left _ _, ?_⟩
    by_contra h
    push Not at h
    have h1 := short_of_grid hJ (by positivity) hJN (hNh _) h hx₁ hx₂
    have h2 : (1 / 4 : ℝ) ^ (max m₀ n) ≤ (1 / 4) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    linarith
  set j := Nat.find hex with hj
  obtain ⟨hj₀, κ, -, hτ⟩ := Nat.find_spec hex
  have hjlt : m₀ < j := by
    refine lt_of_le_of_ne hj₀ fun h => ?_
    obtain ⟨-, k, hk, hkJ⟩ := Nat.find_spec hex
    rw [← hj, ← h] at hk hkJ
    exact hno k hk hkJ
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hshort : ∀ x ∈ J, ∀ y ∈ J, |x - y| < ym j ^ 2 := by
    intro x hx y hy
    have h1 : ∀ k ∈ Finset.range (N * 4 ^ i + 1), (k : ℝ) * (1 / 4 : ℝ) ^ i ∉ J := fun k hk hkJ =>
      Nat.find_min hex (show i < Nat.find hex by omega) ⟨by omega, k, hk, hkJ⟩
    have h2 := short_of_grid hJ (by positivity) hJN (hNh i) h1 hx hy
    rw [ym_sq, hi, pow_succ]; linarith
  have hyle : ∀ m, j ≤ m → ym m ≤ 1 / 2 := fun m hm => ym_le (by omega)
  have hsz : ∀ m, j ≤ m → ∀ k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J → siz W (k * (1 / 4 : ℝ) ^ m) (ym m) ≤ η * ym m ^ (1 / 16 : ℝ) :=
    fun m hm k hk => (hcon m (by omega) k hk).le
  have hLb : ∀ m, j ≤ m → ∀ k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J → ∀ s ∈ J, |s - k * (1 / 4 : ℝ) ^ m| ≤ ym m ^ 2 →
      ‖tip W s (ym m) - tip W (k * (1 / 4 : ℝ) ^ m) (ym m)‖ ≤ L * η * ym m ^ (1 / 32 : ℝ) := by
    intro m hm k hk s hs hst
    have h0 := ym_pos m
    refine (hT s (hJN hs) _ (hJN hk) (ym m) h0 (hyle m hm) hst).trans ?_
    calc L * ym m ^ (-(1 / 32) : ℝ) * siz W (k * (1 / 4 : ℝ) ^ m) (ym m)
        ≤ L * ym m ^ (-(1 / 32) : ℝ) * (η * ym m ^ (1 / 16 : ℝ)) := by gcongr; exact hsz m hm k hk
      _ = L * η * (ym m ^ (-(1 / 32) : ℝ) * ym m ^ (1 / 16 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  have key : ∀ t ∈ J, dist (trace W t) (tip W (κ * (1 / 4 : ℝ) ^ j) (ym j)) ≤ D / 4 := by
    intro t ht
    have hu : ∀ m, ∃ k : ℕ, j ≤ m → (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J ∧ |(k : ℝ) * (1 / 4 : ℝ) ^ m - t| ≤ (1 / 4 : ℝ) ^ m := by
      intro m
      by_cases hm : j ≤ m
      · obtain ⟨k, hk⟩ := grid_near hJ hτ ht (hJN ht).1 hm
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose u hu using hu
    set f : ℕ → ℂ := fun m => tip W (u m * (1 / 4 : ℝ) ^ m) (ym m) with hf
    have hstep : ∀ {m : ℕ}, j ≤ m → dist (f m) (f (m + 1)) ≤ E * η * ym m ^ (1 / 32 : ℝ) := by
      intro m hm
      obtain ⟨p1, p2⟩ := hu m hm
      obtain ⟨q1, q2⟩ := hu (m + 1) (hm.trans (Nat.le_succ m))
      have h0 := ym_pos m
      have hdist : |(u (m + 1) : ℝ) * (1 / 4 : ℝ) ^ (m + 1) - u m * (1 / 4 : ℝ) ^ m| ≤ ym m ^ 2 := by
        rw [ym_sq]
        have h3 := abs_sub_le ((u (m + 1) : ℝ) * (1 / 4 : ℝ) ^ (m + 1)) t (u m * (1 / 4 : ℝ) ^ m)
        rw [abs_sub_comm t] at h3
        have h4 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
        have h5 : 0 < (1 / 4 : ℝ) ^ m := by positivity
        linarith
      have a1 := hLb m hm (u m) p1 _ q1 hdist
      obtain ⟨b1, b2⟩ := hH W hW hW0 (u (m + 1) * (1 / 4 : ℝ) ^ (m + 1)) (ym m) (hJN q1).1 h0
      have b3 := hsz (m + 1) (hm.trans (Nat.le_succ m)) (u (m + 1)) q1
      rw [ym_succ] at b3
      have b4 : (ym m / 2) ^ (1 / 16 : ℝ) ≤ ym m ^ (1 / 32 : ℝ) :=
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_ge h0 (by linarith [hyle m hm]) (by norm_num))
      have a2 : ‖tip W (u (m + 1) * (1 / 4 : ℝ) ^ (m + 1)) (ym m / 2) - tip W (u (m + 1) * (1 / 4 : ℝ) ^ (m + 1)) (ym m)‖ ≤
          A ^ 2 * η * ym m ^ (1 / 32 : ℝ) := by
        refine b1.trans ?_
        calc _ ≤ A * (A * (η * (ym m / 2) ^ (1 / 16 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left b3 (by linarith))) (by linarith)
          _ = A ^ 2 * η * (ym m / 2) ^ (1 / 16 : ℝ) := by ring
          _ ≤ _ := by gcongr
      rw [dist_comm, dist_eq_norm]
      simp only [hf]
      rw [ym_succ]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (tip W (u (m + 1) * (1 / 4 : ℝ) ^ (m + 1)) (ym m)) _).trans ?_
      refine (add_le_add a2 a1).trans (le_of_eq ?_)
      rw [hE]; ring
    have hchain : ∀ n, j ≤ n → dist (f j) (f n) ≤ E * η * S := by
      intro n hn
      refine (dist_le_Ico_sum_of_dist_le hn (d := fun m => E * η * ym m ^ (1 / 32 : ℝ)) fun {m} h _ => hstep h).trans ?_
      rw [← Finset.mul_sum]
      gcongr
      exact hSs.sum_le_tsum _ fun m _ => Real.rpow_nonneg (ym_pos m).le _
    have hlim : Tendsto f atTop (𝓝 (trace W t)) := by
      have h1 : Tendsto (fun m => (u m : ℝ) * (1 / 4 : ℝ) ^ m) atTop (𝓝[Icc 0 N] t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_atTop.2 ⟨j, fun m hm => hJN (hu m hm).1⟩⟩
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
          (eventually_atTop.2 ⟨j, fun m hm => (hu m hm).2⟩)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
      have h2 : Tendsto (fun m => trace W (u m * (1 / 4 : ℝ) ^ m)) atTop (𝓝 (trace W t)) := (hc t (hJN ht)).tendsto.comp h1
      have h3 : Tendsto (fun m => f m - trace W (u m * (1 / 4 : ℝ) ^ m)) atTop (𝓝 0) := by
        have h4 : Tendsto (fun m => C * ym m ^ δ) atTop (𝓝 0) := by
          have := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp tendsto_ym).const_mul C
          rwa [Real.zero_rpow hδ.ne', mul_zero] at this
        refine squeeze_zero_norm' (eventually_atTop.2 ⟨j, fun m hm => ?_⟩) h4
        exact htip _ (hJN (hu m hm).1) (ym m) ⟨ym_pos m, by linarith [hyle m hm]⟩
      simpa using h3.add h2
    have h5 : dist (f j) (trace W t) ≤ E * η * S :=
      le_of_tendsto (tendsto_const_nhds.dist hlim) (eventually_atTop.2 ⟨j, hchain⟩)
    have h6 : dist (f j) (tip W (κ * (1 / 4 : ℝ) ^ j) (ym j)) ≤ E * η := by
      rw [dist_eq_norm]
      refine (hLb j le_rfl κ hτ _ (hu j le_rfl).1 (hshort _ (hu j le_rfl).1 _ hτ).le).trans ?_
      have h7 : ym j ^ (1 / 32 : ℝ) ≤ 1 := Real.rpow_le_one (ym_pos j).le (by linarith [hyle j le_rfl]) (by norm_num)
      calc L * η * ym j ^ (1 / 32 : ℝ) ≤ L * η * 1 := by gcongr
        _ ≤ E * η := by rw [mul_one, hE]; nlinarith [sq_nonneg A]
    have h8 := dist_triangle_left (trace W t) (tip W (κ * (1 / 4 : ℝ) ^ j) (ym j)) (f j)
    linarith
  have := dist_triangle_right (trace W x₁) (trace W x₂) (tip W (κ * (1 / 4 : ℝ) ^ j) (ym j))
  linarith [key x₁ hx₁, key x₂ hx₂]

end CriticalFK.P302
