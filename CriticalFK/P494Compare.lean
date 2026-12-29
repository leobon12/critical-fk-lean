import CriticalFK.P188Limit
import CriticalFK.S09StatementsReservoir
import CriticalFK.S48DefsFinite

/-! P494: the exact local density of the hole and its limit are near, uniformly, if the numbers of the outside are near. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P494
open S03 S48

/-- The density does not feel relative errors of the outside volume. -/
theorem compare_d {ulo uhi : ℝ} (h0 : 0 < ulo) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ u u' x x' : ℝ, u ∈ Icc ulo uhi → u' ∈ Icc ulo uhi → 0 ≤ x → 0 ≤ x' → |u' - u| ≤ θ → |x' - x| ≤ θ * (x + 1) →
      |d u' (1 - x') - d u (1 - x)| < ε := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => d q.1 (1 - q.2)) (Icc ulo uhi ×ˢ Icc 0 4) :=
    (P188.d_continuousOn h0 uhi).mono (prod_mono subset_rfl fun x hx => hx.1)
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min (1 / 3) (r / 8), by positivity, fun u u' x x' hu hu' hx hx' h1 h2 => ?_⟩
  have t1 : min (1 / 3) (r / 8) ≤ 1 / 3 := min_le_left _ _
  have t2 : min (1 / 3) (r / 8) ≤ r / 8 := min_le_right _ _
  have h3 : |x' - x| ≤ 1 / 3 * (x + 1) := h2.trans (by gcongr)
  have h4 : |x' - x| ≤ r / 8 * (x + 1) := h2.trans (by gcongr)
  obtain ⟨h5, h6⟩ := abs_le.1 h3
  by_cases hx2 : x ≤ 2
  · have := hr' (u', x') ⟨hu', hx', by linarith⟩ (u, x) ⟨hu, hx, by linarith⟩ (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · linarith
      · nlinarith)
    rwa [Real.dist_eq] at this
  · rw [not_le] at hx2
    rw [P188.d_of_nonpos (by linarith), P188.d_of_nonpos (by linarith)]
    simpa using hε

theorem B_over : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 / Real.pi)
  rw [mul_zero] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs0 : Real.sqrt n ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [← Real.sqrt_eq_rpow, B]
  field_simp
  rw [pow_two, hs]

/-- The area unit of the disk in the volume unit of the sphere. -/
theorem unit_close {a b : ℝ} (ha : 0 < a) (hab : a < b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (t : ℝ), t ∈ Icc a b → |(k : ℝ) / B n - t| ≤ δ →
      0 < areaUnit k ∧ |1 / (2 * n * areaUnit k) - t ^ 2| ≤ θ := by
  have hb : 0 < b := ha.trans hab
  set m := min (1 / 2) (θ / (100 * (b + 1) ^ 2)) with hm
  have hm0 : 0 < m := by positivity
  set δ := min (min (a / 2) 1) (θ / (4 * (b + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [P188.log_ratio (ulo := a / 2) (uhi := b + 1) (by positivity) hm0, P188.window_large (ulo := a / 2) (by positivity) 2,
    eventually_gt_atTop 0] with n h1 h2 hn k t ht hk
  obtain ⟨hB, hL, hp⟩ := h2
  have d1 : δ ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ θ / (4 * (b + 1)) := min_le_right _ _
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  have hlo : a / 2 ≤ (k : ℝ) / B n := by linarith [ht.1]
  have hhi : (k : ℝ) / B n ≤ b + 1 := by linarith [ht.2]
  have hk2 : 2 ≤ k := hp k hlo
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < v k := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk2
    have := Real.log_pos hk'
    unfold v; positivity
  have hau : 0 < areaUnit k := by unfold areaUnit; positivity
  refine ⟨hau, ?_⟩
  set x : ℝ := (k : ℝ) / B n with hx
  set lam : ℝ := 2 * Real.log k / Real.log n with hlam
  have hl : |lam - 1| ≤ m := h1 k hlo hhi
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have e1 : |x ^ 2 / lam ^ 2 - x ^ 2| ≤ 10 * (b + 1) ^ 2 * m :=
    (P188.scale_error (ulo := a / 2) (uhi := b + 1) (by positivity) hlo hhi (min_le_left _ _) hl).2.2
  have hlp : lam ≠ 0 := by
    intro h0
    have m1 : m ≤ 1 / 2 := min_le_left _ _
    rw [h0] at hl; norm_num at hl; linarith
  have e2 : 1 / (2 * n * areaUnit k) = x ^ 2 / lam ^ 2 := by
    have := P188.unit_change hB hL hk2
    have e : 2 * n * areaUnit k = 8 / Real.pi ^ 2 * (2 * n * v k) := by unfold areaUnit; ring
    rw [e, this, ← hx, ← hlam]
    have := Real.pi_pos.ne'
    field_simp
  rw [e2]
  have e3 : |x ^ 2 - t ^ 2| ≤ θ / 2 := by
    rw [show x ^ 2 - t ^ 2 = (x - t) * (x + t) by ring, abs_mul]
    have ht0 : 0 < t := ha.trans_le ht.1
    have : |x + t| ≤ 2 * (b + 1) := by rw [abs_of_pos (by positivity)]; linarith [ht.2]
    calc |x - t| * |x + t| ≤ θ / (4 * (b + 1)) * (2 * (b + 1)) := by gcongr; exact hk.trans d3
      _ = θ / 2 := by field_simp; ring
  have e4 : 10 * (b + 1) ^ 2 * m ≤ θ / 2 := by
    calc 10 * (b + 1) ^ 2 * m ≤ 10 * (b + 1) ^ 2 * (θ / (100 * (b + 1) ^ 2)) := by gcongr; exact min_le_right _ _
      _ = θ / 10 := by field_simp; ring
      _ ≤ θ / 2 := by linarith
  calc |x ^ 2 / lam ^ 2 - t ^ 2| ≤ |x ^ 2 / lam ^ 2 - x ^ 2| + |x ^ 2 - t ^ 2| := abs_sub_le _ _ _
    _ ≤ θ := by linarith

/-- A volume in the unit of the sphere against an area in the unit of the disk. -/
theorem volume_close {a b : ℝ} (ha : 0 < a) (hab : a < b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (k N : ℕ) (t A : ℝ), t ∈ Icc a b → |(k : ℝ) / B n - t| ≤ δ → 0 ≤ A → |N * areaUnit k - A| ≤ δ →
      0 < areaUnit k ∧ |(N : ℝ) / (2 * n) - t ^ 2 * A| ≤ θ * (t ^ 2 * A + 1) := by
  have hb : 0 < b := ha.trans hab
  set θ₁ := min 1 (θ * a ^ 2) with hθ₁
  have h1 : 0 < θ₁ := by positivity
  obtain ⟨δ, hδ, h⟩ := unit_close ha hab h1
  refine ⟨min δ (θ / (b ^ 2 + 1)), by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn k N t A ht hk hA hN
  obtain ⟨hau, h2⟩ := h k t ht (hk.trans (min_le_left _ _))
  refine ⟨hau, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := ha.trans_le ht.1
  set q := 1 / (2 * n * areaUnit k) with hq
  have e1 : (N : ℝ) / (2 * n) = N * areaUnit k * q := by rw [hq]; field_simp
  have e2 : (N : ℝ) / (2 * n) - t ^ 2 * A = (N * areaUnit k - A) * q + A * (q - t ^ 2) := by rw [e1]; ring
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ b ^ 2 + 1 := by
    have := (abs_le.1 h2).2
    have h3 : t ^ 2 ≤ b ^ 2 := by gcongr; exact ht.2
    linarith [min_le_left 1 (θ * a ^ 2)]
  have ha2 : a ^ 2 ≤ t ^ 2 := by gcongr; exact ht.1
  rw [e2]
  calc |(N * areaUnit k - A) * q + A * (q - t ^ 2)| ≤ |(N * areaUnit k - A) * q| + |A * (q - t ^ 2)| := abs_add_le _ _
    _ = |N * areaUnit k - A| * q + A * |q - t ^ 2| := by rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg hA]
    _ ≤ θ / (b ^ 2 + 1) * (b ^ 2 + 1) + A * (θ * a ^ 2) := by
        gcongr
        · exact hN.trans (min_le_right _ _)
        · exact h2.trans (min_le_right _ _)
    _ = θ * (a ^ 2 * A + 1) := by field_simp; ring
    _ ≤ θ * (t ^ 2 * A + 1) := by gcongr

/-- The ring is negligible. -/
theorem ring_close (b : ℝ) {θ : ℝ} (hθ : 0 < θ) (hb : 0 < b) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) / B n ≤ b → (k : ℝ) / (2 * n) ≤ θ := by
  filter_upwards [B_over.eventually_lt_const (show 0 < θ / b by positivity), P188.window_large one_pos 1, eventually_gt_atTop 0] with n h1 h2 hn k hk
  have hB := h2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hB] at hk
  rw [div_lt_iff₀ hn0] at h1
  rw [div_le_iff₀ (by positivity)]
  have : b * B n ≤ b * (θ / b * n) := by gcongr
  have e : b * (θ / b * n) = θ * n := by field_simp
  nlinarith

theorem sum_bound {θ X Y r₁ r₂ P Q : ℝ} (hθ : 0 < θ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h3 : r₁ ≤ θ / 8) (h4 : r₂ ≤ θ / 8)
    (h5 : |P| ≤ θ / 4 * (X + 1)) (h6 : |Q| ≤ θ / 4 * (Y + 1)) : |(r₁ + r₂) + (P + Q)| ≤ θ * (X + Y + 1) := by
  have q1 := mul_nonneg hθ.le hX
  have q2 := mul_nonneg hθ.le hY
  rw [abs_le] at *
  constructor <;> nlinarith

/-- The perimeter of the hole. -/
theorem perim_close {b δ t s x r : ℝ} (ht0 : 0 < t) (htb : t ≤ b) (hs1 : s ≤ 1) (hδ : δ ≤ 1) (hr : 0 ≤ r) (h1 : |x - t| ≤ δ)
    (h2 : |r - s| ≤ δ) : |r * x - t * s| ≤ (b + 2) * δ := by
  have e : r * x - t * s = r * (x - t) + t * (r - s) := by ring
  have hr2 : r ≤ 2 := by linarith [(abs_le.1 h2).2]
  have hb : 0 ≤ b := ht0.le.trans htb
  rw [e]
  calc _ ≤ |r * (x - t)| + |t * (r - s)| := abs_add_le _ _
    _ = r * |x - t| + t * |r - s| := by rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg hr]
    _ ≤ 2 * δ + b * δ := by gcongr
    _ = _ := by ring

/-- The volume outside of the hole. -/
theorem outside_close {a b : ℝ} (ha : 0 < a) (hab : a < b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (k l N V : ℕ) (t A A' : ℝ), t ∈ Icc a b → |(k : ℝ) / B n - t| ≤ δ → |(l : ℝ) / B n - t| ≤ δ →
      0 ≤ A → |N * areaUnit k - A| ≤ δ → 0 ≤ A' → |V * areaUnit l - A'| ≤ δ →
      |((k + l + N + V : ℕ) : ℝ) / (2 * n) - t ^ 2 * (A + A')| ≤ θ * (t ^ 2 * (A + A') + 1) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨δ₁, hδ₁, h1⟩ := volume_close ha hab (θ := θ / 4) (by positivity)
  refine ⟨min δ₁ 1, by positivity, ?_⟩
  filter_upwards [h1, ring_close (b + 1) (show 0 < θ / 8 by positivity) (by positivity)] with n h1 hr k l N V t A A' ht hk hl hA hN hA' hV
  have d1 : min δ₁ 1 ≤ δ₁ := min_le_left _ _
  have d2 : min δ₁ 1 ≤ 1 := min_le_right _ _
  obtain ⟨-, v1⟩ := h1 k N t A ht (hk.trans d1) hA (hN.trans d1)
  obtain ⟨-, v2⟩ := h1 l V t A' ht (hl.trans d1) hA' (hV.trans d1)
  have r1 := hr k (by linarith [(abs_le.1 hk).2, ht.2])
  have r2 := hr l (by linarith [(abs_le.1 hl).2, ht.2])
  have e : ((k + l + N + V : ℕ) : ℝ) / (2 * n) - t ^ 2 * (A + A') =
      (k / (2 * n) + l / (2 * n)) + ((N / (2 * n) - t ^ 2 * A) + (V / (2 * n) - t ^ 2 * A')) := by push_cast; ring
  rw [e, mul_add (t ^ 2)]
  exact sum_bound hθ (by positivity) (by positivity) (by positivity) (by positivity) r1 r2 v1 v2

/-- **The two densities are near.** -/
theorem density_close (h : CriticalFK.S09.ReservoirLocalLimit) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (k l p N V : ℕ) (t s A A' : ℝ), t ∈ Icc a b → |(k : ℝ) / B n - t| ≤ δ → |(l : ℝ) / B n - t| ≤ δ →
      c ≤ s → s ≤ 1 → |(p : ℝ) / k - s| ≤ δ → 0 ≤ A → |N * areaUnit k - A| ≤ δ → 0 ≤ A' → |V * areaUnit l - A'| ≤ δ →
      (N + p) % 2 = k % 2 → V % 2 = l % 2 →
      |(n : ℝ) * volumeMass p (2 * (n : ℤ) - (k + l + N + V : ℕ)) - d (t * s) (1 - t ^ 2 * (A + A'))| ≤ η := by
  have hb : 0 < b := ha.trans hab
  have hlo : 0 < a * c / 2 := by positivity
  have hlh : a * c / 2 < 2 * (b + 1) + a * c := by linarith
  obtain ⟨θ, hθ, hd⟩ := compare_d (ulo := a * c / 2) (uhi := 2 * (b + 1) + a * c) hlo (half_pos hη)
  obtain ⟨δ₁, hδ₁, h1⟩ := outside_close ha hab hθ
  obtain ⟨g1, -, -⟩ := h _ _ hlo hlh
  set δ := min (min δ₁ (min 1 (a / 2))) (min (a * c / (2 * (b + 2))) (θ / (b + 2))) with hδ
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d5 : δ ≤ a / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have d3 : δ ≤ a * c / (2 * (b + 2)) := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ θ / (b + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by positivity
  clear_value δ
  have hu2 : (b + 2) * δ ≤ a * c / 2 := by
    calc (b + 2) * δ ≤ (b + 2) * (a * c / (2 * (b + 2))) := by gcongr
      _ = _ := by field_simp
  have hu3 : (b + 2) * δ ≤ θ := by
    calc (b + 2) * δ ≤ (b + 2) * (θ / (b + 2)) := by gcongr
      _ = _ := by field_simp
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [h1, g1 (η / 2) (half_pos hη), P188.window_large (ulo := a / 2) (by positivity) 1] with
    n h1 g1 hw k l p N V t s A A' ht hk hl hcs hs1 hp hA hN hA' hV hpar hpar'
  have ht0 : 0 < t := ha.trans_le ht.1
  have hkpos : 1 ≤ k := hw.2.2 k (by linarith [(abs_le.1 hk).1, ht.1])
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hu := perim_close ht0 ht.2 hs1 d2 (by positivity) hk hp
  have e1 : (p : ℝ) / k * (k / B n) = p / B n := by field_simp
  rw [e1] at hu
  have hts : a * c ≤ t * s := mul_le_mul ht.1 hcs hc.le ht0.le
  have hts2 : t * s ≤ b := (mul_le_of_le_one_right ht0.le hs1).trans ht.2
  have hac : 0 < a * c := mul_pos ha hc
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hu' : (p : ℝ) / B n ∈ Icc (a * c / 2) (2 * (b + 1) + a * c) := ⟨by linarith, by linarith⟩
  have hx := h1 k l N V t A A' ht (hk.trans d1) (hl.trans d1) hA (hN.trans d1) hA' (hV.trans d1)
  have key := hd (t * s) (p / B n) (t ^ 2 * (A + A')) (((k + l + N + V : ℕ) : ℝ) / (2 * n)) ⟨by linarith, by linarith⟩ hu' (by positivity)
    (by positivity) (hu.trans hu3) hx
  have key2 := g1 p (k + l + N + V) hu'.1 hu'.2 (by omega)
  exact (abs_sub_le _ (d (p / B n) (1 - ((k + l + N + V : ℕ) : ℝ) / (2 * n))) _).trans (by linarith)

end CriticalFK.P494
