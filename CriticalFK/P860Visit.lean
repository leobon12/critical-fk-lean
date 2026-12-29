import QuantumZipper.Proofs.RS.TraceMain
import CriticalFK.P860Step
import CriticalFK.P302VarKey
import InteractingSLE.Spec.Ito.ExhaustMart

/-!
# P860: the forward flow of one point near the tip

`f_t(w)` visits the disc of radius `y/8` round `iy` at few mesh times of the mesh `y²/4`, if the driver is Hölder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory QuantumZipper CriticalFK.P302

namespace CriticalFK.P860

variable {W : ℝ → ℝ} {w : ℂ} {u : ℝ → ℂ} {T : ℝ}

/-- The imaginary part of a solution. -/
theorem sol_im_eq (hu : IsForwardSol W w T u) (hw : 0 < w.im) (hW : Continuous W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    u t - u s = -((W t - W s : ℝ) : ℂ) + ∫ r in s..t, 2 / u r := by
  have hc : ContinuousOn (fun r => 2 / u r) (Icc 0 T) := continuousOn_const.div hu.1 fun r hr => (hu.2 r hr).1
  have hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable (fun r => 2 / u r) volume a b := fun a b ha hab hb =>
    (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  rw [(hu.2 t ⟨hs.trans hst, ht⟩).2, (hu.2 s ⟨hs, hst.trans ht⟩).2,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s le_rfl hs (hst.trans ht)) (hi s t hs hst ht)]
  push_cast; ring

theorem sol_step (hu : IsForwardSol W w T u) (hw : 0 < w.im) (hW : Continuous W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {c : ℝ} (hc : 0 < c) (hcu : ∀ r ∈ Icc s t, c ≤ ‖u r‖) : ‖u t - u s‖ ≤ |W t - W s| + 2 / c * (t - s) := by
  rw [sol_im_eq hu hw hW hs hst ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / c) fun r hr => ?_).trans ?_
    · rw [uIoc_of_le hst] at hr
      rw [norm_div, Complex.norm_two]
      exact div_le_div_of_nonneg_left (by norm_num) hc (hcu r ⟨hr.1.le, hr.2⟩)
    · rw [abs_of_nonneg (by linarith)]

/-- The height decreases at least with the speed given by an upper bound of the solution. -/
theorem sol_im_step (hu : IsForwardSol W w T u) (hw : 0 < w.im) (hW : Continuous W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hcu : ∀ r ∈ Icc s t, c ≤ (u r).im) (hCu : ∀ r ∈ Icc s t, ‖u r‖ ≤ C) :
    (u t).im ≤ (u s).im - 2 * c / C ^ 2 * (t - s) := by
  have h1 := congrArg Complex.im (sol_im_eq hu hw hW hs hst ht)
  have hcn : ContinuousOn (fun r => 2 / u r) (Icc s t) :=
    (continuousOn_const.div hu.1 fun r hr => (hu.2 r hr).1).mono (Icc_subset_Icc hs ht)
  have hi : IntervalIntegrable (fun r => 2 / u r) volume s t := (hcn.mono (by rw [uIcc_of_le hst])).intervalIntegrable
  have h2 : (∫ r in s..t, 2 / u r).im = ∫ r in s..t, (2 / u r).im := by
    have := Complex.imCLM.intervalIntegral_comp_comm hi
    simpa using this.symm
  have hi' : IntervalIntegrable (fun r => (2 / u r).im) volume s t :=
    ((Complex.continuous_im.comp_continuousOn hcn).mono (by rw [uIcc_of_le hst])).intervalIntegrable
  have h3 : ∫ r in s..t, (2 / u r).im ≤ ∫ _r in s..t, -(2 * c / C ^ 2) := by
    refine intervalIntegral.integral_mono_on hst hi' intervalIntegrable_const fun r hr => ?_
    have h4 := hcu r hr
    have h5 := hCu r hr
    have h6 : 0 < Complex.normSq (u r) := Complex.normSq_pos.2 fun h => by rw [h] at h4; simp at h4; linarith
    have h7 : Complex.normSq (u r) ≤ C ^ 2 := by rw [Complex.normSq_eq_norm_sq]; gcongr
    have e : (2 / u r).im = -(2 * (u r).im / Complex.normSq (u r)) := by simp [Complex.div_im]
    rw [e, neg_le_neg_iff]
    calc 2 * c / C ^ 2 ≤ 2 * c / Complex.normSq (u r) := by gcongr
      _ ≤ _ := by gcongr
  rw [Complex.add_im, h2] at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
  simp at h1
  nlinarith

/-- A visit at two times whose distance is at least `τ`. -/
theorem visit_drop (hW : Continuous W) (hw : 0 < w.im) (hu : IsForwardSol W w T u) {y τ : ℝ} (hy : 0 < y) (hτ : 0 < τ) (hτy : τ ≤ y ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s + τ ≤ t) (ht : t ≤ T) (hosc : ∀ r ∈ Icc s (s + τ), |W r - W s| ≤ y)
    (hvs : ‖u s - y * Complex.I‖ ≤ y / 8) (hvt : ‖u t - y * Complex.I‖ ≤ y / 8) :
    (u t).im ≤ (u s).im - τ / (20 * y) := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) T, 0 < (u r).im := fun r hr => by
    have h := InteractingSLE.Ito.im_fwdMap_pos_of_continuousOn (W := W) (hr.1.trans hr.2) hW.continuousOn hw ⟨u, hu⟩ hr
    rwa [fwdMap_eq hW hw hu hr] at h
  have hanti : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, a ≤ b → (u b).im ≤ (u a).im := fun a ha b hb hab => by
    have h := InteractingSLE.Ito.antitoneOn_im_fwdMap_of_continuousOn (W := W) (ha.1.trans ha.2) hW.continuousOn hw ⟨u, hu⟩ ha hb hab
    simp only [fwdMap_eq hW hw hu ha, fwdMap_eq hW hw hu hb] at h
    exact h
  have him : ∀ {z : ℂ}, ‖z - y * Complex.I‖ ≤ y / 8 → 7 / 8 * y ≤ z.im ∧ ‖z‖ ≤ 9 / 8 * y := fun {z} hz => by
    have h1 := (Complex.abs_im_le_norm (z - y * Complex.I)).trans hz
    simp at h1
    have h2 := norm_sub_norm_le z (y * Complex.I)
    simp [abs_of_pos hy] at h2
    exact ⟨by linarith [(abs_le.1 h1).1], by linarith⟩
  have h1 := (him hvt).1
  have hsT : s + τ ≤ T := hst.trans ht
  have hlow : ∀ r ∈ Icc s (s + τ), 7 / 8 * y ≤ (u r).im := fun r hr =>
    h1.trans (hanti r ⟨hs.trans hr.1, hr.2.trans hsT⟩ t ⟨by linarith, ht⟩ (hr.2.trans hst))
  have hup : ∀ r ∈ Icc s (s + τ), ‖u r‖ ≤ 5 * y := by
    intro r hr
    have h2 := sol_step hu hw hW hs hr.1 (hr.2.trans hsT) (c := 7 / 8 * y) (by positivity) fun q hq =>
      (hlow q ⟨hq.1, hq.2.trans hr.2⟩).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have h3 : 2 / (7 / 8 * y) * (r - s) ≤ 16 / 7 * y := by
      have : 2 / (7 / 8 * y) * (r - s) ≤ 2 / (7 / 8 * y) * y ^ 2 := by gcongr; linarith [hr.2]
      refine this.trans (le_of_eq ?_)
      field_simp; norm_num
    have h4 := hosc r hr
    have h5 := norm_sub_norm_le (u r) (u s)
    linarith [(him hvs).2]
  have h2 := sol_im_step hu hw hW hs (by linarith : s ≤ s + τ) hsT (c := 7 / 8 * y) (C := 5 * y) (by positivity) (by positivity) hlow hup
  have h3 := hanti (s + τ) ⟨by linarith, hsT⟩ t ⟨by linarith, ht⟩ hst
  have h4 : τ / (20 * y) ≤ 2 * (7 / 8 * y) / (5 * y) ^ 2 * (s + τ - s) := by
    rw [add_sub_cancel_left]
    have : 2 * (7 / 8 * y) / (5 * y) ^ 2 * τ = 7 / 100 * (τ / y) := by field_simp; norm_num
    rw [this, show τ / (20 * y) = 1 / 20 * (τ / y) by field_simp]
    have : 0 ≤ τ / y := by positivity
    linarith
  linarith

/-- **Few visits**: `S k` is a time within `4^{-m}` of the mesh time `k 4^{-m}`. -/
theorem card_visits (hW : Continuous W) {N : ℕ} (hol : Hol W N) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ w : ℂ, 0 < w.im →
    ∀ (F : Finset ℕ) (S : ℕ → ℝ), (∀ k ∈ F, S k ∈ Icc (0 : ℝ) N ∧ |(k : ℝ) * (1 / 4 : ℝ) ^ m - S k| ≤ (1 / 4 : ℝ) ^ m ∧
      (∃ u, IsForwardSol W w (S k) u) ∧ ‖fwdMap W (S k) w - ym m * Complex.I‖ ≤ ym m / 8) →
      (F.card : ℝ) ≤ C * ym m ^ (-(1 / 128) : ℝ) := by
  classical
  -- the exponent `1/2 - 1/1024`
  obtain ⟨Ch, hCh, hC⟩ := hol (1 / 2 - 1 / 1024) (by norm_num)
  set c : ℝ := 1 / (4 * (1 + Ch) ^ 4) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 4 := by
    rw [hc]; apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ 1 + Ch) (n := 4)]
  refine ⟨3 * (45 / c + 1), by positivity, fun m hm w hw F S hF => ?_⟩
  set y := ym m with hy
  have hy0 : 0 < y := ym_pos m
  have hy1 : y ≤ 1 / 2 := ym_le hm
  set τ : ℝ := c * y ^ (2 + 1 / 128 : ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hyy : y ^ (2 + 1 / 128 : ℝ) ≤ y ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hy0 (by linarith) (by norm_num)
  have h4m : (1 / 4 : ℝ) ^ m = y ^ 2 / 4 := by rw [hy, ym_sq]; ring
  have hτm : τ ≤ (1 / 4 : ℝ) ^ m := by
    rw [h4m]
    calc τ ≤ 1 / 4 * y ^ 2 := by rw [hτ]; gcongr
      _ = _ := by ring
  have hτy : τ ≤ y ^ 2 := hτm.trans (by rw [h4m]; nlinarith [sq_nonneg y])
  -- small oscillation
  have hosc : ∀ s, 0 ≤ s → ∀ r ∈ Icc s (s + τ), r ≤ N → |W r - W s| ≤ y := by
    intro s hs r hr hrN
    have h1 := hC r ⟨hs.trans hr.1, hrN⟩ s ⟨hs, hr.1.trans hrN⟩ (by
      rw [abs_of_nonneg (by linarith [hr.1])]; nlinarith [hr.2])
    refine h1.trans ?_
    rw [abs_of_nonneg (by linarith [hr.1])]
    have h2 : (r - s) ^ (1 / 2 - 1 / 1024 : ℝ) ≤ τ ^ (1 / 2 - 1 / 1024 : ℝ) :=
      Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
    have h3 : τ ^ (1 / 2 - 1 / 1024 : ℝ) ≤ 1 / (1 + Ch) * y := by
      rw [hτ, Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul hy0.le]
      have h4 : c ^ (1 / 2 - 1 / 1024 : ℝ) ≤ 1 / (1 + Ch) := by
        have h5 : c ≤ (1 / (1 + Ch)) ^ (4 : ℝ) := by
          rw [hc, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]
          push_cast
          apply one_div_le_one_div_of_le (by positivity)
          have : 0 ≤ (1 + Ch) ^ 4 := by positivity
          linarith
        have h6 : (1 / (1 + Ch) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        calc c ^ (1 / 2 - 1 / 1024 : ℝ) ≤ ((1 / (1 + Ch)) ^ (4 : ℝ)) ^ (1 / 2 - 1 / 1024 : ℝ) :=
              Real.rpow_le_rpow hc0.le h5 (by norm_num)
          _ = (1 / (1 + Ch)) ^ ((4 : ℝ) * (1 / 2 - 1 / 1024)) := by rw [← Real.rpow_mul (by positivity)]
          _ ≤ (1 / (1 + Ch)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) h6 (by norm_num)
          _ = _ := Real.rpow_one _
      have h7 : y ^ ((2 + 1 / 128 : ℝ) * (1 / 2 - 1 / 1024)) ≤ y := by
        conv_rhs => rw [← Real.rpow_one y]
        exact Real.rpow_le_rpow_of_exponent_ge hy0 (by linarith) (by norm_num)
      gcongr
    calc Ch * (r - s) ^ (1 / 2 - 1 / 1024 : ℝ) ≤ Ch * (1 / (1 + Ch) * y) := by gcongr; exact h2.trans h3
      _ = Ch / (1 + Ch) * y := by ring
      _ ≤ 1 * y := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = y := one_mul y
  -- the height at the visits, in units of `τ/(20y)`
  set g : ℕ → ℕ := fun k => ⌊(fwdMap W (S k) w).im / (τ / (20 * y))⌋₊ with hg
  have hq0 : 0 < τ / (20 * y) := by positivity
  have hsep : ∀ k ∈ F, ∀ k' ∈ F, k + 3 ≤ k' → g k' < g k := by
    intro k hk k' hk' hkk
    obtain ⟨a1, a2, a3, a4⟩ := hF k hk
    obtain ⟨b1, b2, ⟨u, hu⟩, b4⟩ := hF k' hk'
    have h1 : S k + τ ≤ S k' := by
      have h2 := (abs_le.1 a2).1
      have h3 := (abs_le.1 b2).2
      have h4 : ((k : ℝ) + 3) * (1 / 4 : ℝ) ^ m ≤ k' * (1 / 4 : ℝ) ^ m := by gcongr; exact_mod_cast hkk
      linarith
    have hkT : S k ∈ Icc 0 (S k') := ⟨a1.1, by linarith⟩
    rw [fwdMap_eq hW hw hu hkT] at a4
    rw [fwdMap_eq hW hw hu ⟨b1.1, le_rfl⟩] at b4
    have h2 := visit_drop hW hw hu hy0 hτ0 hτy a1.1 h1 le_rfl (fun r hr => hosc _ a1.1 r hr (by linarith [hr.2, b1.2])) a4 b4
    simp only [hg]
    rw [fwdMap_eq hW hw hu hkT, fwdMap_eq hW hw hu ⟨b1.1, le_rfl⟩]
    have hpos : 0 ≤ (u (S k')).im := by
      have h := (Complex.abs_im_le_norm (u (S k') - y * Complex.I)).trans b4
      simp at h
      linarith [(abs_le.1 h).1]
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    rw [le_div_iff₀ hq0]
    have h3 : ((⌊(u (S k')).im / (τ / (20 * y))⌋₊ : ℕ) : ℝ) * (τ / (20 * y)) ≤ (u (S k')).im :=
      (le_div_iff₀ hq0).1 (Nat.floor_le (by positivity))
    push_cast
    linarith
  have hcard := Finset.card_le_mul_card_image (f := g) F 3 (by
    intro b _
    by_cases hne : (F.filter fun k => g k = b).Nonempty
    · set a := (F.filter fun k => g k = b).min' hne with ha
      have h1 : (F.filter fun k => g k = b) ⊆ Finset.Icc a (a + 2) := by
        intro k hk
        refine Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hk, ?_⟩
        by_contra hlt
        have h2 := Finset.mem_filter.1 ((F.filter fun k => g k = b).min'_mem hne)
        have h3 := Finset.mem_filter.1 hk
        have h4 := hsep a h2.1 k h3.1 (by omega)
        rw [h3.2, h2.2] at h4
        exact lt_irrefl _ h4
      refine (Finset.card_le_card h1).trans ?_
      rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp)
  have hY : 9 / 8 * y / (τ / (20 * y)) ≤ 45 / c * y ^ (-(1 / 128) : ℝ) / 2 := by
    have h1 : y ^ (2 + 1 / 128 : ℝ) * y ^ (-(1 / 128) : ℝ) = y ^ 2 := by
      rw [← Real.rpow_add hy0, ← Real.rpow_two]; norm_num
    have h2 : 0 < y ^ (2 + 1 / 128 : ℝ) := by positivity
    rw [hτ, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 45 / c * y ^ (-(1 / 128) : ℝ) / 2 * (c * y ^ (2 + 1 / 128 : ℝ)) = 45 / 2 * (y ^ (2 + 1 / 128 : ℝ) * y ^ (-(1 / 128) : ℝ)) := by
      field_simp
    rw [this, h1]
    nlinarith
  have himg : ((F.image g).card : ℝ) ≤ 45 / c * y ^ (-(1 / 128) : ℝ) / 2 + 1 := by
    have h1 : F.image g ⊆ Finset.range (⌊9 / 8 * y / (τ / (20 * y))⌋₊ + 1) := by
      intro b hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_))
      gcongr
      have h := (Complex.abs_im_le_norm _).trans (hF k hk).2.2.2
      simp at h
      linarith [(abs_le.1 h).2]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    have h3 : ((F.image g).card : ℝ) ≤ (⌊9 / 8 * y / (τ / (20 * y))⌋₊ : ℝ) + 1 := by exact_mod_cast h2
    linarith [Nat.floor_le (show 0 ≤ 9 / 8 * y / (τ / (20 * y)) by positivity)]
  have hone : 1 ≤ y ^ (-(1 / 128) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 (by linarith) (by norm_num)
  have h5 : (F.card : ℝ) ≤ 3 * ((F.image g).card : ℝ) := by exact_mod_cast hcard
  have h6 : 0 < 45 / c := by positivity
  nlinarith

end CriticalFK.P860
