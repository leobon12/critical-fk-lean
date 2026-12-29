import CriticalFK.P390Const
import CriticalFK.P390Hit

/-! P390: U10.6-tilt, without hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- Uniform direct killing on finitely many states. -/
theorem kill_bound {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, 0 < p → ∑' q : ℕ+, Q p q < 1) (p₀ : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ p : ℕ, p ≠ 0 → p ≤ p₀ →
      ENNReal.ofReal κ ≤ 1 - ∑' q : ℕ+, Q p q := by
  induction p₀ with
  | zero => exact ⟨1, one_pos, le_rfl, fun p hp h => absurd (Nat.le_zero.1 h) hp⟩
  | succ n ih =>
    obtain ⟨κ, h0, h1, h⟩ := ih
    have hpos : 0 < 1 - ∑' q : ℕ+, Q (n + 1) q := tsub_pos_of_lt (hQ _ n.succ_pos)
    have hfin : 1 - ∑' q : ℕ+, Q (n + 1) q ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    refine ⟨min κ (1 - ∑' q : ℕ+, Q (n + 1) q).toReal,
      lt_min h0 (ENNReal.toReal_pos hpos.ne' hfin), (min_le_left _ _).trans h1, fun p hp hpn => ?_⟩
    rcases Nat.lt_or_ge n p with hlt | hge
    · obtain rfl : p = n + 1 := by omega
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hfin).le
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h p hp hge)

/-- U10.6-tilt with the last clause for the cemetery at one time; `C₀ = 1`. -/
theorem tilt_core {Q : ℕ → ℕ → ℝ≥0∞} (hQ : LogKernelContract Q) :
    ∃ θ₀ c₀ : ℝ, 0 < θ₀ ∧ 0 < c₀ ∧ ∀ θ ∈ Ioo 0 θ₀, ∃ p₀ : ℕ, ∃ c C lam r : ℝ,
      0 < c ∧ 0 < C ∧ 0 < lam ∧ r < 1 ∧
      (∀ p ≥ p₀, 1 < tiltNormalizer Q θ p ∧ c₀ * θ ≤ logMoment (tiltedKernel Q θ) p 1 ∧
        (∑' q : ℕ+, tiltedKernel Q θ p q *
          ENNReal.ofReal (Real.exp (-lam * Real.log ((q : ℝ) / p)))) ≤ ENNReal.ofReal r) ∧
      (∀ P ≥ 1, ∀ k p, InPerimeterBand P k p → ENNReal.ofReal (c * Real.exp (-1 * θ * k)) ≤
        hit (upperTransition Q P) ⌈C * (k + 1 : ℝ)⌉₊ p) := by
  obtain ⟨θ₀, c₀, B, h1, h2, hB, H⟩ := constants hQ
  have hrow : ∀ p, ∑' q : ℕ+, Q p q ≤ 1 := fun p => (hQ.1 p).2
  refine ⟨θ₀, c₀, h1, h2, fun θ hθ => ?_⟩
  obtain ⟨p₀, lam, r, d, hp₀, hl, hr, hd, K⟩ := H θ hθ
  have hθ0 : 0 < θ := hθ.1
  obtain ⟨κ, hκ, hκ1, hkill⟩ := kill_bound hQ.2.1 p₀
  set e : ℝ := min (1 / 4) (d / B) with he
  have he0 : 0 < e := by positivity
  have he4 : e ≤ 1 / 4 := min_le_left _ _
  have heB : e * B ≤ d := by
    have : e ≤ d / B := min_le_right _ _
    rwa [le_div_iff₀ hB] at this
  have hL : 0 < Real.log (1 + d) := Real.log_pos (by linarith)
  have hE : 0 ≤ Real.log (1 / e) :=
    Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  refine ⟨p₀, 2 * κ * e * Real.exp (-θ), (θ + Real.log (1 / e)) / Real.log (1 + d), lam, r,
    by positivity, by positivity, hl, hr, fun p hp => ?_, fun P hP k p hband => ?_⟩
  · obtain ⟨hs, hlam, hZ, -, hN, hS⟩ := K p hp
    have hp0 : 0 < p := hp₀.trans hp
    have hs1 := hs θ (by rw [abs_of_pos hθ0]; linarith)
    have hZ0 : 0 < Zr Q θ p := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [normalizer_eq hrow hp0 hs1, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff hZ0).2 (by linarith)
    · rw [tilted_mean hrow hp0 hs1 hZ0.le, le_div_iff₀ hZ0]; exact hN
    · rw [tilted_neg hrow hp0 hs1 (hs _ hlam) hZ0]
      exact ENNReal.ofReal_le_ofReal (by rwa [div_le_iff₀ hZ0])
  · obtain ⟨hp, hlo, hup⟩ := hband
    have hP0 : 0 < P := by linarith
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpP : (p : ℝ) ≤ P := hup.trans (mul_le_of_le_one_right hP0.le
      (Real.exp_le_one_iff.2 (by linarith)))
    set n := ⌈(θ + Real.log (1 / e)) / Real.log (1 + d) * (k + 1 : ℝ)⌉₊ with hn
    have hmain := hit_lower hrow hd he0 heB hκ hκ1 hθ0 hkill
      (fun p hp => (K p hp.le).1 θ (by rw [abs_of_pos hθ0]; linarith))
      (fun p hp => (K p hp.le).1 (2 * θ) (by rw [abs_of_pos (by positivity)]))
      (fun p hp => (K p hp.le).2.2.1) (fun p hp => (K p hp.le).2.2.2.1) hP0 n p hp.ne' hpP
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmain
    set y := Real.exp (θ * Real.log ((p : ℝ) / P)) with hy
    set w := Real.exp (-θ * (k + 1 : ℝ)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ0.le
      (Real.log_nonpos (by positivity) (by rwa [div_le_one hP0])))
    have hyw : w ≤ y := by
      refine Real.exp_le_exp.2 ?_
      have : -(k + 1 : ℝ) ≤ Real.log ((p : ℝ) / P) := by
        rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hP0]; linarith
      nlinarith
    have hρ : (1 / (1 + d)) ^ n * (1 / (4 * e)) ≤ w / 4 := by
      have hnL : (θ + Real.log (1 / e)) * (k + 1 : ℝ) ≤ n * Real.log (1 + d) := by
        have := Nat.le_ceil ((θ + Real.log (1 / e)) / Real.log (1 + d) * (k + 1 : ℝ))
        rw [← hn, div_mul_eq_mul_div, div_le_iff₀ hL] at this
        exact this
      have h3 : (1 / (1 + d)) ^ n = Real.exp (-(n * Real.log (1 + d))) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith), one_div, inv_pow]
      have h4 : 1 / (4 * e) = Real.exp (Real.log (1 / e)) / 4 := by
        rw [Real.exp_log (by positivity)]; field_simp
      rw [h3, h4, ← mul_div_assoc, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
      nlinarith
    have hy0 : 0 < y := Real.exp_pos _
    have hey : e * y ^ 2 ≤ y / 4 := by
      calc _ = e * (y * y) := by ring
        _ ≤ 1 / 4 * (y * 1) := by gcongr
        _ = _ := by ring
    have hwk : 2 * κ * e * Real.exp (-θ) * Real.exp (-1 * θ * k) = κ * (4 * e) * (w / 2) := by
      rw [hw, show -θ * (k + 1 : ℝ) = -θ + -1 * θ * k by ring, Real.exp_add]; ring
    rw [hwk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

theorem U10_6_tilt_of : CriticalFK.S19.U10_6_tilt := by
  intro Q hQ
  obtain ⟨θ₀, c₀, h1, h2, H⟩ := tilt_core hQ
  refine ⟨θ₀, 1, c₀, h1, one_pos, h2, fun θ hθ => ?_⟩
  obtain ⟨p₀, c, C, lam, r, hc, hC, hl, hr, hA, hB⟩ := H θ hθ
  exact ⟨p₀, c, C, lam, r, hc, hC, hl, hr, hA, fun P hP k p hb => (hB P hP k p hb).trans
    (hit_le_spine (upper_stochastic (fun p => (hQ.1 p).2) P) le_rfl p)⟩

end CriticalFK.P390
