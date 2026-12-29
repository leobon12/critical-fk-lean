import CriticalFK.S42Statements

/-!
# P450, first part: the kernel identity and one-sided bounds for solutions of (E*)

`integral_kernel`: `∫_0^∞ dx / ((x+β) √x) = π / √β` (antiderivative `(2/√β) arctan √(x/β)`).
For a positive solution `φ` of (E*): `mono`, `sq_lower`, and the comparison bounds `upper`, `lower`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.P450

theorem kernel_both {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => 1 / ((x + β) * √x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * √x) = Real.pi / √β := by
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => 2 / √β * Real.arctan (√x / √β))
      (1 / ((x + β) * √x)) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hsx : 0 < √x := Real.sqrt_pos.2 hx0
    have h := (((Real.hasDerivAt_sqrt hx0.ne').div_const (√β)).arctan).const_mul (2 / √β)
    refine h.congr_deriv ?_
    have e1 : (√x / √β) ^ 2 = x / β := by
      rw [div_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hβ.le]
    rw [e1]
    have e2 : β = √β * √β := (Real.mul_self_sqrt hβ.le).symm
    have h3 : (1 + x / β) = (x + β) / β := by field_simp; ring
    rw [h3]
    have h4 : 0 < x + β := by linarith
    calc 2 / √β * (1 / ((x + β) / β) * (1 / (2 * √x) / √β))
        = β / (√β * √β) * (1 / ((x + β) * √x)) := by field_simp
      _ = _ := by rw [← e2, div_self hβ.ne', one_mul]
  have hc : ContinuousWithinAt (fun x : ℝ => 2 / √β * Real.arctan (√x / √β)) (Ici 0) 0 := by
    have : Continuous (fun x : ℝ => 2 / √β * Real.arctan (√x / √β)) :=
      continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))
    exact this.continuousWithinAt
  have hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((x + β) * √x) := by
    intro x hx
    have hx0 : 0 < x := hx
    positivity
  have ht : Tendsto (fun x : ℝ => 2 / √β * Real.arctan (√x / √β)) atTop
      (𝓝 (2 / √β * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Real.tendsto_sqrt_atTop.atTop_div_const hs)).const_mul _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht]
  simp only [Real.sqrt_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  field_simp

/-- A positive solution of (E*). -/
structure Sol (C : ℝ) (φ : ℝ → ℝ) : Prop where
  C0 : 0 < C
  pos : ∀ β, 0 ≤ β → 0 < φ β
  eq : S42.EStar C φ

variable {C : ℝ} {φ : ℝ → ℝ}

theorem Sol.nonneg (h : Sol C φ) {β : ℝ} (hβ : 0 < β) : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((x + β) * φ x) := by
  intro x hx
  have hx0 : 0 < x := hx
  have := h.pos x hx0.le
  positivity

theorem Sol.zero_le (h : Sol C φ) {β : ℝ} (hβ : 0 ≤ β) : φ 0 ≤ φ β := by
  rcases hβ.eq_or_lt with rfl | hβ
  · exact le_rfl
  rw [(h.eq β hβ).2]
  have := setIntegral_nonneg (μ := volume) measurableSet_Ioi (h.nonneg hβ)
  have := h.C0
  have : 0 ≤ C * β * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) := by positivity
  linarith

theorem Sol.mono (h : Sol C φ) : MonotoneOn φ (Ici 0) := by
  intro b hb b' _ hbb
  have hb0 : 0 ≤ b := hb
  rcases hb0.eq_or_lt with rfl | hb0
  · exact h.zero_le hbb
  have hb' : 0 < b' := hb0.trans_le hbb
  rw [(h.eq b hb0).2, (h.eq b' hb').2, mul_assoc, mul_assoc]
  have hC := h.C0
  have : ∫ x in Ioi (0 : ℝ), b * (1 / ((x + b) * φ x)) ≤ ∫ x in Ioi (0 : ℝ), b' * (1 / ((x + b') * φ x)) := by
    refine setIntegral_mono_on ((h.eq b hb0).1.const_mul _) ((h.eq b' hb').1.const_mul _) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have hp := h.pos x hx0.le
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b * (x + b') ≤ b' * (x + b) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]
  rw [integral_const_mul, integral_const_mul] at this
  gcongr

/-- Integral over `(0,∞)` of a constant on an interval. -/
theorem int_ind {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (k : ℝ) :
    IntegrableOn ((Ioc p q).indicator fun _ => k) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (Ioc p q).indicator (fun _ => k) x = (q - p) * k := by
  have hsub : Ioc p q ⊆ Ioi (0 : ℝ) := fun x hx => hp.trans_lt hx.1
  constructor
  · refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
    simp [hpq]

theorem Sol.sq_lower (h : Sol C φ) {β : ℝ} (hβ : 0 < β) : √(C / 2) * √β ≤ φ β := by
  have hp := h.pos β hβ.le
  have hC := h.C0
  obtain ⟨hi, he⟩ := int_ind le_rfl hβ.le (1 / (2 * β * φ β))
  have h1 : (β - 0) * (1 / (2 * β * φ β)) ≤ ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) := by
    rw [← he]
    refine setIntegral_mono_on hi (h.eq β hβ).1 measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    by_cases hxβ : x ∈ Ioc 0 β
    · rw [indicator_of_mem hxβ]
      have h2 := h.mono (mem_Ici.2 hx0.le) (mem_Ici.2 hβ.le) hxβ.2
      have h3 := h.pos x hx0.le
      have h4 := hxβ.2
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      linarith
    · rw [indicator_of_notMem hxβ]
      exact h.nonneg hβ x hx
  have h5 : C * β * ((β - 0) * (1 / (2 * β * φ β))) ≤ φ β := by
    have h6 := (h.eq β hβ).2
    have h7 := h.pos 0 le_rfl
    have h8 := mul_le_mul_of_nonneg_left h1 (mul_pos hC hβ).le
    linarith
  have h9 : C / 2 * β ≤ φ β ^ 2 := by
    have : C * β * ((β - 0) * (1 / (2 * β * φ β))) = C / 2 * β / φ β := by field_simp; ring
    rw [this, div_le_iff₀ hp] at h5
    nlinarith
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_iff.2 ⟨hp.le, h9⟩

/-- Upper bound from a lower bound `m √x ≤ φ x` for `x > B`, with a gain `d` on `(β, qβ]`. -/
theorem Sol.upper (h : Sol C φ) {B m q d β : ℝ} (hB : 0 ≤ B) (hm : 0 < m) (hq : 1 ≤ q) (hd : 0 ≤ d) (hβ : 0 < β)
    (hBβ : B ≤ β) (hlow : ∀ x, B < x → m * √x ≤ φ x)
    (hgain : ∀ x ∈ Ioc β (q * β), d + 1 / φ x ≤ 1 / (m * √x)) :
    φ β ≤ φ 0 + C * B / φ 0 + Real.pi * C / m * √β - C * β * ((q - 1) / (q + 1) * d) := by
  have hC := h.C0
  have ha := h.pos 0 le_rfl
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hqβ : β ≤ q * β := by nlinarith
  obtain ⟨i1, e1⟩ := kernel_both hβ
  obtain ⟨i2, e2⟩ := int_ind le_rfl hB (1 / (β * φ 0))
  obtain ⟨i3, e3⟩ := int_ind hβ.le hqβ (1 / ((q + 1) * β) * d)
  have i12 : IntegrableOn (fun x : ℝ => 1 / m * (1 / ((x + β) * √x)) +
      (Ioc 0 B).indicator (fun _ => 1 / (β * φ 0)) x) (Ioi 0) := (i1.const_mul _).add i2
  have key : ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) ≤
      1 / m * (Real.pi / √β) + (B - 0) * (1 / (β * φ 0)) - (q * β - β) * (1 / ((q + 1) * β) * d) := by
    rw [← e1, ← e2, ← e3, ← integral_const_mul, ← integral_add (i1.const_mul _) i2,
      ← integral_sub i12 i3]
    refine setIntegral_mono_on (h.eq β hβ).1 (i12.sub i3) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have hsx : 0 < √x := Real.sqrt_pos.2 hx0
    have hpx := h.pos x hx0.le
    by_cases hxB : x ≤ B
    · rw [indicator_of_mem (show x ∈ Ioc 0 B from ⟨hx0, hxB⟩),
        indicator_of_notMem (show x ∉ Ioc β (q * β) from fun hh => absurd hh.1 (by linarith))]
      have h1 : 1 / ((x + β) * φ x) ≤ 1 / (β * φ 0) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := h.zero_le hx0.le
        gcongr
        linarith
      have h2 : 0 ≤ 1 / m * (1 / ((x + β) * √x)) := by positivity
      linarith
    · rw [indicator_of_notMem (show x ∉ Ioc 0 B from fun hh => hxB hh.2)]
      have e4 : 1 / m * (1 / ((x + β) * √x)) = 1 / (x + β) * (1 / (m * √x)) := by field_simp
      have e5 : 1 / ((x + β) * φ x) = 1 / (x + β) * (1 / φ x) := by field_simp
      rw [e4, e5]
      by_cases hxq : x ∈ Ioc β (q * β)
      · rw [indicator_of_mem hxq]
        have h1 := hgain x hxq
        have h2 : 1 / ((q + 1) * β) ≤ 1 / (x + β) := by
          apply one_div_le_one_div_of_le (by positivity)
          have := hxq.2
          linarith
        have h3 : 1 / (x + β) * (d + 1 / φ x) ≤ 1 / (x + β) * (1 / (m * √x)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h2 hd
        linarith
      · rw [indicator_of_notMem hxq]
        have h1 : 1 / φ x ≤ 1 / (m * √x) := one_div_le_one_div_of_le (by positivity) (hlow x (not_le.1 hxB))
        have h3 : 1 / (x + β) * (1 / φ x) ≤ 1 / (x + β) * (1 / (m * √x)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
  rw [(h.eq β hβ).2]
  have h8 := mul_le_mul_of_nonneg_left key (mul_pos hC hβ).le
  have e6 : β / √β = √β := Real.div_sqrt
  have e7 : C * β * (1 / m * (Real.pi / √β) + (B - 0) * (1 / (β * φ 0)) - (q * β - β) * (1 / ((q + 1) * β) * d)) =
      Real.pi * C / m * (β / √β) + C * B / φ 0 - C * β * ((q - 1) / (q + 1) * d) := by
    have : q + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [e7, e6] at h8
  linarith

/-- Lower bound from an upper bound `φ x ≤ M √x` for `x > B`. -/
theorem Sol.lower (h : Sol C φ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hup : ∀ x, B < x → φ x ≤ M * √x) :
    ∃ K, ∀ β, 0 < β → Real.pi * C / M * √β - K ≤ φ β := by
  have hC := h.C0
  have hint : IntegrableOn (fun x : ℝ => 1 / √x) (Ioc 0 B) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := B) (r := -(1 / 2 : ℝ)) (by norm_num))
    refine h1.congr_fun ?_ measurableSet_Ioc
    intro x hx
    simp only
    rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, one_div]
  refine ⟨C / M * ∫ x in Ioc 0 B, 1 / √x, fun β hβ => ?_⟩
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  obtain ⟨i1, e1⟩ := kernel_both hβ
  have i2 : IntegrableOn ((Ioc 0 B).indicator fun x : ℝ => 1 / √x) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn
  have e2 : ∫ x in Ioi (0 : ℝ), (Ioc 0 B).indicator (fun x : ℝ => 1 / √x) x = ∫ x in Ioc 0 B, 1 / √x := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 fun x hx => hx.1]
  have key : 1 / M * (Real.pi / √β) - 1 / (β * M) * ∫ x in Ioc 0 B, 1 / √x ≤
      ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) := by
    rw [← e1, ← e2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine setIntegral_mono_on ((i1.const_mul _).sub (i2.const_mul _)) (h.eq β hβ).1 measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have hsx : 0 < √x := Real.sqrt_pos.2 hx0
    have hpx := h.pos x hx0.le
    by_cases hxB : x ≤ B
    · rw [indicator_of_mem (show x ∈ Ioc 0 B from ⟨hx0, hxB⟩)]
      have h1 : 1 / M * (1 / ((x + β) * √x)) ≤ 1 / (β * M) * (1 / √x) := by
        rw [one_div_mul_one_div, one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have : β * (M * √x) ≤ (x + β) * (M * √x) := by gcongr; linarith
        linarith
      have h2 := h.nonneg hβ x hx
      linarith
    · rw [indicator_of_notMem (show x ∉ Ioc 0 B from fun hh => hxB hh.2), mul_zero, sub_zero, one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := mul_le_mul_of_nonneg_left (hup x (not_le.1 hxB)) (by positivity : 0 ≤ x + β)
      linarith
  rw [(h.eq β hβ).2]
  have ha := h.pos 0 le_rfl
  have h8 := mul_le_mul_of_nonneg_left key (mul_pos hC hβ).le
  have e6 : β / √β = √β := Real.div_sqrt
  have e7 : C * β * (1 / M * (Real.pi / √β) - 1 / (β * M) * ∫ x in Ioc 0 B, 1 / √x) =
      Real.pi * C / M * (β / √β) - C / M * ∫ x in Ioc 0 B, 1 / √x := by
    field_simp
  rw [e7, e6] at h8
  linarith

end CriticalFK.P450
