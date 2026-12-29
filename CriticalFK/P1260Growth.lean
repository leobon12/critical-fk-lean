import CriticalFK.P1260Climb
import CriticalFK.P1260Sum
import CriticalFK.P322Ratios
import CriticalFK.P70Units
import CriticalFK.I01StatementsMetric

/-! P1260: the metric unit `b n` grows like a power of the perimeter unit, so the bounded numbers
of links at all bands together are negligible. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1260
open I01

/-- Links, one per visited place, with degree bound of order `log`. -/
theorem links_small {A' A C δ σ c₀ ε : ℝ} (hA' : 0 < A') (hA : 0 < A) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hσ : δ < σ) (hc : 0 < c₀) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ,
      (D : ℝ) ≤ A' * Real.log (n+1) →
      linkCost D + A * linkCost D * ((Real.log (C * perimeterUnit n) + 1) * (C * perimeterUnit n) ^ δ) ≤
        ε * (c₀ * perimeterUnit n ^ σ) := by
  have hU : Tendsto (fun n => perimeterUnit n) atTop atTop :=
    P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  set s := (σ-δ)/4 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have h1 : ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ s := by
    filter_upwards [(isLittleO_log_rpow_atTop hs0).bound one_pos, eventually_ge_atTop 1] with u hu h1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
    exact hu
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log (n+1) ≤ 3 * Real.log (perimeterUnit n) := by
    have h := P322.log_B.comp (tendsto_add_atTop_nat 1)
    filter_upwards [h.eventually_const_lt (show (1/3:ℝ) < 1/2 by norm_num),
      eventually_ge_atTop 1] with n hn h1
    have h3 : 0 < Real.log ((n+1 : ℕ) : ℝ) := Real.log_pos (by push_cast; exact_mod_cast (by omega : 1 < n+1))
    simp only [Function.comp] at hn
    rw [lt_div_iff₀ h3] at hn
    push_cast at hn h3
    change _ ≤ 3 * Real.log (S03.B (n+1))
    linarith
  set Q := (24 * A' + 20) + A * (24 * A' + 20) * ((Real.log C + 2) * C ^ δ) with hQ
  have hL : 0 ≤ Real.log C := Real.log_nonneg hC
  have hQ0 : 0 < Q := by
    have : 0 ≤ C ^ δ := Real.rpow_nonneg (by linarith) _
    positivity
  have h3 : ∀ᶠ u : ℝ in atTop, Q / (ε * c₀) ≤ u ^ (2*s) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  filter_upwards [hU.eventually h1, hU.eventually h3, h2, hU.eventually_ge_atTop 1] with n h1 h3 h2 hu D hD
  set u := perimeterUnit n
  have hu0 : 0 < u := by linarith
  have hp1 : 1 ≤ u ^ s := Real.one_le_rpow hu hs0.le
  have hpd : 1 ≤ u ^ δ := Real.one_le_rpow hu hδ.le
  have hD' : linkCost D ≤ (24 * A' + 20) * u ^ s := by
    have h4 : (D:ℝ) ≤ A' * (3 * u ^ s) := hD.trans (by gcongr; linarith)
    unfold linkCost
    nlinarith
  have hD0 : 0 ≤ linkCost D := by unfold linkCost; positivity
  have hlog : Real.log (C*u) + 1 ≤ (Real.log C + 2) * u ^ s := by
    rw [Real.log_mul (by linarith) hu0.ne']
    nlinarith
  have hlog0 : 0 ≤ Real.log (C*u) + 1 := by
    have := Real.log_nonneg (show 1 ≤ C*u by nlinarith)
    linarith
  have hCu : (C*u)^δ = C^δ * u^δ := Real.mul_rpow (by linarith) hu0.le
  have hC0 : 0 ≤ C ^ δ := Real.rpow_nonneg (by linarith) _
  have e1 : u ^ σ = u ^ (2*s) * (u ^ s * u ^ s * u ^ δ) := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    congr 1; rw [hs]; ring
  have hX : 0 < u ^ s * u ^ s * u ^ δ := by positivity
  calc _ ≤ (24 * A' + 20) * u ^ s + A * ((24 * A' + 20) * u ^ s) *
        (((Real.log C + 2) * u ^ s) * (C^δ * u^δ)) := by rw [hCu]; gcongr
    _ ≤ Q * (u ^ s * u ^ s * u ^ δ) := by
        have h5 : u ^ s ≤ u ^ s * u ^ s * u ^ δ := by
          have : 1 ≤ u ^ s * u ^ δ := one_le_mul_of_one_le_of_one_le hp1 hpd
          nlinarith
        have h6 : (24 * A' + 20) * u ^ s ≤ (24 * A' + 20) * (u ^ s * u ^ s * u ^ δ) := by gcongr
        rw [hQ]
        nlinarith
    _ ≤ (ε * c₀ * u ^ (2*s)) * (u ^ s * u ^ s * u ^ δ) := by
        refine mul_le_mul_of_nonneg_right ?_ hX.le
        rw [div_le_iff₀ (by positivity)] at h3
        linarith
    _ = _ := by rw [e1]; ring

/-- The metric unit is at least a power of the perimeter unit. -/
theorem unit_growth (h : E9_13_actual) : ∃ σ > (0:ℝ), ∃ c₀ > (0:ℝ), ∀ᶠ n in atTop,
    c₀ * perimeterUnit n ^ σ ≤ b n := by
  obtain ⟨ξ, D, hD⟩ := S02.criticalMetricExists_proved
  obtain ⟨hg, ht⟩ := h ξ D hD
  have hx : 0 < ξ.val := ξ.2
  have hpos : ∀ j, 0 < A j := fun j => S18.A_pos ..
  obtain ⟨K, hK, hb⟩ := S18.powerGrowth_at_one A ξ.val (ξ.val/2) hg (half_pos hx) (half_lt_self hx)
  refine ⟨ξ.val/2, half_pos hx, A 0 / K, div_pos (hpos 0) hK, ?_⟩
  have hU : Tendsto (fun n => perimeterUnit n) atTop atTop :=
    P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hU.eventually_ge_atTop 1] with n hP
  have hs : 0 < S18.scale A (perimeterUnit n) := hpos _
  have hp : 0 < perimeterUnit n ^ (ξ.val/2) := Real.rpow_pos_of_pos (by linarith) _
  have h2 := hb _ hP
  rw [one_div, Real.inv_rpow (by linarith), div_le_iff₀ hs, ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ hp] at h2
  change _ ≤ S18.scale A (perimeterUnit n)
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

end CriticalFK.P1260
