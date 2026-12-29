import CriticalFK.P85Density
import CriticalFK.S03DefsTutte

/-! The limiting intensity as the integral of a continuous compactly supported function,
and the perimeter Riemann sum. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P85
open CriticalFK.S03

/-- Density of the limiting intensity in the perimeter variable. -/
def limitDensity (ψ : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  1/(2*π^2) * ((∫ v in (0:ℝ)..1, dens ψ s v)/s^5)

theorem mass_zero {ψ : ℝ × ℝ → ℝ} {a b : ℝ}
    (h : ∀ s u, u ∈ Icc (0:ℝ) 1 → s ∉ Icc a b → ψ (s,u) = 0) {s : ℝ} (hs : s ∉ Icc a b) :
    ∫ v in (0:ℝ)..1, dens ψ s v = 0 := by
  have : dens ψ s = fun _ => 0 := by
    funext v; simp [dens, h s _ (clip_mem v) hs]
  rw [this]; simp

theorem limitDensity_continuous {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1))
    {a b : ℝ} (ha : 0 < a) (h : ∀ s u, u ∈ Icc (0:ℝ) 1 → s ∉ Icc a b → ψ (s,u) = 0) :
    Continuous (limitDensity ψ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge s a with hs | hs
  · have : (fun _ => (0:ℝ)) =ᶠ[𝓝 s] limitDensity ψ := by
      filter_upwards [gt_mem_nhds hs] with t ht
      rw [limitDensity, mass_zero h fun hc => absurd hc.1 (not_le.mpr ht)]; simp
    exact continuousAt_const.congr this
  · have hs0 : 0 < s := ha.trans_le hs
    exact continuousAt_const.mul (((mass_continuousOn hψ).continuousAt (Ioi_mem_nhds hs0)).div
      (by fun_prop) (by positivity))

theorem limiting_eq {ψ : ℝ × ℝ → ℝ} {a b : ℝ}
    (h : ∀ s u, u ∈ Icc (0:ℝ) 1 → s ∉ Icc a b → ψ (s,u) = 0) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : b ≤ Y) :
    limitingIntensity ψ = ∫ s in (0:ℝ)..Y, limitDensity ψ s := by
  have e : ∀ s : ℝ, 1/(2*π^2) * ∫ u in Icc (0:ℝ) 1, ψ (s,u)/s^5*d s u*d s (1-u) =
      limitDensity ψ s := by
    intro s
    rw [limitDensity, ← dens_integral, ← integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [div_eq_mul_inv]; ring
  rw [limitingIntensity, ← integral_const_mul]
  simp_rw [e]
  rw [intervalIntegral.integral_of_le hY0]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun s hs => hs.1) fun s hs => ?_
  have : Y < s := by
    by_contra hc; exact hs.2 ⟨hs.1, not_lt.mp hc⟩
  rw [limitDensity, mass_zero h fun hc => absurd hc.2 (not_le.mpr (hY.trans_lt this))]; simp

/-- The perimeter sum is a Riemann sum with mesh 1/β. -/
theorem perimeter_riemann {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ s u, u ∈ Icc (0:ℝ) 1 → s ∉ Icc a b → ψ (s,u) = 0) {e : ℝ} (he : 0 < e) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ β : ℝ, R ≤ β →
      |(∑ k ∈ Finset.range (⌊b*β⌋₊+1), 1/β * limitDensity ψ (k/β)) - limitingIntensity ψ| ≤ e := by
  have hb := ha.trans hab
  have hG := limitDensity_continuous hψ ha h
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := b+1)).uniformContinuousOn_of_continuous
    hG.continuousOn
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp hu (e/(b+1)) (by positivity)
  refine ⟨max 1 (2/δ), le_max_left _ _, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hh1 : 1/β ≤ 1 := by rw [div_le_one hβ0]; exact hβ1
  have hhδ : 1/β < δ := by
    have := (le_max_right _ _).trans hβ
    rw [div_le_iff₀ hδ] at this
    rw [div_lt_iff₀ hβ0]; linarith
  have hh0 : 0 < 1/β := by positivity
  set M := ⌊b*β⌋₊ with hM
  have hM1 : (M:ℝ) ≤ b*β := Nat.floor_le (by positivity)
  have hM2 : b*β < M+1 := Nat.lt_floor_add_one _
  have hiB : ∀ i : ℕ, i < M+1 → (i:ℝ)*(1/β) ≤ b := by
    intro i hi
    rw [mul_one_div, div_le_iff₀ hβ0]
    have : (i:ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp hi
    linarith
  have hR := riemann hG hh0.le 0 (M+1) (w := e/(b+1)) fun i hi t ht => by
    have hi0 : 0 ≤ (i:ℝ)*(1/β) := by positivity
    have hib := hiB i hi
    have := hm (0+i*(1/β)) ⟨by linarith, by linarith⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq] at this; exact this.le
  have hY : b ≤ 0+((M+1:ℕ):ℝ)*(1/β) := by
    rw [zero_add, mul_one_div, le_div_iff₀ hβ0]; push_cast; linarith
  rw [← limiting_eq h (hb.le.trans hY) hY] at hR
  simp only [zero_add, mul_one_div] at hR
  refine hR.trans ?_
  have h2 : ((M+1:ℕ):ℝ)*(1/β) ≤ b+1 := by
    rw [mul_one_div, div_le_iff₀ hβ0]; push_cast; nlinarith
  calc ((M+1:ℕ):ℝ)*(1/β*(e/(b+1))) = (((M+1:ℕ):ℝ)*(1/β))*(e/(b+1)) := by ring
    _ ≤ (b+1)*(e/(b+1)) := by gcongr
    _ = e := by field_simp
end CriticalFK.P85
