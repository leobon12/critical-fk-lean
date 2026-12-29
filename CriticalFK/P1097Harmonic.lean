import CriticalFK.P210Max
import CriticalFK.P25ChordMean
import IGBlueprint.Lib.N4_1CorrA

/-! The bounded harmonic maximum principle after the local trace has
been identified on the positive real ray. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint InnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection)
namespace CriticalFK.P1097

/-- A nonnegative harmonic function whose high-ray limit is at least `K`
dominates the ordinary step profile. No limits on the negative ray and no
bound on the original harmonic function are needed. -/
theorem step_le_of_positive_trace {u : ℂ → ℝ} {K L : ℝ}
    (hu : Harmonic H u) (hK : 0 ≤ K) (hKL : K ≤ L)
    (hnonneg : ∀ z ∈ H, 0 ≤ u z)
    (hlim : ∀ x : ℝ, 0 < x → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 L)) :
    ∀ z ∈ H, P25.two 0 K z ≤ u z := by
  have ht := P25.two_ext 0 K
  have hd : Harmonic H (fun z => P25.two 0 K z - u z) := ht.1.sub hu
  have hb : ∀ z ∈ H, P25.two 0 K z - u z ≤ K := by
    intro z hz
    have hm := P25.two_mem hz (show (0 : ℝ) ∈ Icc 0 K from ⟨le_rfl, hK⟩)
      (show K ∈ Icc 0 K from ⟨hK, le_rfl⟩)
    linarith [hm.2, hnonneg z hz]
  have hc : ∀ x : ℝ, x ≠ 0 → ∀ η > 0,
      ∀ᶠ z in 𝓝[H] (x : ℂ), P25.two 0 K z - u z ≤ η := by
    intro x hx η hη
    have he := ht.2.2 x (by simpa using hx)
    rcases lt_or_gt_of_ne hx with hx | hx
    · simp only [ite_eq_left hx] at he
      filter_upwards [he.eventually (eventually_le_nhds hη), self_mem_nhdsWithin]
        with z hz hzH
      linarith [hnonneg z hzH]
    · simp only [ite_eq_right (not_lt.mpr hx.le)] at he
      exact (he.sub (hlim x hx)).eventually
        (eventually_le_nhds (show K - L < η by linarith))
  intro z hz
  have hh := P210.hp_max hd hb hc z hz
  linarith

/-- Subtracting the ordinary profile preserves harmonicity in the chart. -/
theorem harmonic_excess {W : Window} {v : ℂ → ℝ} {chart : ℂ → ℂ}
    (hv : Harmonic (points W) v)
    (hc : IsConformalBijection chart (points hWin) (points W))
    (σ c K : ℝ) :
    Harmonic H (fun z => σ * (v (chart z) - c) - P25.two 0 K z) := by
  have hp : Harmonic H (fun z => v (chart z)) := fun z hz =>
    Lib.N4_1.harmonicAt_comp (hv _ (hc.2.mapsTo hz))
      (hc.1.analyticAt (hWin.isOpen.mem_nhds hz))
  exact ((hp.sub (harmonicOnNhd_const c)).const_smul (c := σ)).sub
    (P25.two_ext 0 K).1

#print axioms step_le_of_positive_trace
#print axioms harmonic_excess
end CriticalFK.P1097
