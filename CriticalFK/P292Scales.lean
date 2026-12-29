import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.Convex

/-!
# P292, part 5b: moduli, scales, constants
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology MeasureTheory

namespace CriticalFK.P292

/-- A lower modulus of an injective continuous map on a compact set. -/
theorem inj_modulus {S : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hS : ContinuousOn S K) (hi : InjOn S K) {r : ℝ}
    (hr : 0 < r) : ∃ ρ > (0 : ℝ), ∀ x ∈ K, ∀ w ∈ K, r ≤ dist x w → ρ ≤ dist (S x) (S w) := by
  set P : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {q | r ≤ dist q.1 q.2} with hP
  have hPc : IsCompact P := (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  rcases P.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx w hw hd => ?_⟩
    have : (x, w) ∈ P := ⟨⟨hx, hw⟩, hd⟩
    rw [h] at this
    exact absurd this (notMem_empty _)
  · have hc1 : ContinuousOn (fun q : ℂ × ℂ => S q.1) P :=
      hS.comp (t := K) continuous_fst.continuousOn fun q hq => hq.1.1
    have hc2 : ContinuousOn (fun q : ℂ × ℂ => S q.2) P :=
      hS.comp (t := K) continuous_snd.continuousOn fun q hq => hq.1.2
    have hc : ContinuousOn (fun q : ℂ × ℂ => dist (S q.1) (S q.2)) P :=
      continuous_dist.comp_continuousOn (hc1.prodMk hc2)
    obtain ⟨q, hq, hmin⟩ := hPc.exists_isMinOn h hc
    refine ⟨dist (S q.1) (S q.2), dist_pos.2 fun he => ?_, fun x hx w hw hd => hmin (show (x, w) ∈ P from ⟨⟨hx, hw⟩, hd⟩)⟩
    have h1 : r ≤ dist q.1 q.2 := hq.2
    rw [hi hq.1.1 hq.1.2 he, dist_self] at h1
    linarith

/-- A connected set which leaves a ball around one of its points meets the sphere. -/
theorem meets_sphere {A : Set ℂ} (hA : IsPreconnected A) {x : ℂ} (hx : x ∈ A) {r : ℝ} (hr : 0 < r) (h : ¬ A ⊆ ball x r) :
    ∃ w ∈ A, dist w x = r := by
  obtain ⟨v, hv, hvr⟩ := not_subset.1 h
  have h1 := (hA.image (fun w => dist w x) (by fun_prop)).ordConnected.out ⟨x, hx, dist_self x⟩ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, hwr⟩ := h1 ⟨hr.le, not_lt.1 hvr⟩
  exact ⟨w, hw, hwr⟩

/-- A curve without area: there are points off the curve near every point. -/
theorem off_curve {Ω c : Set ℂ} (hΩ : IsOpen Ω) (h0 : volume (c ∩ Ω) = 0) {p : ℂ} (hp : p ∈ Ω) {N : Set ℂ}
    (hN : N ∈ 𝓝 p) : ∃ q ∈ N, q ∈ Ω \ c := by
  by_contra h
  push Not at h
  have h1 : N ∩ Ω ⊆ c ∩ Ω := fun q hq => ⟨by
    by_contra hc
    exact h q hq.1 ⟨hq.2, hc⟩, hq.2⟩
  have h2 := MeasureTheory.Measure.measure_pos_of_mem_nhds volume (inter_mem hN (hΩ.mem_nhds hp))
  exact h2.not_ge ((measure_mono h1).trans h0.le)

/-- The scales. -/
theorem scales {β β' C r₂ ε₁ : ℝ} (hβ : 0 < β) (hββ : β < β') (hβ1 : β' < 1) (hr₂ : 0 < r₂) (hε₁ : 0 < ε₁) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ε ^ β < r₂ ∧ 0 < ε ^ β' ∧ ε ^ β' < ε ^ β ∧ 8 * ε ≤ ε ^ β' ∧ ε ^ β' < ε₁ ∧
      C * (2 * ε / (ε ^ β' / 4)) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
  have hz : ∀ {b : ℝ}, 0 < b → Tendsto (fun ε : ℝ => ε ^ b) (𝓝[>] 0) (𝓝 0) := fun {b} hb => by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hγ : 0 < 1 - β' := by linarith
  have h6 : Tendsto (fun ε : ℝ => C * (8 * ε ^ (1 - β')) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 8 * ε ^ (1 - β')) (𝓝[>] 0) (𝓝 0) := by simpa using (hz hγ).const_mul 8
    have h2 := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp h1
    rw [Real.zero_rpow (by norm_num)] at h2
    simpa using h2.const_mul C
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ β < r₂ ∧ 0 < ε ^ β' ∧ ε ^ β' < ε ^ β ∧ 8 * ε ≤ ε ^ β' ∧ ε ^ β' < ε₁ ∧
      C * (2 * ε / (ε ^ β' / 4)) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    filter_upwards [(hz hβ).eventually_lt_const hr₂, (hz (hβ.trans hββ)).eventually_lt_const hε₁,
      (hz hγ).eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num),
      h6.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε h1 h2 h3 h4 h5
    have hpos : 0 < ε ^ β' := Real.rpow_pos_of_pos h5.1 _
    have hmul : ε ^ (1 - β') * ε ^ β' = ε := by
      rw [← Real.rpow_add h5.1, sub_add_cancel, Real.rpow_one]
    refine ⟨h1, hpos, Real.rpow_lt_rpow_of_exponent_gt h5.1 h5.2 hββ, ?_, h2, ?_⟩
    · nlinarith
    · have : 2 * ε / (ε ^ β' / 4) = 8 * ε ^ (1 - β') := by
        rw [div_eq_iff (by positivity)]
        linear_combination (-2 : ℝ) * hmul
      rw [this]
      exact h4.le
  obtain ⟨ε₀, h0, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  exact ⟨ε₀, h0, fun ε hε => h hε⟩

/-- The choice of the constant. -/
theorem choice {m M C₀ : ℝ} (hm : m ≤ M) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) :
    m * (C₀ * √(4 / (16 * (M * C₀ + 1) ^ 2))) < 1 / 2 := by
  have h0 : 0 ≤ M * C₀ := mul_nonneg hM hC₀
  have h1 : √(4 / (16 * (M * C₀ + 1) ^ 2)) = 1 / (2 * (M * C₀ + 1)) := by
    rw [show 4 / (16 * (M * C₀ + 1) ^ 2) = (1 / (2 * (M * C₀ + 1))) ^ 2 by field_simp; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [h1]
  have h2 : m * (C₀ * (1 / (2 * (M * C₀ + 1)))) ≤ M * (C₀ * (1 / (2 * (M * C₀ + 1)))) :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  refine h2.trans_lt ?_
  rw [show M * (C₀ * (1 / (2 * (M * C₀ + 1)))) = M * C₀ / (2 * (M * C₀ + 1)) by ring,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end CriticalFK.P292
