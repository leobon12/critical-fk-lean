import CriticalFK.F03Definitions
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76

lemma tendsto_right_zero : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma kernel_integrable {a b t u v : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b)) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b)
    (hne : ∀ s ∈ Icc u v, s ≠ t) :
    IntervalIntegrable (fun s => R s / (s-t)) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact (hR.mono (Icc_subset_Icc hau hvb)).div
    (continuousOn_id.sub continuousOn_const) (fun s hs => sub_ne_zero.mpr (hne s hs))

lemma short_kernel_bound {a b t u v d M : ℝ} {R : ℝ → ℝ}
    (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hd : 0 < d)
    (hM : 0 ≤ M) (hR : ∀ s ∈ Icc a b, ‖R s‖ ≤ M)
    (hgap : ∀ s ∈ Icc u v, d ≤ |s-t|) :
    ‖∫ s in u..v, R s / (s-t)‖ ≤ M/d * (v-u) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := M/d) (f := fun s => R s / (s-t)) (by
      intro s hs
      have hs' : s ∈ Icc u v := ⟨(uIoc_of_le huv ▸ hs).1.le, (uIoc_of_le huv ▸ hs).2⟩
      rw [norm_div, Real.norm_eq_abs]
      exact div_le_div₀ hM (hR s ((Icc_subset_Icc hau hvb) hs')) hd (hgap s hs'))
  simpa only [abs_of_nonneg (sub_nonneg.mpr huv)] using h

def asymmetricHilbert (a b : ℝ) (R : ℝ → ℝ) (t u δ : ℝ) : ℝ :=
  (∫ s in a..t-2*u*δ+δ^2, R s / (s-t)) +
    ∫ s in t+2*u*δ+δ^2..b, R s / (s-t)

lemma asymmetricHilbert_error_bound {a b t u δ M : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b))
    (hM : 0 ≤ M) (hbound : ∀ s ∈ Icc a b, ‖R s‖ ≤ M)
    (hu : 0 < u) (hδ : 0 < δ) (hδu : δ < u)
    (hlo : a < t-2*u*δ) (hhi : t+2*u*δ+δ^2 < b) :
    ‖asymmetricHilbert a b R t u δ - F03.truncatedHilbert a b R t (2*u*δ)‖ ≤
      (2*M/u)*δ := by
  have hd : 0 < u*δ := mul_pos hu hδ
  have hs : δ^2 < u*δ := by nlinarith
  have hL : t-2*u*δ+δ^2 < t := by nlinarith
  have hRgt : t < t+2*u*δ := by nlinarith
  have hLL : t-2*u*δ ≤ t-2*u*δ+δ^2 := by nlinarith [sq_nonneg δ]
  have hRR : t+2*u*δ ≤ t+2*u*δ+δ^2 := by nlinarith [sq_nonneg δ]
  have hI₁ := kernel_integrable hR hlo.le le_rfl (by linarith)
    (fun s hs => by linarith [hs.2] : ∀ s ∈ Icc a (t-2*u*δ), s ≠ t)
  have hI₂ := kernel_integrable hR hLL hlo.le (by linarith)
    (fun s hs => by linarith [hs.2] : ∀ s ∈ Icc (t-2*u*δ) (t-2*u*δ+δ^2), s ≠ t)
  have hI₃ := kernel_integrable hR hRR (by linarith) hhi.le
    (fun s hs => by linarith [hs.1] : ∀ s ∈ Icc (t+2*u*δ) (t+2*u*δ+δ^2), s ≠ t)
  have hI₄ := kernel_integrable hR hhi.le (by linarith) le_rfl
    (fun s hs => by linarith [hs.1] : ∀ s ∈ Icc (t+2*u*δ+δ^2) b, s ≠ t)
  have he : asymmetricHilbert a b R t u δ - F03.truncatedHilbert a b R t (2*u*δ) =
      (∫ s in t-2*u*δ..t-2*u*δ+δ^2, R s / (s-t)) -
        ∫ s in t+2*u*δ..t+2*u*δ+δ^2, R s / (s-t) := by
    unfold asymmetricHilbert F03.truncatedHilbert
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
      ← intervalIntegral.integral_add_adjacent_intervals hI₃ hI₄]
    ring
  have hB₁ := short_kernel_bound (t := t) hLL hlo.le (by linarith) hd hM hbound
    (fun s hs' => by rw [abs_of_nonpos (by linarith [hs'.2])]; linarith [hs'.2])
  have hB₂ := short_kernel_bound (t := t) hRR (by linarith) hhi.le hd hM hbound
    (fun s hs' => by rw [abs_of_nonneg (by linarith [hs'.1])]; linarith [hs'.1])
  rw [he]
  calc
    _ ≤ ‖∫ s in t-2*u*δ..t-2*u*δ+δ^2, R s / (s-t)‖ +
        ‖∫ s in t+2*u*δ..t+2*u*δ+δ^2, R s / (s-t)‖ := norm_sub_le _ _
    _ ≤ M/(u*δ)*(t-2*u*δ+δ^2-(t-2*u*δ)) +
        M/(u*δ)*(t+2*u*δ+δ^2-(t+2*u*δ)) := add_le_add hB₁ hB₂
    _ = _ := by field_simp; ring

lemma asymmetricHilbert_error_tendsto {a b t u : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b)) (ht : t ∈ Ioo a b) (hu : 0 < u) :
    Tendsto (fun δ => asymmetricHilbert a b R t u δ -
      F03.truncatedHilbert a b R t (2*u*δ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have hM0 : 0 ≤ M := (norm_nonneg (R t)).trans (hM t ⟨ht.1.le, ht.2.le⟩)
  have hlo : ∀ᶠ δ : ℝ in 𝓝[>] 0, a < t-2*u*δ := by
    have h : Tendsto (fun δ : ℝ => t-2*u*δ) (𝓝[>] 0) (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_right_zero.const_mul (2*u))
    exact h.eventually (eventually_gt_nhds ht.1)
  have hhi : ∀ᶠ δ : ℝ in 𝓝[>] 0, t+2*u*δ+δ^2 < b := by
    have h : Tendsto (fun δ : ℝ => t+2*u*δ+δ^2) (𝓝[>] 0) (𝓝 t) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.add (hid.const_mul (2*u))).add (hid.pow 2)
    exact h.eventually (eventually_lt_nhds ht.2)
  apply squeeze_zero_norm' _
    (show Tendsto (fun δ : ℝ => (2*M/u)*δ) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_right_zero.const_mul (2*M/u))
  filter_upwards [self_mem_nhdsWithin, hlo, hhi,
    (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with δ hδ hl hh hδu
  exact asymmetricHilbert_error_bound hR hM0 hM hu hδ hδu hl hh

/-- Quadratically asymmetric deletion has the same principal value. -/
lemma hilbert_of_asymmetric {a b t u L : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b)) (ht : t ∈ Ioo a b) (hu : 0 < u)
    (h : Tendsto (asymmetricHilbert a b R t u) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (F03.truncatedHilbert a b R t) (𝓝[>] 0) (𝓝 L) := by
  have hscaled : Tendsto (fun δ => F03.truncatedHilbert a b R t (2*u*δ))
      (𝓝[>] 0) (𝓝 L) := by
    have hlim := h.sub (asymmetricHilbert_error_tendsto hR ht hu)
    simpa only [sub_sub_cancel, sub_zero] using hlim
  have hdiv : Tendsto (fun ε : ℝ => ε/(2*u)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_right_zero.div_const (2*u)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε/(2*u)
      exact div_pos hε (by positivity)
  have hlim := hscaled.comp hdiv
  convert hlim using 1
  funext ε
  dsimp only [Function.comp_def]
  congr 1
  field_simp

lemma asymmetric_of_hilbert {a b t u L : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b)) (ht : t ∈ Ioo a b) (hu : 0 < u)
    (h : Tendsto (F03.truncatedHilbert a b R t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (asymmetricHilbert a b R t u) (𝓝[>] 0) (𝓝 L) := by
  have hmul : Tendsto (fun δ : ℝ => 2*u*δ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_right_zero.const_mul (2*u)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      change 0 < 2*u*δ
      exact mul_pos (by positivity) hδ
  have hlim := (asymmetricHilbert_error_tendsto hR ht hu).add (h.comp hmul)
  simpa only [sub_add_cancel, zero_add, Function.comp_def] using hlim

end CriticalFK.P76
