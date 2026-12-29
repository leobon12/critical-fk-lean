import CriticalFK.F03PVArcsine

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma hilbert_sub {A B t L M : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Ioo A B)
    (hiF : IntervalIntegrable f volume A B) (hiG : IntervalIntegrable g volume A B)
    (hF : Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 L))
    (hG : Tendsto (truncatedHilbert A B g t) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (truncatedHilbert A B (fun x => f x - g x) t) (𝓝[>] 0) (𝓝 (L - M)) := by
  apply (hF.sub hG).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
  exact (truncatedHilbert_sub_of_small ht hε hεA.le hεB.le hiF hiG).symm

lemma hilbert_const_mul {A B t L : ℝ} {f : ℝ → ℝ} (k : ℝ)
    (hF : Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (truncatedHilbert A B (fun x => k * f x) t) (𝓝[>] 0) (𝓝 (k * L)) := by
  have he : truncatedHilbert A B (fun x => k * f x) t =
      (fun ε => k * truncatedHilbert A B f t ε) := by
    funext ε
    exact truncatedHilbert_const_mul A B t ε k f
  rw [he]
  exact hF.const_mul k

lemma arcWeight_linear_hilbert {A B t : ℝ} (ht : t ∈ Ioo A B) :
    Tendsto (truncatedHilbert A B (fun x => arcWeight A B x * x) t) (𝓝[>] 0) (𝓝 π) := by
  have h := hilbert_arcsine_divided (f := fun x => arcWeight A B x * x)
    (h := fun x => x) (k := fun _ => 1) ht continuousOn_const
    (fun _ _ => rfl) (fun x _ hxt => div_self (sub_ne_zero.mpr hxt))
  simpa only [angleAverage_const, mul_one] using h

/-- A continuous density cannot have a nonzero constant finite Hilbert transform.
The endpoint singularities of every nonzero affine arcsine solution rule it out. -/
theorem hilbert_constant_continuous {A B L : ℝ} {f : ℝ → ℝ}
    (hAB : A < B) (hc : ContinuousOn f (Icc A B))
    (hPV : ∀ t ∈ Ioo A B, Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 L)) :
    L = 0 ∧ ∀ t ∈ Icc A B, f t = 0 := by
  let β := L / π
  let g : ℝ → ℝ := fun x => f x - β * (arcWeight A B x * x)
  have hiF : IntervalIntegrable f volume A B := hc.intervalIntegrable_of_Icc hAB.le
  have hiX : IntervalIntegrable (fun x => arcWeight A B x * x) volume A B :=
    (arcWeight_intervalIntegrable hAB).mul_continuousOn continuousOn_id
  have hiG : IntervalIntegrable g volume A B := hiF.sub (hiX.const_mul β)
  have hcG : ContinuousOn g (Ioo A B) :=
    (hc.mono Ioo_subset_Icc_self).sub (((arcWeight_continuousOn hAB).mul continuousOn_id).const_mul β)
  have hPG : ∀ t ∈ Ioo A B, Tendsto (truncatedHilbert A B g t) (𝓝[>] 0) (𝓝 0) := by
    intro t ht
    have h := hilbert_sub ht hiF (hiX.const_mul β) (hPV t ht)
      (hilbert_const_mul β (arcWeight_linear_hilbert ht))
    simpa only [β, div_mul_cancel₀ _ pi_ne_zero, sub_self] using h
  let k := (∫ x in A..B, g x) / π
  have hnull := hilbert_nullspace hAB hcG hiG hPG
  have he : EqOn (fun x => cutRoot A B x * f x) (fun x => k + β * x) (Ioo A B) := by
    intro x hx
    have hn := hnull x hx
    change f x - β * (arcWeight A B x * x) = k * arcWeight A B x at hn
    have hd := (cutRoot_pos hx).ne'
    unfold arcWeight at hn
    field_simp [hd] at hn
    nlinarith [hn]
  have hdcont : Continuous (cutRoot A B) := by unfold cutRoot; fun_prop
  have hecc : EqOn (fun x => cutRoot A B x * f x) (fun x => k + β * x) (Icc A B) := by
    apply he.of_subset_closure (hdcont.continuousOn.mul hc) (by fun_prop)
    · exact Ioo_subset_Icc_self
    · rw [closure_Ioo hAB.ne]
  have heA := hecc ⟨le_rfl, hAB.le⟩
  have heB := hecc ⟨hAB.le, le_rfl⟩
  simp only [cutRoot, sub_self, zero_mul, mul_zero, sqrt_zero] at heA heB
  have hβ : β = 0 := by nlinarith [heA, heB]
  have hk : k = 0 := by rw [hβ] at heA; simpa using heA.symm
  have hL : L = 0 := by
    have h : L / π = 0 := hβ
    exact (div_eq_zero_iff).mp h |>.resolve_right pi_ne_zero
  refine ⟨hL, ?_⟩
  have hz : EqOn f (fun _ => 0) (Ioo A B) := by
    intro x hx
    have h := he hx
    simp only [hk, hβ, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (cutRoot_pos hx).ne'
  apply hz.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
  rw [closure_Ioo hAB.ne]

end CriticalFK.F03
