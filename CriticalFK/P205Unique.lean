import CriticalFK.P205Exist

/-! P205: a bounded harmonic function on a region minus a closed set, with zero limits at both
boundaries, is zero. The pole may lie inside. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
namespace CriticalFK.P205

variable {f F : SphereMap} {V S : Region}

/-- The plane points of a compact set of the sphere without the pole. -/
theorem flat_compact {A : Set Sph} (hA : IsCompact A) (hp : pole ∉ A) : IsCompact {z : ℂ | pt z ∈ A} := by
  have h1 : {z : ℂ | pt z ∈ A} = value '' A := by
    ext z
    refine ⟨fun h => ⟨pt z, h, rfl⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    show pt (value x) ∈ A
    rwa [Lib.N74_1Full.pt_value fun h => hp (h ▸ hx)]
  rw [h1]
  refine hA.image_of_continuousOn fun x hx => ?_
  have hx' : x ≠ pole := fun h => hp (h ▸ hx)
  rw [← Lib.N74_1Full.pt_value hx']
  exact (Lib.N74_1Full.continuousAt_value' _).continuousWithinAt

theorem le_zero_of_charts (hf : Extended f disc V) (hF : Extended F disc Sᶜ) (hS : IsClosed S)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v (cutArea V S)) {C : ℝ} (hC : ∀ z ∈ cutArea V S, v z ≤ C)
    (h1 : ∀ e > 0, ∃ r < 1, ∀ z ∈ cutArea V S, r < ‖inv f (pt z)‖ → v z < e)
    (h2 : ∀ e > 0, ∃ r < 1, ∀ z ∈ cutArea V S, r < ‖inv F (pt z)‖ → v z < e) :
    ∀ z ∈ cutArea V S, v z ≤ 0 := by
  have hO := cutArea_open hf.1.2.1.1 hS
  -- the compact parts
  have hpart : ∀ r₁ < 1, ∀ r₂ < 1, ∃ A : Set Sph, IsCompact A ∧ (∀ x ∈ A, x ∈ V ∧ x ∉ S) ∧
      ∀ x ∈ V, x ∉ S → ‖inv f x‖ ≤ r₁ → ‖inv F x‖ ≤ r₂ → x ∈ A := by
    intro r₁ hr₁ r₂ hr₂
    have a1 := inner_compact hf hr₁
    have a2 := inner_compact hF hr₂
    refine ⟨_, a1.1.inter a2.1, fun x hx => ⟨a1.2 hx.1, a2.2 hx.2⟩, fun x hx hxS h3 h4 => ⟨?_, ?_⟩⟩
    · exact ⟨inv f x, mem_closedBall_zero_iff.2 h3, (inv_spec hf hx).2⟩
    · exact ⟨inv F x, mem_closedBall_zero_iff.2 h4, (inv_spec hF hxS).2⟩
  by_cases hp : pole ∈ V ∧ pole ∉ S
  · -- the pole is inside
    set b := inv F pole with hb
    have hb1 : ‖b‖ < 1 := (inv_spec hF hp.2).1
    have hne : ∀ z ∈ cutArea V S, inv F (pt z) ≠ b := fun z hz h => by
      have h3 := (inv_spec hF hz.2).2
      have h4 := (inv_spec hF hp.2).2
      rw [h] at h3
      exact OnePoint.coe_ne_infty z (h3.symm.trans h4)
    have key : ∀ δ > 0, ∀ z ∈ cutArea V S, v z + δ * dip b (inv F (pt z)) ≤ 0 := by
      intro δ hδ
      refine harmonic_le_zero hO (fun z hz => ?_) fun e he => ?_
      · have k2 : AnalyticAt ℂ (coord F) z :=
          (coord_diff hF).analyticAt ((flat_open hS.isOpen_compl).mem_nhds hz.2)
        have k4 := Lib.N80GreenDisk.harmonicAt_comp (u := dip b)
          (dip_harmonic hb1 (inv_spec hF hz.2).1.le (hne z hz)) k2
        exact (hv z hz).add (k4.const_smul (c := δ))
      · obtain ⟨r₁, hr₁, h3⟩ := h1 e he
        obtain ⟨r₂, hr₂, h4⟩ := h2 e he
        obtain ⟨A, hA, hAO, hAin⟩ := hpart r₁ hr₁ r₂ hr₂
        obtain ⟨η, hη, h5⟩ := dip_deep hb1 (C / δ)
        have hN : IsOpen ((inv F ⁻¹' ball b η) ∩ Sᶜ) := by
          rw [inter_comm]
          exact (inv_cont hF).isOpen_inter_preimage hS.isOpen_compl isOpen_ball
        have hp' : pole ∉ A \ ((inv F ⁻¹' ball b η) ∩ Sᶜ) := fun h =>
          h.2 ⟨mem_ball_self hη, hp.2⟩
        refine ⟨_, flat_compact (hA.diff hN) hp', fun z hz => hAO _ hz.1, fun z hz h => ?_⟩
        have hd := dip_nonpos hb1 (inv_spec hF hz.2).1
        have h6 : e ≤ v z := by nlinarith
        refine ⟨hAin _ hz.1 hz.2 (not_lt.1 fun h7 => absurd (h3 z hz h7) (not_lt.2 h6))
          (not_lt.1 fun h7 => absurd (h4 z hz h7) (not_lt.2 h6)), fun h7 => ?_⟩
        have h8 := h5 _ (inv_spec hF hz.2).1 (hne z hz) (mem_ball_iff_norm.1 h7.1)
        have h9 := hC z hz
        have h10 : δ * dip b (inv F (pt z)) < δ * (-(C / δ)) := mul_lt_mul_of_pos_left h8 hδ
        rw [mul_neg, mul_div_cancel₀ _ hδ.ne'] at h10
        linarith
    intro z hz
    have hlim : Tendsto (fun δ : ℝ => v z + δ * dip b (inv F (pt z))) (𝓝[>] 0) (𝓝 (v z + 0 * _)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ z hz
  · refine harmonic_le_zero hO hv fun e he => ?_
    obtain ⟨r₁, hr₁, h3⟩ := h1 e he
    obtain ⟨r₂, hr₂, h4⟩ := h2 e he
    obtain ⟨A, hA, hAO, hAin⟩ := hpart r₁ hr₁ r₂ hr₂
    refine ⟨_, flat_compact hA fun h => hp (hAO _ h), fun z hz => hAO _ hz, fun z hz h => ?_⟩
    exact hAin _ hz.1 hz.2 (not_lt.1 fun h7 => absurd (h3 z hz h7) (not_lt.2 h))
      (not_lt.1 fun h7 => absurd (h4 z hz h7) (not_lt.2 h))

/-- **Uniqueness.** -/
theorem eq_zero_of_charts (hf : Extended f disc V) (hF : Extended F disc Sᶜ) (hS : IsClosed S)
    {v : ℂ → ℝ} (hv : HarmonicOnNhd v (cutArea V S)) {C : ℝ} (hC : ∀ z ∈ cutArea V S, |v z| ≤ C)
    (h1 : ∀ e > 0, ∃ r < 1, ∀ z ∈ cutArea V S, r < ‖inv f (pt z)‖ → |v z| < e)
    (h2 : ∀ e > 0, ∃ r < 1, ∀ z ∈ cutArea V S, r < ‖inv F (pt z)‖ → |v z| < e) :
    ∀ z ∈ cutArea V S, v z = 0 := by
  have key : ∀ (h : ℂ → ℝ), (∀ z, h z ≤ |v z|) → HarmonicOnNhd h (cutArea V S) →
      ∀ z ∈ cutArea V S, h z ≤ 0 := fun h hle hh =>
    le_zero_of_charts hf hF hS hh (fun z hz => (hle z).trans (hC z hz))
      (fun e he => by
        obtain ⟨r, hr, h3⟩ := h1 e he
        exact ⟨r, hr, fun z hz h4 => (hle z).trans_lt (h3 z hz h4)⟩)
      (fun e he => by
        obtain ⟨r, hr, h3⟩ := h2 e he
        exact ⟨r, hr, fun z hz h4 => (hle z).trans_lt (h3 z hz h4)⟩)
  intro z hz
  have a1 := key v (fun z => le_abs_self _) hv z hz
  have a2 := key (fun z => -v z) (fun z => neg_le_abs _) (fun z hz => (hv z hz).neg) z hz
  linarith

end CriticalFK.P205
