import CriticalFK.P1187Side

/-! P1187: the mean on the intersection of two cells is bounded as soon as its excess is
dominated by the two differences with the single means. The proof follows P25Mean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1187
open P25 hiding side_bound point_bound part_le
open P25.Disc

/-- One sample point. -/
theorem point_bound {S₁ S₂ C : Set ℂ} (h1 : IsOpen (H \ S₁)) (h2 : IsOpen (H \ S₂))
    (hC : IsOpen (H \ C)) (hCe : C = S₁ ∪ S₂) {z : ℂ} (hz : z ∈ H \ C)
    (s1 : ∀ y ∈ H \ S₁, IsSimplyConnected (connectedComponentIn (H \ S₁) y))
    (s2 : ∀ y ∈ H \ S₂, IsSimplyConnected (connectedComponentIn (H \ S₂) y))
    (s3 : IsSimplyConnected (connectedComponentIn (H \ C) z))
    {u w₁ w₂ : ℂ → ℝ} (hv : InnerProductSpace.HarmonicOnNhd u (H \ C)) {b : ℝ}
    (b1 : ∀ y ∈ H \ C, u y - b ≤ |w₁ y|) (b2 : ∀ y ∈ H \ C, u y - b ≤ |w₂ y|)
    {η T ε : ℝ} (hη : 0 < η) (hT0 : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      ENNReal.ofReal (u z - b) * mass (ball 0 ρ) ≤ ENNReal.ofReal ε * mass (ball 0 ρ) +
        ENNReal.ofReal (48 ^ 2) * (J η T ρ S₁ C z w₁ + J η T ρ S₂ C z w₂) := by
  subst hCe
  have u1 : H \ (S₁ ∪ S₂) ⊆ H \ S₁ := sdiff_subset_sdiff_right subset_union_left
  have u2 : H \ (S₁ ∪ S₂) ⊆ H \ S₂ := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨φ, f, hO⟩ := cell_of hC hz s3
  obtain ⟨φ₁, f₁, hA⟩ := cell_of h1 (u1 hz) (s1 z (u1 hz))
  obtain ⟨φ₂, f₂, hB⟩ := cell_of h2 (u2 hz) (s2 z (u2 hz))
  have hOs : connectedComponentIn (H \ (S₁ ∪ S₂)) z ⊆ H \ (S₁ ∪ S₂) :=
    connectedComponentIn_subset _ _
  obtain ⟨R, hR, hR2⟩ := two_sides hO hA hB (connectedComponentIn_mono z u1)
    (connectedComponentIn_mono z u2) (fun y hy => cov_dist hC hy) (fun x hx => hv x (hOs hx))
    (wA := w₁) (wB := w₂) (fun y hy => b1 y (hOs hy)) (fun y hy => b2 y (hOs hy))
    (η := 1 - Real.exp (-η ^ 2)) (by
      have : Real.exp (-η ^ 2) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos hη 2))
      linarith) hT0 hε
  refine ⟨R, hR, fun ρ h3 h4 => (hR2 ρ h3 h4).trans ?_⟩
  have hae : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
  refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h1 rfl hA h4 hy]
    exact mul_le_mul_right (part_le h1 hC subset_union_left hO hA w₁ y) _
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h2 rfl hB h4 hy]
    exact mul_le_mul_right (part_le h2 hC subset_union_right hO hB w₂ y) _

variable {Ω : Type} {𝒢 𝒢' 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {A B C : Ω → Set ℂ} {w₁ w₂ : Ω × ℂ → ℝ}

theorem mean_le (N1 : Nested 𝒢 𝒥 P A C w₁) (N2 : Nested 𝒢' 𝒥 P B C w₂)
    (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) (hle : 𝒥 ≤ mΩ)
    (hA : Measurable[𝒢, hittingSigma] A) (rA : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (hB : Measurable[𝒢', hittingSigma] B) (rB : ∀ ω, B ω ⊆ H ∧ IsOpen (H \ B ω))
    (hC : Measurable[𝒥, hittingSigma] C) (rC : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω))
    (hw1 : Measurable w₁) (hw2 : Measurable w₂)
    (sA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, IsSimplyConnected (connectedComponentIn (H \ A ω) y))
    (sB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, IsSimplyConnected (connectedComponentIn (H \ B ω) y))
    {E : Set Ω} {b : Ω → ℝ} {u : Ω → ℂ → ℝ}
    (hE : ∀ᵐ ω ∂P, ω ∈ E → C ω = A ω ∪ B ω ∧
      InnerProductSpace.HarmonicOnNhd (u ω) (H \ C ω) ∧
      (∀ y ∈ H \ C ω, IsSimplyConnected (connectedComponentIn (H \ C ω) y)) ∧
      (∀ y ∈ H \ C ω, u ω y - b ω ≤ |w₁ (ω, y)|) ∧
      ∀ y ∈ H \ C ω, u ω y - b ω ≤ |w₂ (ω, y)|) (z : ℂ) :
    ∀ᵐ ω ∂P, ω ∈ E → z ∈ H \ C ω → u ω z ≤ b ω := by
  have mA := fun η T ρ : ℝ => measurable_J (hA.mono (h1.trans hle) le_rfl) rA
    (hC.mono hle le_rfl) rC hw1 η T ρ z
  have mB := fun η T ρ : ℝ => measurable_J (hB.mono (h2.trans hle) le_rfl) rB
    (hC.mono hle le_rfl) rC hw2 η T ρ z
  have hG : ∀ t : ℝ, 0 < t → ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (48 ^ 2) * (2 * kap t t⁻¹) ∧
      ∀ᵐ ω ∂P, ω ∈ E → z ∈ H \ C ω → ENNReal.ofReal (u ω z - b ω) ≤ G ω := by
    intro t ht
    set K₀ : ℕ → Ω → ℝ≥0∞ := fun k ω => (mass (ball 0 (rn k)))⁻¹ *
      (J t t⁻¹ (rn k) (A ω) (C ω) z (fun y => w₁ (ω, y)) +
        J t t⁻¹ (rn k) (B ω) (C ω) z (fun y => w₂ (ω, y))) with hK₀
    have mK : ∀ k, Measurable (K₀ k) := fun k =>
      ((mA t t⁻¹ (rn k)).add (mB t t⁻¹ (rn k))).const_mul _
    refine ⟨fun ω => ENNReal.ofReal (48 ^ 2) * liminf (fun k => K₀ k ω) atTop,
      (Measurable.liminf mK).const_mul _, ?_, ?_⟩
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ((lintegral_liminf_le mK).trans ?_) _
      refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
      obtain ⟨k, hk⟩ := hc.exists
      refine hk.trans ?_
      have hm := mass_pos (rn_pos k) (rn_lt k)
      have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm),
        lintegral_add_left (mA t t⁻¹ (rn k))]
      calc _ ≤ (mass (ball 0 (rn k)))⁻¹ * (kap t t⁻¹ * mass (ball 0 (rn k)) +
            kap t t⁻¹ * mass (ball 0 (rn k))) :=
            mul_le_mul_right (add_le_add (side_bound N1 h1 hA rA hC rC hw1 hle sA ht t⁻¹ (rn_lt k) z)
              (side_bound N2 h2 hB rB hC rC hw2 hle sB ht t⁻¹ (rn_lt k) z)) _
        _ = 2 * kap t t⁻¹ * ((mass (ball 0 (rn k)))⁻¹ * mass (ball 0 (rn k))) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hm hm', mul_one]
    · filter_upwards [sA, sB, hE] with ω a3 b3 hE hω hz
      obtain ⟨hC, c1, c3, d1, d2⟩ := hE hω
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨R, hR, hR2⟩ := point_bound (rA ω).2 (rB ω).2 (rC ω).2 hC hz a3 b3 (c3 z hz)
        c1 d1 d2 ht (inv_pos.2 ht) (show (0 : ℝ) < ε from hε)
      rw [add_comm]
      have hev : ∀ᶠ k in atTop, ENNReal.ofReal (u ω z - b ω) ≤
          ENNReal.ofReal ε + ENNReal.ofReal (48 ^ 2) * K₀ k ω := by
        filter_upwards [rn_ev hR] with k hk
        have hm := mass_pos (rn_pos k) (rn_lt k)
        have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
        have := mul_le_mul_left (hR2 (rn k) hk (rn_lt k)) (mass (ball 0 (rn k)))⁻¹
        rw [mul_assoc, ENNReal.mul_inv_cancel hm hm', mul_one, add_mul, mul_assoc,
          ENNReal.mul_inv_cancel hm hm', mul_one, mul_assoc] at this
        rw [hK₀]; simp only
        rwa [mul_comm (mass (ball 0 (rn k)))⁻¹]
      have h5 := le_liminf_of_le (by isBoundedDefault) hev
      refine h5.trans ?_
      rw [liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault),
        ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_coe_nnreal]
  choose! G hGm hGi hGb using hG
  set K : ℝ := 4 + 4 * Real.exp (Real.log 48 / 2) with hK
  have hkap : ∀ n, ∫⁻ ω, G (dn n) ω ∂P ≤ ENNReal.ofReal (48 ^ 2 * (2 * (K * dn n))) := fun n => by
    have hd := dn_pos n
    refine (hGi _ hd).trans_eq ?_
    rw [kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; rw [hK]; ring
  have hinf : ∫⁻ ω, ⨅ n, G (dn n) ω ∂P = 0 := by
    have hl : Tendsto (fun n => ENNReal.ofReal (48 ^ 2 * (2 * (K * dn n)))) atTop (𝓝 0) := by
      have := ((((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul K).const_mul 2).const_mul (48 ^ 2))
      simpa using ENNReal.tendsto_ofReal this
    exact le_zero_iff.1 (ge_of_tendsto' hl fun n =>
      (lintegral_mono fun ω => iInf_le _ n).trans (hkap n))
  have h0 := (lintegral_eq_zero_iff (Measurable.iInf fun n => hGm _ (dn_pos n))).1 hinf
  filter_upwards [h0, ae_all_iff.2 fun n => hGb _ (dn_pos n)] with ω k1 k2 hω hz
  have : ENNReal.ofReal (u ω z - b ω) ≤ 0 := (le_iInf fun n => k2 n hω hz).trans k1.le
  have := ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 this)
  linarith

end CriticalFK.P1187
