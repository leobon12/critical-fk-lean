import CriticalFK.S42Statements

/-!
# P451: uniqueness for (E*) under the symmetry `φ(β) = √β φ(1/β)`

`S42.Q10_unique` is not needed for `S42.Q10_masses`: the functions there satisfy `φ(β) = √β φ(1/β)`, so everything is decided on `[0,1]`.
If `φ ≤ Mψ` and `ψ ≤ Mφ`, the equation, which reverses the order, gives `φ(β) - φ(0) ≤ M (ψ(β) - ψ(0))`, hence the same bounds with
`1 + (M-1)(1-δ)` in place of `M`, `δ = ψ(0) / max(φ(1), ψ(1))`. So the best `M` is 1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.P451

/-- A positive solution with the symmetry. -/
structure Sol (C : ℝ) (φ : ℝ → ℝ) : Prop where
  pos : ∀ β, 0 ≤ β → 0 < φ β
  eq : S42.EStar C φ
  inv : ∀ β, 0 < β → φ β = √β * φ β⁻¹

variable {C : ℝ} {φ ψ : ℝ → ℝ}

theorem Sol.le_one (h : Sol C φ) (hC : 0 < C) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) : φ β ≤ φ 1 := by
  rw [(h.eq β h0).2, (h.eq 1 one_pos).2, mul_assoc, mul_assoc]
  have : ∫ x in Ioi (0 : ℝ), β * (1 / ((x + β) * φ x)) ≤ ∫ x in Ioi (0 : ℝ), 1 * (1 / ((x + 1) * φ x)) := by
    refine setIntegral_mono_on ((h.eq β h0).1.const_mul _) ((h.eq 1 one_pos).1.const_mul _) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have hp := h.pos x hx0.le
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : β * (x + 1) ≤ 1 * (x + β) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]
  rw [integral_const_mul, integral_const_mul] at this
  gcongr

theorem Sol.zero_le_one (h : Sol C φ) (hC : 0 < C) : φ 0 ≤ φ 1 := by
  rw [(h.eq 1 one_pos).2]
  have : 0 ≤ ∫ x in Ioi (0 : ℝ), 1 / ((x + 1) * φ x) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have := h.pos x hx0.le
    positivity
  have : 0 ≤ C * 1 * ∫ x in Ioi (0 : ℝ), 1 / ((x + 1) * φ x) := by positivity
  linarith

/-- A bound on `[0,1]` is a bound everywhere. -/
theorem extend (h : Sol C φ) (g : Sol C ψ) {K : ℝ} (hK : ∀ β, 0 ≤ β → β ≤ 1 → φ β ≤ K * ψ β) :
    ∀ β, 0 ≤ β → φ β ≤ K * ψ β := by
  intro β hβ
  rcases le_total β 1 with h1 | h1
  · exact hK β hβ h1
  · have h0 : 0 < β := by linarith
    rw [h.inv β h0, g.inv β h0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK _ (inv_pos.2 h0).le (inv_le_one_of_one_le₀ h1)) (Real.sqrt_nonneg _)

/-- One improvement of the bound. -/
theorem improve (h : Sol C φ) (g : Sol C ψ) (hC : 0 < C) (e : φ 0 = ψ 0) {M δ : ℝ} (hM : 1 ≤ M)
    (hδ1 : δ ≤ 1) (hδ : δ * ψ 1 ≤ ψ 0) (hδ0 : 0 ≤ δ) (hb : ∀ β, 0 ≤ β → ψ β ≤ M * φ β) :
    ∀ β, 0 ≤ β → φ β ≤ (1 + (M - 1) * (1 - δ)) * ψ β := by
  refine extend h g fun β h0 h1 => ?_
  have hK : 0 ≤ (M - 1) * (1 - δ) := mul_nonneg (by linarith) (by linarith)
  rcases h0.eq_or_lt with rfl | h0
  · rw [e]
    nlinarith [g.pos 0 le_rfl]
  have i1 : ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) ≤ ∫ x in Ioi (0 : ℝ), M * (1 / ((x + β) * ψ x)) := by
    refine setIntegral_mono_on (h.eq β h0).1 ((g.eq β h0).1.const_mul _) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have p1 := h.pos x hx0.le
    have p2 := g.pos x hx0.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := mul_le_mul_of_nonneg_left (hb x hx0.le) (add_pos hx0 h0).le
    linarith
  rw [integral_const_mul] at i1
  have i2 := mul_le_mul_of_nonneg_left i1 (mul_pos hC h0).le
  have i3 := (h.eq β h0).2
  have i4 := (g.eq β h0).2
  have i5 : φ β ≤ ψ 0 + M * (ψ β - ψ 0) := by
    have : C * β * (M * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * ψ x)) = M * (ψ β - ψ 0) := by rw [i4]; ring
    linarith
  have i6 : δ * ψ β ≤ ψ 0 := (mul_le_mul_of_nonneg_left (g.le_one hC h0 h1) hδ0).trans hδ
  have i7 := mul_le_mul_of_nonneg_left i6 (by linarith : (0 : ℝ) ≤ M - 1)
  linarith

/-- **Uniqueness** under the symmetry. -/
theorem uniq (h : Sol C φ) (g : Sol C ψ) (hC : 0 < C) (e : φ 0 = ψ 0) : ∀ β, 0 ≤ β → φ β = ψ β := by
  have p0 := h.pos 0 le_rfl
  have q0 := g.pos 0 le_rfl
  have p1 := h.pos 1 zero_le_one
  have q1 := g.pos 1 zero_le_one
  have hP := h.zero_le_one hC
  have hQ := g.zero_le_one hC
  set B := max (φ 1) (ψ 1) with hB
  have B0 : 0 < B := lt_max_of_lt_left p1
  set δ := ψ 0 / B with hδ
  have d0 : 0 < δ := div_pos q0 B0
  have d1 : δ ≤ 1 := (div_le_one B0).2 (hQ.trans (le_max_right _ _))
  have dB : δ * B = ψ 0 := div_mul_cancel₀ _ B0.ne'
  let S : Set ℝ := {M | 1 ≤ M ∧ ∀ β, 0 ≤ β → φ β ≤ M * ψ β ∧ ψ β ≤ M * φ β}
  have start : ∀ {f k : ℝ → ℝ}, Sol C f → Sol C k → f 1 ≤ B → f 0 = ψ 0 → k 0 = ψ 0 → (∀ β, 0 < β → β ≤ 1 → k 0 ≤ k β) →
      ∀ β, 0 ≤ β → f β ≤ δ⁻¹ * k β := by
    intro f k hf hk f1 f0 k0 hk0
    refine extend hf hk fun β h0 h1 => ?_
    have a1 : f β ≤ B := by
      rcases h0.eq_or_lt with rfl | h0
      · exact (hf.zero_le_one hC).trans f1
      · exact (hf.le_one hC h0 h1).trans f1
    have a2 : ψ 0 ≤ k β := by
      rcases h0.eq_or_lt with rfl | h0
      · exact k0.ge
      · exact k0 ▸ hk0 β h0 h1
    calc f β ≤ B := a1
      _ = δ⁻¹ * ψ 0 := by rw [← dB, inv_mul_cancel_left₀ d0.ne']
      _ ≤ _ := by gcongr
  have low : ∀ {k : ℝ → ℝ}, Sol C k → ∀ β, 0 < β → β ≤ 1 → k 0 ≤ k β := by
    intro k hk β h0 _
    rw [(hk.eq β h0).2]
    have : 0 ≤ ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * k x) := by
      refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      have := hk.pos x hx0.le
      positivity
    have : 0 ≤ C * β * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * k x) := by positivity
    linarith
  have hne : S.Nonempty := ⟨δ⁻¹, (one_le_inv₀ d0).2 d1, fun β hβ =>
    ⟨start h g (le_max_left _ _) e rfl (low g) β hβ, start g h (le_max_right _ _) rfl e (low h) β hβ⟩⟩
  have hbd : BddBelow S := ⟨1, fun M hM => hM.1⟩
  have hin : sInf S ∈ S := by
    refine ⟨le_csInf hne fun M hM => hM.1, fun β hβ => ?_⟩
    have a := h.pos β hβ
    have b := g.pos β hβ
    exact ⟨(div_le_iff₀ b).1 (le_csInf hne fun M hM => (div_le_iff₀ b).2 (hM.2 β hβ).1),
      (div_le_iff₀ a).1 (le_csInf hne fun M hM => (div_le_iff₀ a).2 (hM.2 β hβ).2)⟩
  have h2 : 1 + (sInf S - 1) * (1 - δ) ∈ S := by
    have hM := hin.1
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 d1)], fun β hβ => ⟨?_, ?_⟩⟩
    · exact improve h g hC e hM d1 (by rw [← dB]; gcongr; exact le_max_right _ _) d0.le
        (fun β hβ => (hin.2 β hβ).2) β hβ
    · exact improve g h hC e.symm hM d1 (by rw [e, ← dB]; gcongr; exact le_max_left _ _) d0.le
        (fun β hβ => (hin.2 β hβ).1) β hβ
  have h3 := csInf_le hbd h2
  have h4 : sInf S = 1 := by
    refine le_antisymm ?_ hin.1
    by_contra hlt
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) d0]
  intro β hβ
  have h5 := hin.2 β hβ
  rw [h4, one_mul, one_mul] at h5
  exact le_antisymm h5.1 h5.2

end CriticalFK.P451
