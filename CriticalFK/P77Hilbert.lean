import CriticalFK.S03StatementsAnalytic
import CriticalFK.F03HilbertInversion
import CriticalFK.F03Eta
import CriticalFK.F03Endpoints
import CriticalFK.F03Density
import CriticalFK.P76Hilbert
import CriticalFK.P76Bounds

/-! E3.4, and the facts about the actual selected cut which follow from the
Hilbert setup alone. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P77
open S03

/-- E3.4 without any hypothesis. -/
theorem E3_4_of : CriticalFK.S03.E3_4 := by
  rintro a b q R ⟨ha, hab, hc, _, hl, hr, hPV⟩
  exact F03.hilbert_inversion ha hab hc hl hr hPV

/-- Normalization for arbitrary Hilbert data. -/
theorem normalization {a b q : ℝ} {R : ℝ → ℝ} (h : HilbertData a b q R)
    (hm : F03.densityMass a b R = 1) :
    q^2-a*b*F03.moment a b (-1)^2 = 8 := by
  obtain ⟨ha, hab, hc, _, hl, hr, hPV⟩ := h
  exact F03.normalized_hilbert_identity ha hab hc hl hr hPV hm

lemma X_pos : 0 < X := by unfold X; positivity

lemma X_sq : X^2 = 1/32 := by
  unfold X
  rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma cStar_pos : 0 < cStar := by unfold cStar F03.cStar; positivity

lemma cStar_sq : cStar^2 = 8 := sq_sqrt (by norm_num)

lemma c_pos {x : ℝ} (hx : 0 < x) : 0 < c x := by unfold c; positivity

lemma c_X : c X = cStar := by
  have h : c X^2 = cStar^2 := by
    rw [cStar_sq]
    unfold c
    rw [div_pow, mul_pow, X_sq]
    norm_num
  exact (sq_eq_sq₀ (c_pos X_pos).le cStar_pos.le).mp h

lemma eight_div_c_sq {x : ℝ} (hx : 0 < x) : 8/c x^2 = x^2/X^2 := by
  rw [X_sq]
  unfold c
  field_simp
  norm_num

/-- The fallback cut has equal endpoints. -/
lemma fallback {x : ℝ} (h : ¬∃ C, IsResolvent x C) :
    A x = c x^2 ∧ betaSq x = c x^2 := by
  have hs : spectralCut x = ⟨0, 0, fun _ => 0⟩ := by simp [spectralCut, h]
  simp [A, betaSq, cutA, cutB, alpha, beta, hs]

/-- The Hilbert setup excludes the fallback cut. -/
theorem resolvent_of_setup (h : CriticalFK.S03.U3_hilbertSetup) :
    CriticalFK.S03.U3_resolvent := by
  intro x hx hxX
  by_cases hC : ∃ C, IsResolvent x C
  · exact P76.spectralCut_isResolvent_of_exists hC
  · obtain ⟨ha, hb⟩ := fallback hC
    exact absurd (h x hx hxX).1.2.1 (by rw [ha, hb]; exact lt_irrefl _)

/-- So does the actual normalization equation. -/
theorem resolvent_of_endpoint (h : CriticalFK.S03.U3_endpoint) :
    CriticalFK.S03.U3_resolvent := by
  intro x hx hxX
  by_cases hC : ∃ C, IsResolvent x C
  · exact P76.spectralCut_isResolvent_of_exists hC
  · exfalso
    obtain ⟨ha, hb⟩ := fallback hC
    have hn := (h.2.1 x hx hxX).1
    have hcp := c_pos hx
    have harc (θ : ℝ) : F03.arcSqrt (c x^2) (c x^2) θ = c x := by
      unfold F03.arcSqrt
      rw [← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hcp.le]
    have hm : F03.moment (c x^2) (c x^2) (-1) = (c x)⁻¹ := by
      simp only [F03.moment, harc, F03.angleAverage_const, zpow_neg_one]
    rw [ha, hb, hm] at hn
    field_simp at hn
    norm_num at hn

/-- Everything needed about the endpoints of the actual selected cut. -/
structure Actual (x : ℝ) : Prop where
  A_pos : 0 < A x
  lt : A x < betaSq x
  mean : F03.moment (A x) (betaSq x) 1 = c x
  norm : c x^2-A x*betaSq x*F03.moment (A x) (betaSq x) (-1)^2 = 8
  alpha_eq : alpha x (spectralCut x) = sqrt (A x)
  beta_eq : beta x (spectralCut x) = sqrt (betaSq x)
  moments : ∀ p : ℕ, F p x = F03.diskMoment (A x) (betaSq x) (c x) p

theorem actual (h : CriticalFK.S03.U3_resolvent) {x : ℝ} (hx : 0 < x) (hxX : x < X) :
    Actual x := by
  have hC := h x hx hxX
  obtain ⟨hD, hm, _, hF⟩ := P76.isResolvent_hilbert hC
  obtain ⟨hmean, heq⟩ := E3_4_of _ _ _ _ hD
  obtain ⟨hl, hr, _, _, hbc, _⟩ := hC
  refine ⟨hD.1, hD.2.1, hmean, normalization hD hm, ?_, ?_, ?_⟩
  · exact (sqrt_sq (by unfold alpha; linarith)).symm
  · exact (sqrt_sq (by unfold beta; linarith)).symm
  · intro p
    rw [hF p]
    unfold F03.diskMoment
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hD.2.1.le] at ht
    simp only [heq t ht]
    rfl

end CriticalFK.P77
