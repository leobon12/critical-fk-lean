import CriticalFK.F03Arcsine
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- Integration by parts away from the Hilbert singularity. The derivative
may be unbounded at the endpoints, provided it is integrable. -/
lemma hilbert_integral_parts {a b t : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hder : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume a b)
    (ht : ∀ x ∈ Icc a b, x ≠ t) :
    (∫ x in a..b, f x / (x - t)) = F b / (b - t) - F a / (a - t) +
      ∫ x in a..b, F x / (x - t) ^ 2 := by
  have hk : ContinuousOn (fun x : ℝ => 1 / (x - t)) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun x hx => sub_ne_zero.mpr (ht x hx))
  have hprod : IntervalIntegrable (fun x => f x / (x - t)) volume a b := by
    simpa only [div_eq_mul_inv, one_div] using hf.mul_continuousOn
      (by simpa only [uIcc_of_le hab, one_div] using hk)
  have hsq : ContinuousOn (fun x => F x / (x - t) ^ 2) (Icc a b) :=
    hF.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun x hx => pow_ne_zero 2 (sub_ne_zero.mpr (ht x hx)))
  have hsqint : IntervalIntegrable (fun x => F x / (x - t) ^ 2) volume a b :=
    hsq.intervalIntegrable_of_Icc hab
  have hD : ∀ x ∈ Ioo a b,
      HasDerivAt (fun x => F x / (x - t)) (f x / (x - t) - F x / (x - t) ^ 2) x := by
    intro x hx
    convert! (hder x hx).div ((hasDerivAt_id x).sub_const t)
      (sub_ne_zero.mpr (ht x ⟨hx.1.le, hx.2.le⟩)) using 1
    simp only [id_eq]
    field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hF.div (continuousOn_id.sub continuousOn_const)
      (fun x hx => sub_ne_zero.mpr (ht x hx))) hD (hprod.sub hsqint)
  rw [intervalIntegral.integral_sub hprod hsqint] at hFTC
  simp only [Pi.div_apply, Pi.sub_apply, id_eq] at hFTC
  linarith

/-- At a maximum of a primitive, all the remaining kernel terms have one sign. -/
lemma hilbert_truncation_le_at_max {A B t ε : ℝ} {F f : ℝ → ℝ}
    (ht : t ∈ Ioo A B) (hε : 0 < ε)
    (hεA : ε ≤ t - A) (hεB : ε ≤ B - t)
    (hF : ContinuousOn F (Icc A B))
    (hder : ∀ x ∈ Ioo A B, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume A B)
    (hleft : F A = 0) (hright : F B = 0)
    (hmax : ∀ x ∈ Icc A B, F x ≤ F t) :
    truncatedHilbert A B f t ε ≤
      -(F (t - ε) - F t) / ε - (F (t + ε) - F t) / ε -
        F t / (t - A) - F t / (B - t) := by
  let G : ℝ → ℝ := fun x => F x - F t
  have hAc : A ≤ t - ε := by linarith
  have hcB : t + ε ≤ B := by linarith
  have hsubL : Icc A (t - ε) ⊆ Icc A B := Icc_subset_Icc le_rfl (by linarith [ht.2])
  have hsubR : Icc (t + ε) B ⊆ Icc A B := Icc_subset_Icc (by linarith [ht.1]) le_rfl
  have hGL : ContinuousOn G (Icc A (t - ε)) :=
    (hF.sub continuousOn_const).mono hsubL
  have hGR : ContinuousOn G (Icc (t + ε) B) :=
    (hF.sub continuousOn_const).mono hsubR
  have hL := hilbert_integral_parts (t := t) hAc hGL
    (fun x hx => ((hder x ⟨hx.1, by linarith [hx.2, ht.2]⟩).sub_const (F t)))
    (hf.mono_set (by
      rw [uIcc_of_le hAc, uIcc_of_le (ht.1.le.trans ht.2.le)]
      exact hsubL))
    (fun x hx => by linarith [hx.2])
  have hR := hilbert_integral_parts (t := t) hcB hGR
    (fun x hx => ((hder x ⟨by linarith [hx.1, ht.1], hx.2⟩).sub_const (F t)))
    (hf.mono_set (by
      rw [uIcc_of_le hcB, uIcc_of_le (ht.1.le.trans ht.2.le)]
      exact hsubR))
    (fun x hx => by linarith [hx.1])
  have negL : (∫ x in A..t - ε, G x / (x - t) ^ 2) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hAc (fun x hx =>
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax x (hsubL hx))) (sq_nonneg (x - t))))
    simpa only [G, intervalIntegral.integral_neg, neg_nonneg] using h
  have negR : (∫ x in t + ε..B, G x / (x - t) ^ 2) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hcB (fun x hx =>
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax x (hsubR hx))) (sq_nonneg (x - t))))
    simpa only [G, intervalIntegral.integral_neg, neg_nonneg] using h
  unfold truncatedHilbert
  rw [hL, hR]
  dsimp [G] at *
  rw [hleft, hright]
  have hden : A - t = -(t - A) := by ring
  simp only [zero_sub, sub_sub_cancel_left, add_sub_cancel_left, hden, div_neg,
    neg_div, neg_neg]
  linarith

end CriticalFK.F03
