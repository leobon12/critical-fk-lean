import CriticalFK.P76ChangeVariables
import CriticalFK.P76PVShift

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76

lemma integral_resolvent_piece {a b q y : ℝ} {ρ : ℝ → ℝ}
    (hab : a ≤ b) (hbq : b < q) (hyq : y < q)
    (hρ : ContinuousOn ρ (Icc a b)) (hne : ∀ w ∈ Icc a b, w ≠ y) :
    (∫ w in a..b, (1/(y-w)+1/(2*q-y-w))*ρ w) =
      ∫ s in (q-b)^2..(q-a)^2, ρ (q-sqrt s) / (s-(q-y)^2) := by
  have hc : ContinuousOn (fun w => (1/(y-w)+1/(2*q-y-w))*ρ w) (Icc a b) := by
    apply ContinuousOn.mul _ hρ
    apply ContinuousOn.add
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun w hw => sub_ne_zero.mpr (hne w hw).symm)
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun w hw => by have := hw.2; linarith)
  rw [integral_sqrt_coordinate hab hbq hc]
  apply intervalIntegral.integral_congr
  intro s hs
  have hAB : (q-b)^2 ≤ (q-a)^2 := by nlinarith
  rw [uIcc_of_le hAB] at hs
  have hs0 : 0 < s := (sq_pos_of_pos (sub_pos.mpr hbq)).trans_le hs.1
  have hsr : 0 < sqrt s := sqrt_pos.mpr hs0
  have hw := sqrt_coordinate_mem hab hbq hs
  have h₁ : y-(q-sqrt s) ≠ 0 := sub_ne_zero.mpr (hne _ hw).symm
  have h₂ : 2*q-y-(q-sqrt s) ≠ 0 := by linarith
  have h₃ : s-(q-y)^2 ≠ 0 := by
    intro he
    have hsq : (sqrt s)^2 = (q-y)^2 := by nlinarith [sq_sqrt hs0.le]
    have : sqrt s = q-y := by nlinarith [sq_nonneg (sqrt s-(q-y))]
    apply h₁
    linarith
  have h₂' : q*2-y-(q-sqrt s) ≠ 0 := by linarith
  field_simp [h₁, h₂, h₂', h₃, hsr.ne']
  linear_combination -2 * sqrt s * ρ (q-sqrt s) * (sq_sqrt hs0.le)

/-- The symmetric principal value in the original coordinate transforms to the
symmetric principal value in the squared coordinate. -/
lemma resolvent_hilbert {a b q : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hbq : b < q) (hρ : ContinuousOn ρ (Icc a b))
    (hPV : ∀ y ∈ Ioo a b,
      Tendsto (fun ε =>
        (∫ w in a..y-ε, (1/(y-w)+1/(2*q-y-w))*ρ w) +
          ∫ w in y+ε..b, (1/(y-w)+1/(2*q-y-w))*ρ w)
        (𝓝[>] 0) (𝓝 (y/2))) :
    F03.HilbertEquation ((q-b)^2) ((q-a)^2) q (fun s => ρ (q-sqrt s)) := by
  intro t ht
  have ht0 : 0 < t := (square_coordinate_order hab hbq).1.trans ht.1
  have hst : 0 < sqrt t := sqrt_pos.mpr ht0
  have hy := sqrt_coordinate_mem_open hab hbq ht
  have hyq : q-sqrt t < q := by linarith
  apply hilbert_of_asymmetric (transformed_continuous hab.le hbq hρ) ht hst
  have he : (fun ε =>
      (∫ w in a..q-sqrt t-ε, (1/(q-sqrt t-w)+1/(2*q-(q-sqrt t)-w))*ρ w) +
        ∫ w in q-sqrt t+ε..b, (1/(q-sqrt t-w)+1/(2*q-(q-sqrt t)-w))*ρ w)
      =ᶠ[𝓝[>] 0] asymmetricHilbert ((q-b)^2) ((q-a)^2) (fun s => ρ (q-sqrt s)) t (sqrt t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr hy.1)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr hy.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεa hεb
    change 0 < ε at hε
    have hL : a ≤ q-sqrt t-ε := by linarith
    have hR : q-sqrt t+ε ≤ b := by linarith
    have hρL := hρ.mono (Icc_subset_Icc le_rfl (by linarith : q-sqrt t-ε ≤ b))
    have hρR := hρ.mono (Icc_subset_Icc (by linarith : a ≤ q-sqrt t+ε) le_rfl)
    rw [integral_resolvent_piece hL (by linarith) hyq hρL
        (fun w hw => by linarith [hw.2]),
      integral_resolvent_piece hR hbq hyq hρR (fun w hw => by linarith [hw.1])]
    have hs : (q-(q-sqrt t))^2 = t := by simpa using sq_sqrt ht0.le
    have hsL : (q-(q-sqrt t-ε))^2 = t+2*sqrt t*ε+ε^2 := by
      nlinarith [sq_sqrt ht0.le]
    have hsR : (q-(q-sqrt t+ε))^2 = t-2*sqrt t*ε+ε^2 := by
      nlinarith [sq_sqrt ht0.le]
    rw [hs, hsL, hsR]
    exact add_comm _ _
  exact (hPV _ hy).congr' he

lemma hilbert_resolvent {a b q : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hbq : b < q) (hρ : ContinuousOn ρ (Icc a b))
    (hPV : F03.HilbertEquation ((q-b)^2) ((q-a)^2) q (fun s => ρ (q-sqrt s))) :
    ∀ y ∈ Ioo a b,
      Tendsto (fun ε =>
        (∫ w in a..y-ε, (1/(y-w)+1/(2*q-y-w))*ρ w) +
          ∫ w in y+ε..b, (1/(y-w)+1/(2*q-y-w))*ρ w)
        (𝓝[>] 0) (𝓝 (y/2)) := by
  intro y hy
  have hyq : y < q := hy.2.trans hbq
  have ht : (q-y)^2 ∈ Ioo ((q-b)^2) ((q-a)^2) := by
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hbq),
      mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hyq)]
  have hlim := asymmetric_of_hilbert (transformed_continuous hab.le hbq hρ)
    ht (sub_pos.mpr hyq) (hPV _ ht)
  rw [sqrt_sq (sub_pos.mpr hyq).le, sub_sub_cancel] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hy.1)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr hy.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεa hεb
  change 0 < ε at hε
  have hL : a ≤ y-ε := by linarith
  have hR : y+ε ≤ b := by linarith
  have hρL := hρ.mono (Icc_subset_Icc le_rfl (by linarith : y-ε ≤ b))
  have hρR := hρ.mono (Icc_subset_Icc (by linarith : a ≤ y+ε) le_rfl)
  rw [integral_resolvent_piece hL (by linarith) hyq hρL
      (fun w hw => by linarith [hw.2]),
    integral_resolvent_piece hR hbq hyq hρR (fun w hw => by linarith [hw.1])]
  have h₁ : (q-(y-ε))^2 = (q-y)^2+2*(q-y)*ε+ε^2 := by ring
  have h₂ : (q-(y+ε))^2 = (q-y)^2-2*(q-y)*ε+ε^2 := by ring
  rw [h₁, h₂]
  exact add_comm _ _

end CriticalFK.P76
