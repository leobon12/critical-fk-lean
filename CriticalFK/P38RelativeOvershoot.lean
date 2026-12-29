import CriticalFK.P38RadiusOvershoot
import CriticalFK.P38CrossingDefs

/-! The overshoot bound in scale-invariant form, and its consequence for
the radius at the first crossing of a positive level. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1022 P1093

theorem uniform_pointRadius_relative_overshoot (h : S43.U6_1a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ a : ℝ, 0 < a →
      ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U, ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k | ∃ n, a ≤ pointRadius U c z n k ∧
        pointRadius U c z (n + 1) k < a * b} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq0, hq1, p, hp0, _, hocc⟩ := exists_uniform_scale_occupation h
  obtain ⟨C, hC, α, hα, htail⟩ := exists_root_radius_power_tail h
  have hlim := radius_power_sum_tendsto (t := 1) (C := C)
    hq0 hq1 zero_le_one hC.le hα hp0.ne'
  obtain ⟨L, hL, he⟩ := ((eventually_gt_atTop (64 : ℝ)).and
    (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε))).exists
  have hL0 : 0 < L := by linarith
  refine ⟨1 / L, by positivity, (div_lt_one hL0).2 (by linarith), ?_⟩
  intro a ha U hU z hz c
  apply le_trans (geometric_overshoot_bound (X := pointRadius U c z)
    (t := a * (1 / L)) ha hq0 hq1
    (w := fun j => ENNReal.ofReal (C * (1 / radiusScale L q j) ^ α))
    (C := p⁻¹) (fun j => hocc U hU z hz c _ _ (radiusScale_step hq0.ne' j).le) ?_) he.le
  intro j n
  have hLj := radiusScale_pos hL0 hq0 j
  have hLa := radiusScale_ge hL0.le hq0 hq1 j
  have hδ : 0 < 1 / radiusScale L q j := by positivity
  have hδ' : 1 / radiusScale L q j < 1 / 64 := by
    apply (div_lt_iff₀ hLj).2
    linarith
  have hb := point_radius_transition_bound h hU c hz
    (radiusScale a q j) (radiusScale a q (j + 1)) (a * (1 / L)) 1
    (ENNReal.ofReal (C * (1 / radiusScale L q j) ^ α)) (fun V hV hz d hVa _ => by
      rw [one_mul]
      apply le_trans (measure_mono (fun k (hk : SmallPointCell V (rootLayer V d k) z
        (a * (1 / L))) => ?_)) (htail V hV z hz d _ hδ hδ')
      obtain ⟨i, hi, hcr⟩ := hk
      refine ⟨i, hi, hcr.trans_le ?_⟩
      calc
        a * (1 / L) = (1 / radiusScale L q j) * radiusScale a q j := by
          simp only [radiusScale]
          field_simp
        _ ≤ (1 / radiusScale L q j) * conformalRadius V z :=
          mul_le_mul_of_nonneg_left hVa hδ.le) n
  simpa only [one_mul] using hb

theorem uniform_crossing_radius_lower (h : S43.U6_1a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a →
      ∀ U : Window, S43.BoundedDisk U → (0 : ℂ) ∈ points U →
      a < conformalRadius U 0 → ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k |
        pointRadius U c 0 (radiusStop a U c k) k < a * b} ≤ ENNReal.ofReal ε := by
  obtain ⟨b, hb, _, hbound⟩ := uniform_pointRadius_relative_overshoot h ε hε
  refine ⟨b, hb, ?_⟩
  intro a ha U hU hz hroot c
  apply le_trans (measure_mono_ae ?_) (hbound a ha U hU 0 hz c)
  filter_upwards [ae_crossing_exists h ha hU c hz] with k hk hbad
  let n := radiusStop a U c k
  have hn : CrossAt a n U c k := (crossing_iff_stop hk n).2 rfl
  have hn0 : n ≠ 0 := by
    intro he
    have hr := hn.1
    rw [he] at hr
    exact not_le_of_gt hroot hr
  refine ⟨n - 1, (hn.2 _ (Nat.sub_one_lt hn0)).le, ?_⟩
  simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)] using hbad

#print axioms uniform_pointRadius_relative_overshoot
#print axioms uniform_crossing_radius_lower
end CriticalFK.P38
