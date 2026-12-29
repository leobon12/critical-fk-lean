import CriticalFK.P38RadiusOccupation
import CriticalFK.P38RadiusPowerTail
import CriticalFK.P38GeometricOvershoot

/-! Uniform overshoot control for the point-containing branch. A large root
cannot jump directly from a sufficiently large conformal radius to a fixed
small one, except with uniformly small probability. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

theorem uniform_pointRadius_overshoot (h : S43.U6_1a)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ L : ℝ, 64 * t < L ∧ ∀ U : Window, S43.BoundedDisk U →
      ∀ z ∈ points U, ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k | ∃ n, L ≤ pointRadius U c z n k ∧
        pointRadius U c z (n + 1) k < t} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq0, hq1, p, hp0, _, hocc⟩ := exists_uniform_scale_occupation h
  obtain ⟨C, hC, α, hα, htail⟩ := exists_root_radius_power_tail h
  have hlim := radius_power_sum_tendsto (C := C) hq0 hq1 ht.le hC.le hα hp0.ne'
  obtain ⟨L, hL, he⟩ := ((eventually_gt_atTop (64 * t)).and
    (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε))).exists
  have hL0 : 0 < L := (mul_pos (by norm_num) ht).trans hL
  refine ⟨L, hL, ?_⟩
  intro U hU z hz c
  apply le_trans (geometric_overshoot_bound (X := pointRadius U c z)
    (t := t) hL0 hq0 hq1
    (w := fun j => ENNReal.ofReal (C * (t / radiusScale L q j) ^ α))
    (C := p⁻¹) (fun j => hocc U hU z hz c _ _ (radiusScale_step hq0.ne' j).le) ?_)
    he.le
  intro j n
  have ha := radiusScale_pos hL0 hq0 j
  have hLa := radiusScale_ge hL0.le hq0 hq1 j
  have hδ : 0 < t / radiusScale L q j := div_pos ht ha
  have hδ' : t / radiusScale L q j < 1 / 64 := by
    apply (div_lt_iff₀ ha).2
    linarith
  have hb := point_radius_transition_bound h hU c hz
    (radiusScale L q j) (radiusScale L q (j + 1)) t 1
    (ENNReal.ofReal (C * (t / radiusScale L q j) ^ α)) (fun V hV hz d hVa _ => by
      rw [one_mul]
      apply le_trans (measure_mono (fun k (hk : SmallPointCell V (rootLayer V d k) z t) => ?_))
        (htail V hV z hz d (t / radiusScale L q j) hδ hδ')
      obtain ⟨i, hi, hcr⟩ := hk
      refine ⟨i, hi, hcr.trans_le ?_⟩
      calc
        t = (t / radiusScale L q j) * radiusScale L q j :=
          (div_mul_cancel₀ _ ha.ne').symm
        _ ≤ (t / radiusScale L q j) * conformalRadius V z :=
          mul_le_mul_of_nonneg_left hVa hδ.le) n
  simpa only [one_mul] using hb

theorem exists_intermediate_of_no_overshoot {X : ℕ → ℝ} {t L : ℝ}
    (hL : 0 < L) (h0 : L ≤ X 0) (htend : Tendsto X atTop (𝓝 0))
    (hj : ¬ ∃ n, L ≤ X n ∧ X (n + 1) < t) :
    ∃ n, 0 < n ∧ t ≤ X n ∧ X n < L := by
  have he : ∃ n, X n < L := (htend.eventually_lt_const hL).exists
  let n := Nat.find he
  have hn : X n < L := Nat.find_spec he
  have hn0 : n ≠ 0 := by intro he; exact not_lt_of_ge h0 (he ▸ hn)
  have hm : L ≤ X (n - 1) := le_of_not_gt (Nat.find_min he (Nat.sub_one_lt hn0))
  have ht : t ≤ X n := by
    by_contra! ht
    exact hj ⟨n - 1, hm, by simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)] using ht⟩
  exact ⟨n, Nat.pos_of_ne_zero hn0, ht, hn⟩

theorem uniform_pointRadius_intermediate (h : S43.U6_1a)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ L : ℝ, 64 * t < L ∧ ∀ U : Window, S43.BoundedDisk U →
      ∀ z ∈ points U, L ≤ conformalRadius U z → ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k | ¬ ∃ n, 0 < n ∧ t ≤ pointRadius U c z n k ∧
        pointRadius U c z n k < L} ≤ ENNReal.ofReal ε := by
  obtain ⟨L, hL, hbound⟩ := uniform_pointRadius_overshoot h t ε ht hε
  refine ⟨L, hL, ?_⟩
  intro U hU z hz hroot c
  apply le_trans (measure_mono_ae ?_) (hbound U hU z hz c)
  filter_upwards [ae_pointRadius_tendsto_zero h hU c hz] with k hk hbad
  by_contra hn
  exact hbad (exists_intermediate_of_no_overshoot ((mul_pos (by norm_num) ht).trans hL)
    hroot hk hn)

#print axioms uniform_pointRadius_overshoot
#print axioms uniform_pointRadius_intermediate

end CriticalFK.P38
