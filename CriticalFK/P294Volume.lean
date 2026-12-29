import CriticalFK.S45Statements

/-!
# P294, part 1: two volume estimates

* `volume_thickening_le`: a box count `N_n(A) ≤ C (2^n)^d` bounds the area of the `r`-neighbourhood of `A` by `C' r^(2-d)`.
* `lintegral_image_ball_le` (Tonelli): the mean over `z` of the area of `S(B(z,R)) ∩ W` is at most `π R²` times the area
  of `S(K') ∩ W`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology InteractingSLE.Dimension
open scoped ENNReal

namespace CriticalFK.P294

theorem volume_ball_eq (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr]
  congr 1
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- Area of a neighbourhood from the box count. -/
theorem volume_thickening_le {A : Set ℂ} (hA : Bornology.IsBounded A) {C d : ℝ} (hC : 0 ≤ C) (hd : d < 2)
    (h : ∀ᶠ n : ℕ in atTop, (dyadicCount n A : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ d) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo 0 r₀,
      volume (thickening r A) ≤ ENNReal.ofReal (C' * r ^ (2 - d)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  refine ⟨C * (4 * Real.pi) * 2 ^ (2 - d), by positivity, (1 / 2 : ℝ) ^ (n₀ + 1), by positivity, ?_⟩
  rintro r ⟨hr, hr1⟩
  have hr1' : r ≤ 1 := hr1.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr hr1' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hn : n₀ ≤ n := by
    by_contra hlt
    have : (1 / 2 : ℝ) ^ (n₀ + 1) ≤ (1 / 2) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hfin := dyadicHits_finite (n := n) hA
  set q : ℝ := (1 / 2 : ℝ) ^ n with hq
  have hq0 : 0 < q := by positivity
  have hq2 : (2 : ℝ) ^ n = q⁻¹ := by rw [hq, one_div, inv_pow, inv_inv]
  have hsub : thickening r A ⊆ ⋃ k ∈ hfin.toFinset, ball (dyadicCenter n k) (2 * q) := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := mem_thickening_iff.1 hu
    have hxs := mem_dyadicSquare_floor n x
    refine mem_iUnion₂.2 ⟨_, hfin.mem_toFinset.2 ⟨x, hxs, hx⟩, ?_⟩
    have h1 : dist x (dyadicCenter n (⌊x.re * 2 ^ n⌋, ⌊x.im * 2 ^ n⌋)) ≤ q :=
      (dist_dyadicCenter_le hxs).trans_eq (by rw [hq2, one_div, inv_inv])
    rw [mem_ball]
    calc _ ≤ dist u x + dist x _ := dist_triangle _ _ _
      _ < q + q := add_lt_add_of_lt_of_le (hux.trans_le hn2) h1
      _ = 2 * q := by ring
  have hcard : ((hfin.toFinset.card : ℕ) : ℝ) ≤ C * (q⁻¹) ^ d := by
    have := hn₀ n hn
    rwa [dyadicCount, Set.ncard_eq_toFinset_card _ hfin, hq2] at this
  have hq3 : q ≤ 2 * r := by
    have : (1 / 2 : ℝ) ^ (n + 1) = q / 2 := by rw [pow_succ, hq]; ring
    rw [this] at hn1; linarith
  calc volume (thickening r A) ≤ ∑ k ∈ hfin.toFinset, volume (ball (dyadicCenter n k) (2 * q)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = ENNReal.ofReal (hfin.toFinset.card * (Real.pi * (2 * q) ^ 2)) := by
        simp_rw [volume_ball_eq _ (by positivity : 0 ≤ 2 * q)]
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e : (q⁻¹) ^ d * q ^ 2 = q ^ (2 - d) := by
          rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_add hq0]
          congr 1; push_cast; ring
        calc (hfin.toFinset.card : ℝ) * (Real.pi * (2 * q) ^ 2)
            ≤ C * (q⁻¹) ^ d * (Real.pi * (2 * q) ^ 2) := by gcongr
          _ = C * (4 * Real.pi) * ((q⁻¹) ^ d * q ^ 2) := by ring
          _ = C * (4 * Real.pi) * q ^ (2 - d) := by rw [e]
          _ ≤ C * (4 * Real.pi) * (2 * r) ^ (2 - d) := by
              have : 0 ≤ 2 - d := by linarith
              gcongr
          _ = _ := by rw [Real.mul_rpow (by norm_num) hr.le]; ring

/-- Tonelli for the images of the disks of radius `R` (with a measurable majorant, so that sums can be integrated). -/
theorem lintegral_image_ball_le {S : ℂ → ℂ} {K K' W : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (hK' : IsCompact K')
    (hS : ContinuousOn S K') (hinj : InjOn S K') (hW : MeasurableSet W) (hK : ∀ z ∈ K, ball z R ⊆ K') :
    ∃ f : ℂ → ℝ≥0∞, Measurable f ∧ (∀ z ∈ K, volume (S '' ball z R ∩ W) ≤ f z) ∧
      ∫⁻ z, f z ≤ ENNReal.ofReal (Real.pi * R ^ 2) * volume (S '' K' ∩ W) := by
  set P : Set (ℂ × ℂ) := {p | p.2 ∈ K' ∧ dist p.2 p.1 < R} with hP
  have hPm : MeasurableSet P :=
    (measurable_snd hK'.measurableSet).inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  set F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, S p.2) with hF
  have hFc : ContinuousOn F P := continuousOn_fst.prodMk (hS.comp continuousOn_snd fun p hp => hp.1)
  have hFi : InjOn F P := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
    simp only [hF, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hinj hp.1 hp'.1 h.2)
  set E : Set (ℂ × ℂ) := F '' P ∩ {p | p.2 ∈ W} with hE
  have hEm : MeasurableSet E := (hPm.image_of_continuousOn_injOn hFc hFi).inter (measurable_snd hW)
  have hSK : MeasurableSet (S '' K' ∩ W) := (hK'.image_of_continuousOn hS).measurableSet.inter hW
  refine ⟨fun z => volume (Prod.mk z ⁻¹' E), measurable_measure_prodMk_left hEm, fun z hz => measure_mono ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxW⟩
    exact ⟨⟨(z, x), ⟨hK z hz hx, hx⟩, rfl⟩, hxW⟩
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' E)
    _ = ∫⁻ u, volume ((fun z => (z, u)) ⁻¹' E) := by
        rw [← Measure.prod_apply hEm, Measure.prod_apply_symm hEm]
    _ ≤ ∫⁻ u, (S '' K' ∩ W).indicator (fun _ => ENNReal.ofReal (Real.pi * R ^ 2)) u := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ S '' K' ∩ W
        · rw [indicator_of_mem hu]
          obtain ⟨⟨x, hx, rfl⟩, -⟩ := hu
          rw [← volume_ball_eq x hR]
          refine measure_mono ?_
          rintro z ⟨⟨⟨a, b⟩, hab, h⟩, -⟩
          simp only [hF, Prod.mk.injEq] at h
          have hb := hinj hab.1 hx h.2
          have h2 := hab.2
          simp only at hb h2
          rw [mem_ball, dist_comm, ← h.1, ← hb]
          exact h2
        · rw [indicator_of_notMem hu, nonpos_iff_eq_zero]
          convert measure_empty (μ := (volume : Measure ℂ))
          refine eq_empty_of_forall_notMem ?_
          rintro z ⟨⟨⟨a, b⟩, hab, h⟩, hW'⟩
          simp only [hF, Prod.mk.injEq] at h
          exact hu ⟨⟨b, hab.1, h.2⟩, hW'⟩
    _ = _ := by rw [lintegral_indicator hSK, setLIntegral_const]

end CriticalFK.P294
