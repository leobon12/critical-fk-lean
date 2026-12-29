import CriticalFK.P1777Count
import CriticalFK.P1311Estimate
import CriticalFK.P1361
import CriticalFK.P1335Plan

/-! P1777: `P1335.Gap1`: the prefix discrepancies of the rings take no level often (as in `P1311Estimate`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1777
open S03 ST1 I01 P1177
open P1311 (weight_bound mass_lower start_bit)

theorem mapLev_measurable (d : ℝ) : MeasurableSet {x : PalmSample | MapLev d x.2.1.1.1} := by
  have hm : Measurable fun x : PalmSample => MapLev d x.2.1.1.1 := by
    apply P191.measurable_sigma_out
    intro k
    exact (P191.measurable_class (n := ST4.size k) (fun M => MapLev d M)).comp (measurable_fst.comp measurable_fst)
  exact hm (t := {p | p}) trivial

/-- One area. -/
theorem slice_mass {C : ℝ} (hC : ∀ p, f p ≤ C) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ((finiteLaw k).prod Measure.count) {z : FiniteSample k × Flag (ST4.size k) | MapLev d z.1.1.1} ≤
      ENNReal.ofReal (4 * (k + 1) * (7776 * C ^ 2 * (k + 1) ^ 6 * err d (k + 1) / normalizedZ (k + 1))) := by
  have e : {z : FiniteSample k × Flag (ST4.size k) | MapLev d z.1.1.1} =
      ({y : ST1.Sample (ST4.size k) | MapLev d y.1} ×ˢ (univ : Set Seeds)) ×ˢ (univ : Set (Flag (ST4.size k))) := by
    ext z; simp
  have hs : IsProbabilityMeasure seedsLaw := inferInstance
  rw [e, Measure.prod_prod, finiteLaw, Measure.prod_prod, measure_univ, mul_one, Measure.count_apply_finite _ finite_univ,
    ENNReal.ofReal_mul (by positivity), mul_comm]
  refine mul_le_mul' (le_of_eq ?_) ?_
  · rw [Finite.toFinset_univ, Finset.card_univ, P84.flag_card, ← ENNReal.ofReal_natCast]
    congr 1; push_cast [ST4.size]; simp
  · have h := map_lev hC (ST4.size k) hd
    simpa [ST4.size] using h

theorem lev_mass {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, Real.exp 1 ≤ P →
    palmSource.withDensity (palmWeight P) {x | Localized R P x ∧ MapLev (ε * P) x.2.1.1.1} ≤
      ENNReal.ofReal (K * (P ^ 17 * Real.exp (-(ε ^ 2 / (8 * R) * Real.log P ^ 2)))) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  obtain ⟨K, hK, hw⟩ := weight_bound hR
  refine ⟨K * (7776 * (C ^ 2 + 1)) * R ^ 7, by positivity, fun P hP => ?_⟩
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  set d := ε * P with hd
  have hd0 : 0 < d := by positivity
  set E := Real.exp (-(ε ^ 2 / (8 * R) * Real.log P ^ 2)) with hE
  set S := {x : PalmSample | Localized R P x ∧ MapLev d x.2.1.1.1} with hS
  have hSm : MeasurableSet S := (measurableSet_localized R P).inter (mapLev_measurable d)
  have hA : areaCutoff R P ≤ R * P ^ 2 := div_le_self (by positivity) (by nlinarith)
  set N := ⌊areaCutoff R P⌋₊ with hN
  have hN1 : (N : ℝ) ≤ R * P ^ 2 := (Nat.floor_le (by unfold areaCutoff; positivity)).trans hA
  set T := ENNReal.ofReal (K * P ^ 3 * (7776 * (C ^ 2 + 1) * (R * P ^ 2) ^ 6 * E)) with hT
  have term : ∀ k : ℕ, ∫⁻ z, S.indicator (palmWeight P) ⟨k, z⟩ ∂((finiteLaw k).prod Measure.count) ≤
      if k ∈ Finset.range N then T else 0 := by
    intro k
    have hZ := P659.normalizedZ_pos (Nat.succ_pos k)
    split_ifs with hk
    · have hk1 : ((k : ℝ) + 1) ≤ areaCutoff R P := by
        have : k + 1 ≤ N := Finset.mem_range.1 hk
        have h1 := (Nat.le_floor_iff (by unfold areaCutoff; positivity)).1 this
        exact_mod_cast h1
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc _ ≤ ∫⁻ z, {z : FiniteSample k × Flag (ST4.size k) | MapLev d z.1.1.1}.indicator
              (fun _ => ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1))))) z ∂((finiteLaw k).prod Measure.count) := by
            refine lintegral_mono fun z => ?_
            by_cases hz : (⟨k, z⟩ : PalmSample) ∈ S
            · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ {z : FiniteSample k × Flag (ST4.size k) | MapLev d z.1.1.1} from hz.2)]
              exact hw P hP1 _ hz.1
            · rw [indicator_of_notMem hz]; exact zero_le
        _ ≤ ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1)))) *
              ENNReal.ofReal (4 * (k + 1) * (7776 * C ^ 2 * (k + 1) ^ 6 * err d (k + 1) / normalizedZ (k + 1))) :=
            (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl (slice_mass hC k hd0))
        _ ≤ T := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : err d (k + 1) ≤ E := by
              refine Real.exp_le_exp.2 (neg_le_neg ?_)
              push_cast
              rw [le_div_iff₀ (by positivity)]
              have h2 : ((k : ℝ) + 1) * Real.log P ^ 2 ≤ R * P ^ 2 := by
                rwa [areaCutoff, le_div_iff₀ (by positivity)] at hk1
              calc ε ^ 2 / (8 * R) * Real.log P ^ 2 * (8 * ((k : ℝ) + 1)) = ε ^ 2 / R * (((k : ℝ) + 1) * Real.log P ^ 2) := by field_simp
                _ ≤ ε ^ 2 / R * (R * P ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = d ^ 2 := by rw [hd]; field_simp
            have h3 : ((k : ℝ) + 1) ^ 6 ≤ (R * P ^ 2) ^ 6 := pow_le_pow_left₀ hk0.le (hk1.trans hA) 6
            have h4 : 0 < err d (k + 1) := Real.exp_pos _
            calc _ = K * P ^ 3 * (7776 * C ^ 2 * ((k : ℝ) + 1) ^ 6 * err d (k + 1)) := by field_simp
              _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul (mul_le_mul (by nlinarith) h3 (by positivity) (by positivity)) h1 h4.le (by positivity)
    · rw [lintegral_eq_zero_of_ae_eq_zero]
      refine Eventually.of_forall fun z => indicator_of_notMem (fun hz => hk ?_) _
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ areaCutoff R P := hz.1.1
      exact Finset.mem_range.2 ((Nat.le_floor_iff (by unfold areaCutoff; positivity)).2 h1)
  have h1 : palmSource.withDensity (palmWeight P) S ≤ ∑' k, if k ∈ Finset.range N then T else 0 := by
    rw [withDensity_apply _ hSm, ← lintegral_indicator hSm, palmSource, lintegral_sum_measure]
    exact ENNReal.tsum_le_tsum fun k => (lintegral_map_le _ (P191.measurable_sigma_in k).aemeasurable).trans (term k)
  refine h1.trans ?_
  rw [tsum_eq_sum (s := Finset.range N) fun k hk => ite_eq_right hk, Finset.sum_congr rfl fun k hk => ite_eq_left hk,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hT, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE0 : 0 < E := Real.exp_pos _
  calc (N : ℝ) * (K * P ^ 3 * (7776 * (C ^ 2 + 1) * (R * P ^ 2) ^ 6 * E)) ≤ (R * P ^ 2) * (K * P ^ 3 * (7776 * (C ^ 2 + 1) * (R * P ^ 2) ^ 6 * E)) :=
        mul_le_mul_of_nonneg_right hN1 (by positivity)
    _ = _ := by ring

theorem rate_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℝ => P ^ 17 * Real.exp (-(c * Real.log P ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.exp (L * (17 - c * L))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_atBot₀ ?_)
    exact tendsto_atBot_add_const_left atTop 17 (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)) |>.congr fun L => by
      simp [sub_eq_add_neg]
  refine (h1.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  have h2 : P ^ 17 = Real.exp (17 * Real.log P) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hP]; norm_cast
  rw [h2, ← Real.exp_add]
  simp only [Function.comp]
  congr 1; ring

theorem lev_tendsto {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Tendsto (fun P : ℝ => pairLaw P {x | Localized R P x ∧ MapLev (ε * P) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := lev_mass hR hε
  obtain ⟨c, hc, hm⟩ := mass_lower
  have h1 : Tendsto (fun P : ℝ => ENNReal.ofReal (c⁻¹ * (K * (P ^ 17 * Real.exp (-(ε ^ 2 / (8 * R) * Real.log P ^ 2)))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((rate_tendsto (show 0 < ε ^ 2 / (8 * R) by positivity)).const_mul K).const_mul c⁻¹)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1), hm] with P hP hmP
  rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_pos.2 hc).le, ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hmP) (h P hP)

/-- **The prefix discrepancies of the rings take no level often.** -/
theorem Gap1_of : CriticalFK.P1335.Gap1 := by
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := P1361.Gap1_of (η / 2) hη2
  filter_upwards [hloc, ENNReal.tendsto_nhds_zero.1 (lev_tendsto hR hε) (η / 2) hη2, eventually_gt_atTop (1 / ε)] with P h1 h2 hP
  have hd : 1 < ε * P := by rwa [div_lt_iff₀' hε] at hP
  have hb := measure_eq_zero_iff_ae_notMem.2 ((start_bit P).mono fun x hx (h : x ∈ {x : PalmSample | x.2.2.2 ≠ false}) => h hx)
  have hincl : {x | ¬ P1335.Thin (ε * P) x} ⊆ ({x | ¬ Localized R P x} ∪ {x | Localized R P x ∧ MapLev (ε * P) x.2.1.1.1}) ∪
      {x : PalmSample | x.2.2.2 ≠ false} := by
    intro x hx
    by_cases h0 : x.2.2.2 = false
    · by_cases h3 : Localized R P x
      · exact Or.inl (Or.inr ⟨h3, by_contra fun h4 => hx (thin_of h0 hd h4)⟩)
      · exact Or.inl (Or.inl h3)
    · exact Or.inr h0
  calc pairLaw P {x | ¬ P1335.Thin (ε * P) x} ≤ (pairLaw P {x | ¬ Localized R P x} + pairLaw P {x | Localized R P x ∧ MapLev (ε * P) x.2.1.1.1}) +
        pairLaw P {x : PalmSample | x.2.2.2 ≠ false} :=
        (measure_mono hincl).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (η / 2 + η / 2) + 0 := add_le_add (add_le_add h1 h2) hb.le
    _ = η := by rw [add_zero, ENNReal.add_halves]

end CriticalFK.P1777
#print axioms CriticalFK.P1777.Gap1_of
