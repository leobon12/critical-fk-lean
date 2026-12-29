import CriticalFK.P1311Count
import CriticalFK.P1311Mass

/-! P1311: `SliceEstimate`, from the tightness of area and perimeters alone (`P1177.Gap1`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1311
open S03 ST1 I01 P1177

theorem f_lower : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, c / ((p : ℝ) + 1) ^ 2 ≤ f p := by
  obtain ⟨C₁, C₂, h1, h2, h⟩ := P494.disk_bounds.2.2.1
  refine ⟨C₁ * Real.log 2, mul_pos h1 (Real.log_pos one_lt_two), fun p => le_trans ?_ (h p).1⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) h1.le) (by positivity)
  linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- The Palm weight on the localized set. -/
theorem weight_bound {R : ℝ} (hR : 0 < R) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 1 ≤ P → ∀ x : PalmSample, Localized R P x →
    palmWeight P x ≤ ENNReal.ofReal (K * P ^ 3 * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1)))) := by
  obtain ⟨c, hc, hf⟩ := f_lower
  refine ⟨(R + 1) ^ 4 / c ^ 2, by positivity, fun P hP x ⟨_, hb, hr⟩ => ?_⟩
  have hP0 : 0 < P := by linarith
  have hZ := P659.normalizedZ_pos (Nat.succ_pos x.1)
  have low : ∀ a : ℕ, (a : ℝ) ≤ R * P → c / ((R + 1) * P) ^ 2 ≤ f a := fun a ha => by
    refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_) (hf a)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  unfold palmWeight
  split_ifs
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := low _ hb
    have h2 := low _ hr
    have h0 : 0 < c / ((R + 1) * P) ^ 2 := by positivity
    have h3 : (c / ((R + 1) * P) ^ 2) * (c / ((R + 1) * P) ^ 2) ≤ f (palmBlue x) * f (palmRed x) := mul_le_mul h1 h2 h0.le (h0.le.trans h1)
    have h4 : perimeterDensity P (palmBlue x) ≤ 1 / P := by
      refine (P659.density_bound hP0 _).trans (div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hP0.le)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hP0.le
    have h5 : 0 ≤ normalizedZ (x.1 + 1) / (4 * (x.1 + 1)) := by positivity
    calc _ = perimeterDensity P (palmBlue x) * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / (f (palmBlue x) * f (palmRed x)) := by
          rw [mul_div_assoc', div_div]; ring_nf
      _ ≤ 1 / P * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / ((c / ((R + 1) * P) ^ 2) * (c / ((R + 1) * P) ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h4 h5) (by positivity) h3
      _ = _ := by field_simp
  · exact zero_le

theorem mapBad_measurable (d : ℝ) : MeasurableSet {x : PalmSample | MapBad d x.2.1.1.1} := by
  have hm : Measurable fun x : PalmSample => MapBad d x.2.1.1.1 := by
    apply P191.measurable_sigma_out
    intro k
    exact (P191.measurable_class (n := ST4.size k) (fun M => MapBad d M)).comp (measurable_fst.comp measurable_fst)
  exact hm (t := {p | p}) trivial

/-- One area. -/
theorem slice_mass {C : ℝ} (hC : ∀ p, f p ≤ C) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ((finiteLaw k).prod Measure.count) {z : FiniteSample k × Flag (ST4.size k) | MapBad d z.1.1.1} ≤
      ENNReal.ofReal (4 * (k + 1) * (864 * C ^ 2 * (k + 1) ^ 5 * err d (k + 1) / normalizedZ (k + 1))) := by
  have e : {z : FiniteSample k × Flag (ST4.size k) | MapBad d z.1.1.1} =
      ({y : ST1.Sample (ST4.size k) | MapBad d y.1} ×ˢ (univ : Set Seeds)) ×ˢ (univ : Set (Flag (ST4.size k))) := by
    ext z; simp
  have hs : IsProbabilityMeasure seedsLaw := inferInstance
  rw [e, Measure.prod_prod, finiteLaw, Measure.prod_prod, measure_univ, mul_one, Measure.count_apply_finite _ finite_univ,
    ENNReal.ofReal_mul (by positivity), mul_comm]
  refine mul_le_mul' (le_of_eq ?_) ?_
  · rw [Finite.toFinset_univ, Finset.card_univ, P84.flag_card, ← ENNReal.ofReal_natCast]
    congr 1; push_cast [ST4.size]; simp
  · have h := map_bad hC (ST4.size k) hd
    simpa [ST4.size] using h

theorem bad_mass {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, Real.exp 1 ≤ P →
    palmSource.withDensity (palmWeight P) {x | Localized R P x ∧ MapBad (ε * P) x.2.1.1.1} ≤
      ENNReal.ofReal (K * (P ^ 15 * Real.exp (-(ε ^ 2 / (4 * R) * Real.log P ^ 2)))) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  obtain ⟨K, hK, hw⟩ := weight_bound hR
  refine ⟨K * (864 * (C ^ 2 + 1)) * R ^ 6, by positivity, fun P hP => ?_⟩
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  set d := ε * P with hd
  have hd0 : 0 ≤ d := by positivity
  set E := Real.exp (-(ε ^ 2 / (4 * R) * Real.log P ^ 2)) with hE
  set S := {x : PalmSample | Localized R P x ∧ MapBad d x.2.1.1.1} with hS
  have hSm : MeasurableSet S := (measurableSet_localized R P).inter (mapBad_measurable d)
  have hA : areaCutoff R P ≤ R * P ^ 2 := div_le_self (by positivity) (by nlinarith)
  set N := ⌊areaCutoff R P⌋₊ with hN
  have hN1 : (N : ℝ) ≤ R * P ^ 2 := (Nat.floor_le (by unfold areaCutoff; positivity)).trans hA
  set T := ENNReal.ofReal (K * P ^ 3 * (864 * (C ^ 2 + 1) * (R * P ^ 2) ^ 5 * E)) with hT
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
      calc _ ≤ ∫⁻ z, {z : FiniteSample k × Flag (ST4.size k) | MapBad d z.1.1.1}.indicator
              (fun _ => ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1))))) z ∂((finiteLaw k).prod Measure.count) := by
            refine lintegral_mono fun z => ?_
            by_cases hz : (⟨k, z⟩ : PalmSample) ∈ S
            · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ {z : FiniteSample k × Flag (ST4.size k) | MapBad d z.1.1.1} from hz.2)]
              exact hw P hP1 _ hz.1
            · rw [indicator_of_notMem hz]; exact zero_le
        _ ≤ ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1)))) *
              ENNReal.ofReal (4 * (k + 1) * (864 * C ^ 2 * (k + 1) ^ 5 * err d (k + 1) / normalizedZ (k + 1))) :=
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
              calc ε ^ 2 / (4 * R) * Real.log P ^ 2 * (4 * ((k : ℝ) + 1)) = ε ^ 2 / R * (((k : ℝ) + 1) * Real.log P ^ 2) := by field_simp
                _ ≤ ε ^ 2 / R * (R * P ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = d ^ 2 := by rw [hd]; field_simp
            have h3 : ((k : ℝ) + 1) ^ 5 ≤ (R * P ^ 2) ^ 5 := pow_le_pow_left₀ hk0.le (hk1.trans hA) 5
            have h4 : 0 < err d (k + 1) := Real.exp_pos _
            calc _ = K * P ^ 3 * (864 * C ^ 2 * ((k : ℝ) + 1) ^ 5 * err d (k + 1)) := by field_simp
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
  calc (N : ℝ) * (K * P ^ 3 * (864 * (C ^ 2 + 1) * (R * P ^ 2) ^ 5 * E)) ≤ (R * P ^ 2) * (K * P ^ 3 * (864 * (C ^ 2 + 1) * (R * P ^ 2) ^ 5 * E)) :=
        mul_le_mul_of_nonneg_right hN1 (by positivity)
    _ = _ := by ring

theorem rate_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℝ => P ^ 15 * Real.exp (-(c * Real.log P ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.exp (L * (15 - c * L))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_atBot₀ ?_)
    exact tendsto_atBot_add_const_left atTop 15 (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)) |>.congr fun L => by
      simp [sub_eq_add_neg]
  refine (h1.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  have h2 : P ^ 15 = Real.exp (15 * Real.log P) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hP]; norm_cast
  rw [h2, ← Real.exp_add]
  simp only [Function.comp]
  congr 1; ring

theorem bad_tendsto {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Tendsto (fun P : ℝ => pairLaw P {x | Localized R P x ∧ MapBad (ε * P) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := bad_mass hR hε
  obtain ⟨c, hc, hm⟩ := mass_lower
  have h1 : Tendsto (fun P : ℝ => ENNReal.ofReal (c⁻¹ * (K * (P ^ 15 * Real.exp (-(ε ^ 2 / (4 * R) * Real.log P ^ 2)))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((rate_tendsto (show 0 < ε ^ 2 / (4 * R) by positivity)).const_mul K).const_mul c⁻¹)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1), hm] with P hP hmP
  rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_pos.2 hc).le, ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hmP) (h P hP)

theorem start_bit (P : ℝ) : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  exact Eventually.of_forall fun x hx => (P659.weight_support hx).1

theorem MapBad.mono {n : ℕ+} {M : ST1.F n} {d e : ℝ} (h : e ≤ d) (hM : MapBad d M) : MapBad e M := by
  obtain ⟨t, ht, q, hq, m, hm, hb⟩ := hM
  exact ⟨t, ht, q, hq, m, hm, h.trans hb⟩

/-- **The slices of all rings are balanced** with probability tending to one, for the central ring and for every caller,
from the tightness of the area and of the two perimeters. -/
theorem SliceEstimate_of (h : CriticalFK.P1177.Gap1) : SliceEstimate := by
  intro o ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := h (η / 2) hη2
  filter_upwards [hloc, ENNReal.tendsto_nhds_zero.1 (bad_tendsto hR (half_pos hε)) (η / 2) hη2, eventually_gt_atTop 0] with P h1 h2 hP
  have hb := measure_eq_zero_iff_ae_notMem.2 ((start_bit P).mono fun x hx (h : x ∈ {x : PalmSample | x.2.2.2 ≠ false}) => h hx)
  have hincl : {x | ¬ Sliced ε P x o} ⊆ ({x | ¬ Localized R P x} ∪ {x | Localized R P x ∧ MapBad (ε / 2 * P) x.2.1.1.1}) ∪
      {x : PalmSample | x.2.2.2 ≠ false} := by
    intro x hx
    by_cases h0 : x.2.2.2 = false
    · by_cases h3 : Localized R P x
      · refine Or.inl (Or.inr ⟨h3, ?_⟩)
        by_contra h4
        refine hx ?_
        cases o with
        | none => exact sliced_central h0 (by rwa [mul_div_right_comm])
        | some A => exact sliced_caller h0 (by positivity) (fun h5 => h4 (h5.mono (by nlinarith))) A
      · exact Or.inl (Or.inl h3)
    · exact Or.inr h0
  calc pairLaw P {x | ¬ Sliced ε P x o} ≤ (pairLaw P {x | ¬ Localized R P x} + pairLaw P {x | Localized R P x ∧ MapBad (ε / 2 * P) x.2.1.1.1}) +
        pairLaw P {x : PalmSample | x.2.2.2 ≠ false} :=
        (measure_mono hincl).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (η / 2 + η / 2) + 0 := add_le_add (add_le_add h1 h2) hb.le
    _ = η := by rw [add_zero, ENNReal.add_halves]

end CriticalFK.P1311
#print axioms CriticalFK.P1311.SliceEstimate_of
