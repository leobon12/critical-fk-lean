import CriticalFK.P1189Words
import CriticalFK.P1311Estimate
import CriticalFK.P1361

/-! P1189: loud ring words are rare. The first half follows `P1311Count`, the second half `P1311Estimate`; the error
does not depend on the area any more. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1189
open S03 ST1 I01 P1177 P1311

/-- Codes of cuts with a loud word. -/
def loudCodes (L : ℝ) : Set P191.CutCode := {c | Loud L c.2.1.val}

def err (L : ℝ) : ℝ := Real.exp (-(L ^ 2 / 2))

theorem intensity_loud {C : ℝ} (hC : ∀ p, f p ≤ C) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) :
    P191.fillingIntensity n (loudCodes L) ≤
      ENNReal.ofReal (((2 * n + 1) ^ 2 : ℝ) * (4 * n * C ^ 2 / normalizedZ n * (2 * (2 * n + 1) * err L))) := by
  have hZ := P659.normalizedZ_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set T : ℝ≥0∞ := ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n * (2 * (2 * n + 1) * err L)) with hT
  rw [P191.fillingIntensity, Measure.sum_apply _ .of_discrete]
  have term : ∀ p : ℕ × ℕ, (if 0 < p.1 + p.2 then
    ENNReal.ofReal (ringPrefactor n p.1 p.2) •
      ((ringFillings p.1 p.2).restrict {q | q.2 ∈ volumeConstraint n p.1 p.2}).map
        (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) else 0) (loudCodes L) ≤
      if p ∈ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) then T else 0 := by
    rintro ⟨k, l⟩
    dsimp only
    split_ifs with h1 h2 h2
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete, smul_eq_mul]
      by_cases hkl : k + l ≤ 2 * n
      · have e1 : ((ringFillings k l).restrict {q | q.2 ∈ volumeConstraint n k l})
            (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l) ⁻¹' loudCodes L) ≤
            ringWordLaw k l {w | Loud L w.val} := by
          refine (Measure.restrict_le_self _).trans ?_
          have e2 : @Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l) ⁻¹' loudCodes L =
            {w : RingWord k l | Loud L w.val} ×ˢ univ := by ext ⟨w, D⟩; simp [loudCodes]
          rw [e2, ringFillings, Measure.prod_prod]
          exact mul_le_of_le_one_right zero_le (P85.independentDisks_univ_le k l)
        have h0 : 0 ≤ 4 * n * C ^ 2 / normalizedZ n := by positivity
        calc _ ≤ ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n * ringKernel k l) * ringWordLaw k l {w | Loud L w.val} :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (prefactor_le hC hn h1)) e1
          _ = ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n) * (ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | Loud L w.val}) := by
              rw [ENNReal.ofReal_mul h0, mul_assoc]
          _ ≤ ENNReal.ofReal (4 * n * C ^ 2 / normalizedZ n) * ENNReal.ofReal (2 * (2 * n + 1) * err L) := by
              refine mul_le_mul' le_rfl ((kernel_loud h1 hL).trans (ENNReal.ofReal_le_ofReal ?_))
              have h3 : ((k + l : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hkl
              have h4 : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by exact_mod_cast h1
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = T := by rw [← ENNReal.ofReal_mul h0]
      · have hv : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} = ∅ := by
          ext q
          simp only [volumeConstraint, remainingVolume, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          omega
        rw [hv, Measure.restrict_empty]; simp
    · have hv : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} = ∅ := by
        ext q
        simp only [volumeConstraint, remainingVolume, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h2
        omega
      rw [hv, Measure.restrict_empty]; simp
    · simp
    · simp
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [tsum_eq_sum (s := Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)) fun p hp => ite_eq_right hp,
    Finset.sum_congr rfl fun p hp => ite_eq_left hp, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), hT]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring

/-- A map with a loud word is seen by the cut law. -/
theorem map_seen {n : ℕ+} {K : ℝ} {M : ST1.F n} (h : MapLoud K M) :
    1 ≤ ENNReal.ofReal (4 * (n : ℕ)) * ∑ L : Interface (representative M).1.val (representative M).2, P191.cutLaw M L (loudCodes K) := by
  obtain ⟨t, ht, q, hq, hb⟩ := h
  set L := (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t with hL
  set N := bluePerimeter (representative M) L + redPerimeter (representative M) L with hN
  have hN0 : 0 < N := by
    obtain ⟨e, he⟩ := P505.ringInOriginal_of_cut (P85.selected_spec hq)
    obtain ⟨_, _, h0, _⟩ := ring_strand he
    exact h0
  have hN1 : N ≤ 4 * (n : ℕ) := by
    have h1 : ∀ s : Finset (Flag n), s.card / 2 ≤ 2 * (n : ℕ) := fun s => by
      have := s.card_le_univ
      rw [P84.flag_card] at this; omega
    have h2 := h1 (Finset.univ.filter fun t : Flag n =>
      (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧ t.1.1 ∈ (representative M).2)
    have h3 := h1 (Finset.univ.filter fun t : Flag n =>
      (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧ t.1.1 ∉ (representative M).2)
    rw [hN]; unfold bluePerimeter redPerimeter; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : ENNReal.ofReal (1 / N) ≤ P191.cutLaw M L (loudCodes K) := by
    rw [P191.cutLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    have h2 : (1 : ℝ≥0∞) ≤ ∑ t, P191.cutDirac M L t (loudCodes K) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun t => P191.cutDirac M L t (loudCodes K)) (fun _ _ => zero_le) (Finset.mem_univ t))
      rw [P191.cutDirac, dite_eq_left ⟨hL.symm, ht⟩, hq, P191.cutPoint, Measure.dirac_apply' _ .of_discrete, indicator_of_mem]
      · rfl
      · exact hb
    exact (mul_one _).symm.trans_le (mul_le_mul' le_rfl h2)
  refine le_trans ?_ (mul_le_mul' le_rfl (h1.trans (Finset.single_le_sum (f := fun L => P191.cutLaw M L (loudCodes K)) (fun _ _ => zero_le) (Finset.mem_univ L))))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div, le_div_iff₀ hNr, one_mul]
  exact_mod_cast hN1

theorem map_loud {C : ℝ} (hC : ∀ p, f p ≤ C) (n : ℕ+) {L : ℝ} (hL : 0 ≤ L) :
    sampleMeasure n {y | MapLoud L y.1} ≤
      ENNReal.ofReal (864 * C ^ 2 * (n : ℕ) ^ 5 * err L / normalizedZ n) := by
  have hZ := P659.normalizedZ_pos n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hm : MeasurableSet {y : ST1.Sample n | MapLoud L y.1} := P191.measurable_class (fun M => MapLoud L M) (t := {p | p}) trivial
  have h1 : sampleMeasure n {y | MapLoud L y.1} ≤ ENNReal.ofReal (4 * (n : ℕ)) * P191.fillingIntensity n (loudCodes L) := by
    rw [← P191.cut_intensity P660.ring_law, Measure.bind_apply .of_discrete
      (P191.measurable_class (fun M => ∑ I, P191.cutLaw M I)).aemeasurable, ← lintegral_const_mul _ (by
        exact P191.measurable_class (fun M => (∑ I : Interface (representative M).1.val (representative M).2, P191.cutLaw M I) (loudCodes L))),
      ← lintegral_indicator_one hm]
    refine lintegral_mono fun y => ?_
    by_cases hy : MapLoud L y.1
    · rw [indicator_of_mem (show y ∈ {y : ST1.Sample n | MapLoud L y.1} from hy)]
      simpa [Measure.finsetSum_apply] using map_seen hy
    · rw [indicator_of_notMem (show y ∉ {y : ST1.Sample n | MapLoud L y.1} from hy)]; exact zero_le
  refine h1.trans ((mul_le_mul' le_rfl (intensity_loud hC n.pos hL)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : 0 < err L := Real.exp_pos _
  have h3 : (2 * ((n : ℕ) : ℝ) + 1) ^ 3 ≤ 27 * ((n : ℕ) : ℝ) ^ 3 := by
    calc _ ≤ (3 * ((n : ℕ) : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h4 : 0 ≤ 32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err L / normalizedZ n := by positivity
  calc _ = (32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err L / normalizedZ n) * (2 * ((n : ℕ) : ℝ) + 1) ^ 3 := by ring
    _ ≤ (32 * C ^ 2 * ((n : ℕ) : ℝ) ^ 2 * err L / normalizedZ n) * (27 * ((n : ℕ) : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

theorem mapLoud_measurable (L : ℝ) : MeasurableSet {x : PalmSample | MapLoud L x.2.1.1.1} := by
  have hm : Measurable fun x : PalmSample => MapLoud L x.2.1.1.1 := by
    apply P191.measurable_sigma_out
    intro k
    exact (P191.measurable_class (n := ST4.size k) (fun M => MapLoud L M)).comp (measurable_fst.comp measurable_fst)
  exact hm (t := {p | p}) trivial

/-- One area. -/
theorem slice_mass {C : ℝ} (hC : ∀ p, f p ≤ C) (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ((finiteLaw k).prod Measure.count) {z : FiniteSample k × Flag (ST4.size k) | MapLoud L z.1.1.1} ≤
      ENNReal.ofReal (4 * (k + 1) * (864 * C ^ 2 * (k + 1) ^ 5 * err L / normalizedZ (k + 1))) := by
  have e : {z : FiniteSample k × Flag (ST4.size k) | MapLoud L z.1.1.1} =
      ({y : ST1.Sample (ST4.size k) | MapLoud L y.1} ×ˢ (univ : Set Seeds)) ×ˢ (univ : Set (Flag (ST4.size k))) := by
    ext z; simp
  have hs : IsProbabilityMeasure seedsLaw := inferInstance
  rw [e, Measure.prod_prod, finiteLaw, Measure.prod_prod, measure_univ, mul_one, Measure.count_apply_finite _ finite_univ,
    ENNReal.ofReal_mul (by positivity), mul_comm]
  refine mul_le_mul' (le_of_eq ?_) ?_
  · rw [Finite.toFinset_univ, Finset.card_univ, P84.flag_card, ← ENNReal.ofReal_natCast]
    congr 1; push_cast [ST4.size]; simp
  · have h := map_loud hC (ST4.size k) hL
    simpa [ST4.size] using h

theorem loud_mass {R : ℝ} (hR : 0 < R) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, Real.exp 1 ≤ P →
    palmSource.withDensity (palmWeight P) {x | Localized R P x ∧ MapLoud (Real.log P) x.2.1.1.1} ≤
      ENNReal.ofReal (K * (P ^ 15 * Real.exp (-(1 / 2 * Real.log P ^ 2)))) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  obtain ⟨K, hK, hw⟩ := weight_bound hR
  refine ⟨K * (864 * (C ^ 2 + 1)) * R ^ 6, by positivity, fun P hP => ?_⟩
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hL1 : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  set L := Real.log P with hLd
  have hd0 : 0 ≤ L := by linarith
  set E := Real.exp (-(1 / 2 * Real.log P ^ 2)) with hE
  set S := {x : PalmSample | Localized R P x ∧ MapLoud L x.2.1.1.1} with hS
  have hSm : MeasurableSet S := (measurableSet_localized R P).inter (mapLoud_measurable L)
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
      calc _ ≤ ∫⁻ z, {z : FiniteSample k × Flag (ST4.size k) | MapLoud L z.1.1.1}.indicator
              (fun _ => ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1))))) z ∂((finiteLaw k).prod Measure.count) := by
            refine lintegral_mono fun z => ?_
            by_cases hz : (⟨k, z⟩ : PalmSample) ∈ S
            · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ {z : FiniteSample k × Flag (ST4.size k) | MapLoud L z.1.1.1} from hz.2)]
              exact hw P hP1 _ hz.1
            · rw [indicator_of_notMem hz]; exact zero_le
        _ ≤ ENNReal.ofReal (K * P ^ 3 * (normalizedZ (k + 1) / (4 * (k + 1)))) *
              ENNReal.ofReal (4 * (k + 1) * (864 * C ^ 2 * (k + 1) ^ 5 * err L / normalizedZ (k + 1))) :=
            (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl (slice_mass hC k hd0))
        _ ≤ T := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : err L ≤ E := (congrArg Real.exp (by ring)).le
            have h3 : ((k : ℝ) + 1) ^ 5 ≤ (R * P ^ 2) ^ 5 := pow_le_pow_left₀ hk0.le (hk1.trans hA) 5
            have h4 : 0 < err L := Real.exp_pos _
            calc _ = K * P ^ 3 * (864 * C ^ 2 * ((k : ℝ) + 1) ^ 5 * err L) := by field_simp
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

theorem loud_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (fun P : ℝ => pairLaw P {x | Localized R P x ∧ MapLoud (Real.log P) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := loud_mass hR
  obtain ⟨c, hc, hm⟩ := mass_lower
  have h1 : Tendsto (fun P : ℝ => ENNReal.ofReal (c⁻¹ * (K * (P ^ 15 * Real.exp (-(1 / 2 * Real.log P ^ 2)))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((rate_tendsto (show (0:ℝ) < 1 / 2 by norm_num)).const_mul K).const_mul c⁻¹)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1), hm] with P hP hmP
  rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_pos.2 hc).le, ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hmP) (h P hP)

/-- An unusual sample. Otherwise no ring word is loud and the central ring has at most `P log P` triangles. -/
def Wild (P : ℝ) (x : PalmSample) : Prop :=
  x.2.2.2 ≠ false ∨ P * Real.log P < palmBlue x + palmRed x ∨ MapLoud (Real.log P) x.2.1.1.1

theorem wild_tendsto : Tendsto (fun P : ℝ => pairLaw P {x | Wild P x}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := P1361.Gap1_of (η / 2) hη2
  filter_upwards [hloc, ENNReal.tendsto_nhds_zero.1 (loud_tendsto hR) (η / 2) hη2, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * R)] with P h1 h2 hP hlog
  have hb := measure_eq_zero_iff_ae_notMem.2 ((start_bit P).mono fun x hx (h : x ∈ {x : PalmSample | x.2.2.2 ≠ false}) => h hx)
  have hincl : {x | Wild P x} ⊆ ({x | ¬ Localized R P x} ∪ {x | Localized R P x ∧ MapLoud (Real.log P) x.2.1.1.1}) ∪
      {x : PalmSample | x.2.2.2 ≠ false} := by
    rintro x (hx | hx | hx)
    · exact .inr hx
    · refine .inl (.inl fun hl => ?_)
      have := hl.2.1
      have := hl.2.2
      nlinarith
    · by_cases hl : Localized R P x
      · exact .inl (.inr ⟨hl, hx⟩)
      · exact .inl (.inl hl)
  calc pairLaw P {x | Wild P x} ≤ (pairLaw P {x | ¬ Localized R P x} + pairLaw P {x | Localized R P x ∧ MapLoud (Real.log P) x.2.1.1.1}) +
        pairLaw P {x : PalmSample | x.2.2.2 ≠ false} :=
        (measure_mono hincl).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (η / 2 + η / 2) + 0 := add_le_add (add_le_add h1 h2) hb.le
    _ = η := by rw [add_zero, ENNReal.add_halves]

end CriticalFK.P1189
