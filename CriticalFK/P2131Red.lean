import CriticalFK.P1835

/-! P2131: as `P1835`, with the colours exchanged: rarely a loop with many red links is off the central window seen from its red side. The proofs are those of
`P1835Count`, `P1835`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P2131
open S03 ST1 I01 P1835

/-- Some loop with at least d red links is off the central window, seen from its red side. -/
def RedOff {n : ℕ+} (d : ℝ) (M : ST1.F n) : Prop :=
  ∃ L : Interface (representative M).1.val (representative M).2,
    d ≤ redPerimeter (representative M) L ∧ ¬ centralWindow (redPerimeter (representative M) L) (bluePerimeter (representative M) L)

theorem kernel_symm (k l : ℕ) : ringKernel k l = ringKernel l k := by
  unfold ringKernel
  rw [add_comm l k, Nat.choose_symm_add]

theorem red_off {C c C' : ℝ} {K : ℕ} (hC : ∀ p, f p ≤ C) (hc : 0 < c) (hC' : 0 < C') (ht : Tail c C' K) (n : ℕ+) {d : ℝ}
    (hd : (K : ℝ) ≤ d) (hd0 : 0 < d) : FiniteModel.finiteModelMeasure n {M | RedOff d M} ≤
      ENNReal.ofReal ((2 * (n : ℕ) + 1) * (4 * (n : ℕ) * C ^ 2 / normalizedZ n * (C' * Real.exp (-c * √d)))) := by
  have hZ := P659.normalizedZ_pos n.pos
  set R := Finset.range (2 * (n : ℕ) + 1) with hR
  set a : ℝ := 4 * (n : ℕ) * C ^ 2 / normalizedZ n with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 : {M : ST1.F n | RedOff d M} ⊆ ⋃ k ∈ R, ⋃ l ∈ R,
      {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount l k M} := by
    rintro M ⟨L, h2, h3⟩
    have h4 := perimeter_le (representative M) L
    simp only [mem_iUnion]
    refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le h4.2), _, Finset.mem_range.2 (Nat.lt_succ_of_le h4.1), ⟨h2, h3⟩, ?_⟩
    exact Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have one : ∀ k ∈ R, ∑ l ∈ R, FiniteModel.finiteModelMeasure n {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount l k M} ≤
      ENNReal.ofReal (a * (C' * Real.exp (-c * √d))) := by
    intro k _
    by_cases hk : d ≤ k
    · have hk0 : 0 < k := by exact_mod_cast hd0.trans_le hk
      have h2 : ∀ l ∈ R, FiniteModel.finiteModelMeasure n {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount l k M} ≤
          ENNReal.ofReal a * (if ¬ centralWindow k l then P660.rk k l else 0) := by
        intro l _
        by_cases hw : centralWindow k l
        · simp [hw]
        · rw [ite_eq_left hw, P660.rk, kernel_symm k l, ← ENNReal.ofReal_mul ha0]
          refine (measure_mono fun M hM => hM.2).trans ((type_measure n (by omega)).trans ?_)
          exact ENNReal.ofReal_le_ofReal (expected_le hC n.pos (by omega))
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum, ENNReal.ofReal_mul ha0]
      refine mul_le_mul' le_rfl ((ENNReal.sum_le_tsum R).trans ((ht k (by exact_mod_cast hd.trans hk)).trans ?_))
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'.le)
      have := Real.sqrt_le_sqrt hk
      nlinarith
    · simp [hk]
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k hk => (measure_biUnion_finset_le _ _).trans (one k hk)).trans ?_))
  rw [Finset.sum_const, hR, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_of_eq (by push_cast; rfl)

theorem redOff_measurable (d : ℝ) : MeasurableSet {x : PalmSample | RedOff d x.2.1.1.1} := by
  have hm : Measurable fun x : PalmSample => RedOff d x.2.1.1.1 := by
    apply P191.measurable_sigma_out
    intro k
    exact (P191.measurable_class (n := ST4.size k) (fun M => RedOff d M)).comp (measurable_fst.comp measurable_fst)
  exact hm (t := {p | p}) trivial

/-- The unnormalized mass of the maps with k+1 edges which have a large loop off the window. -/
theorem slice_mass : ∃ A c : ℝ, ∃ K : ℕ, 0 < A ∧ 0 < c ∧ ∀ (P d : ℝ) (k : ℕ), 1 ≤ P → (K : ℝ) ≤ d → 0 < d →
    ∫⁻ x in P594.sizeSet k, {x : PalmSample | RedOff d x.2.1.1.1}.indicator (palmWeight P) x ∂palmSource ≤
      ENNReal.ofReal (A * ((k : ℝ) + 1) ^ 6 * Real.exp (-c * √d)) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  obtain ⟨a, ha, hf⟩ := P1311.f_lower
  obtain ⟨c, C', K, hc, hC', ht⟩ := P660.ring_conc.2.2.1
  refine ⟨3 ^ 5 * 4 * (C ^ 2 + 1) * C' / a ^ 2, c, K, by positivity, hc, fun P d k hP hd hd0 => ?_⟩
  have hZ := P659.normalizedZ_pos (Nat.succ_pos k)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set E := Real.exp (-c * √d)
  have hE : 0 < E := Real.exp_pos _
  rw [P594.palmSource_restrict]
  refine (lintegral_map_le _ (P191.measurable_sigma_in k).aemeasurable).trans ?_
  calc _ ≤ ∫⁻ z, {z : FiniteSample k × Flag (ST4.size k) | RedOff d z.1.1.1}.indicator (fun _ => ENNReal.ofReal
          ((3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (normalizedZ (k + 1) / (4 * (k + 1))))) z ∂((finiteLaw k).prod Measure.count) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : RedOff d z.1.1.1
        · rw [indicator_of_mem (by exact hz), indicator_of_mem (by exact hz)]
          exact weight_le ha hf hP ⟨k, z⟩
        · rw [indicator_of_notMem (by exact hz)]; exact zero_le
    _ ≤ ENNReal.ofReal ((3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (normalizedZ (k + 1) / (4 * (k + 1)))) *
          (ENNReal.ofReal ((2 * ((k : ℝ) + 1) + 1) * (4 * ((k : ℝ) + 1) * C ^ 2 / normalizedZ (k + 1) * (C' * E))) *
            ENNReal.ofReal (4 * ((k : ℝ) + 1))) := by
        refine (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl ?_)
        have e : {z : FiniteSample k × Flag (ST4.size k) | RedOff d z.1.1.1} =
            {x : FiniteSample k | x.1.1 ∈ {M | RedOff d M}} ×ˢ (univ : Set (Flag (ST4.size k))) := by ext z; simp
        have hs : IsProbabilityMeasure seedsLaw := inferInstance
        have h1 : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
        rw [e, Measure.prod_prod, P526.finiteLaw_class, Measure.count_apply_finite _ finite_univ]
        refine mul_le_mul' ?_ (le_of_eq ?_)
        · have h := red_off hC hc hC' ht (ST4.size k) hd hd0
          simpa [ST4.size, E] using h
        · rw [Finite.toFinset_univ, Finset.card_univ, P84.flag_card, ← ENNReal.ofReal_natCast]
          congr 1; push_cast [ST4.size]; simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : 2 * ((k : ℝ) + 1) + 1 ≤ 3 * ((k : ℝ) + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        calc _ = (3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (4 * ((k : ℝ) + 1) * C ^ 2 * (C' * E)) * (2 * ((k : ℝ) + 1) + 1) := by field_simp
          _ ≤ (3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (4 * ((k : ℝ) + 1) * (C ^ 2 + 1) * (C' * E)) * (3 * ((k : ℝ) + 1)) := by
              gcongr; linarith
          _ = _ := by ring

/-- One size, for the law of random size. -/
theorem pair_slice : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, ∀ k : ℕ,
    pairLaw P (P594.sizeSet k ∩ {x | RedOff (ε * P) x.2.1.1.1}) ≤ ENNReal.ofReal (A * ((k : ℝ) + 1) ^ 6 * Real.exp (-c * √(ε * P))) := by
  obtain ⟨A, c, K, hA, hc, h⟩ := slice_mass
  obtain ⟨b, hb, hm⟩ := P1311.mass_lower
  refine ⟨b⁻¹ * A, c, by positivity, hc, fun ε hε => ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1, (tendsto_id.const_mul_atTop hε).eventually_ge_atTop (K : ℝ)] with P h1 h2 h3 k
  have hs := redOff_measurable (ε * P)
  have hn := P594.measurableSet_size k
  rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hn.inter hs), inter_comm,
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs, mul_assoc, mul_assoc, ENNReal.ofReal_mul (inv_pos.2 hb).le,
    ENNReal.ofReal_inv_of_pos hb, ← mul_assoc A]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 h1) (h P (ε * P) k h2 h3 (by positivity))

theorem free_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P : ℝ => pairLaw P {x | RedOff (ε * P) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨A, c, hA, hc, h⟩ := pair_slice
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := P1361.Gap1_of (η / 2) hη2
  filter_upwards [hloc, h ε hε, ENNReal.tendsto_nhds_zero.1 (rate (A := A) hc hε 21) _ hη2,
    eventually_ge_atTop (Real.exp 1), eventually_ge_atTop R] with P h1 h2 h3 hP hPR
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  have hcut : P1177.areaCutoff R P ≤ P ^ 3 := by
    refine (div_le_self (by positivity) (by nlinarith)).trans ?_
    calc R * P ^ 2 ≤ P * P ^ 2 := by gcongr
      _ = _ := by ring
  set N := ⌊P ^ 3⌋₊
  have hN : (N : ℝ) ≤ P ^ 3 := Nat.floor_le (by positivity)
  have hincl : {x : PalmSample | RedOff (ε * P) x.2.1.1.1} ⊆ {x | ¬ P1177.Localized R P x} ∪
      ⋃ k ∈ Finset.range N, (P594.sizeSet k ∩ {x | RedOff (ε * P) x.2.1.1.1}) := by
    intro x hx
    by_cases hl : P1177.Localized R P x
    · refine Or.inr (mem_iUnion₂.2 ⟨x.1, Finset.mem_range.2 ?_, rfl, hx⟩)
      exact Nat.le_floor (hl.1.trans hcut)
    · exact Or.inl hl
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves η]
  refine add_le_add h1 (le_trans ?_ h3)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (A * (P ^ 3) ^ 6 * Real.exp (-c * √(ε * P)))) fun k hk => (h2 k).trans ?_).trans ?_)
  · have : (k : ℝ) + 1 ≤ P ^ 3 := le_trans (by exact_mod_cast Finset.mem_range.1 hk) hN
    gcongr
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ P ^ 3 * (A * (P ^ 3) ^ 6 * Real.exp (-c * √(ε * P))) := by gcongr
      _ = _ := by ring

theorem unit_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => exactPalmLaw n (unitScale n) {x | RedOff (ε * unitScale n) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨A, c, hA, hc, h⟩ := pair_slice
  obtain ⟨C, hC, hsize⟩ := P1161.size_probability
  have hr : Tendsto (fun n : ℕ => C * ENNReal.ofReal (A * (unitScale n ^ 14 * Real.exp (-c * √(ε * unitScale n))))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((rate (A := A) hc hε 14).comp unit_atTop) (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) ?_
  filter_upwards [hsize, unit_atTop.eventually (h ε hε), size_le] with n h1 h2 h3
  have hP := unitScale_pos n
  set P := unitScale n
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP
  change 1 ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) at h1
  have h0 : pairLaw P (P594.sizeSet n) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact absurd h1 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  have hi : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← one_div]; exact ENNReal.div_le_of_le_mul h1
  rw [P594.exact_eq h0 ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (redOff_measurable _), inter_comm]
  refine (mul_le_mul' hi (h2 n)).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  calc _ = A * (((n : ℝ) + 1) ^ 7 * Real.exp (-c * √(ε * P))) := by ring
    _ ≤ A * ((P ^ 2) ^ 7 * Real.exp (-c * √(ε * P))) := by gcongr
    _ = _ := by ring

/-- **No loop with many red links is off the window seen from its red side**, with probability tending to one. -/
theorem red_window {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => x.primary.law {ω | ∃ i : P1830.Loops (P704.bare x j ω),
      ε * x.primary.scale j ≤ redPerimeter (representative (P704.bare x j ω).2.1) i ∧
      ¬ centralWindow (redPerimeter (representative (P704.bare x j ω).2.1) i) (bluePerimeter (representative (P704.bare x j ω).2.1) i)}) atTop (𝓝 0) := by
  have key : ∀ j, x.primary.law {ω | ∃ i : P1830.Loops (P704.bare x j ω),
      ε * x.primary.scale j ≤ redPerimeter (representative (P704.bare x j ω).2.1) i ∧
      ¬ centralWindow (redPerimeter (representative (P704.bare x j ω).2.1) i) (bluePerimeter (representative (P704.bare x j ω).2.1) i)} =
      (x.primary.law.map (x.primary.finite j)) {z | RedOff (ε * x.primary.scale j) z.2.1.1.1} := fun j => by
    rw [Measure.map_apply (P704.finite_measurable hx j) (redOff_measurable _)]; rfl
  simp_rw [key]
  cases κ with
  | free =>
    have h := hx.1.1.1
    simp_rw [fun j => (h.2.1 j).2.2]
    exact (free_tendsto hε).comp h.1
  | unit n =>
    have h := hx.1
    simp_rw [fun j => (h.2.2.1 j).2, h.2.1]
    exact (unit_tendsto hε).comp h.1

end CriticalFK.P2131
