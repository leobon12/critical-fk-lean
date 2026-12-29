import CriticalFK.P1311Estimate
import CriticalFK.P526Root
import CriticalFK.P594Exact
import CriticalFK.P85Loops

/-! P1835: a map with n edges rarely has a loop with at least d blue links off the central window; the mass of these maps
in the Palm source. The partition function cancels between the count and the weight. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1835
open S03 ST1 I01

/-- Some loop with at least d blue links is off the central window. -/
def MapOff {n : ℕ+} (d : ℝ) (M : ST1.F n) : Prop :=
  ∃ L : Interface (representative M).1.val (representative M).2,
    d ≤ bluePerimeter (representative M) L ∧ ¬ centralWindow (bluePerimeter (representative M) L) (redPerimeter (representative M) L)

theorem perimeter_le {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) :
    bluePerimeter M L ≤ 2 * (n : ℕ) ∧ redPerimeter M L ≤ 2 * (n : ℕ) := by
  have h1 : ∀ s : Finset (Flag n), s.card / 2 ≤ 2 * (n : ℕ) := fun s => by
    have := s.card_le_univ
    rw [P84.flag_card] at this; omega
  exact ⟨h1 _, h1 _⟩

theorem type_measure (n : ℕ+) {k l : ℕ} (h : 0 < k + l) :
    FiniteModel.finiteModelMeasure n {M | 0 < loopTypeCount k l M} ≤ ENNReal.ofReal (expectedRingCount n k l) := by
  rw [← P660.ring_law.2.1 n k l h, ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun _ => Nat.cast_nonneg _),
    ← lintegral_indicator_one MeasurableSpace.measurableSet_top]
  refine lintegral_mono fun M => ?_
  by_cases hM : 0 < loopTypeCount k l M
  · rw [indicator_of_mem (by exact hM), ENNReal.ofReal_natCast]
    have h1 : (1 : ℝ≥0∞) ≤ (loopTypeCount k l M : ℝ≥0∞) := by exact_mod_cast hM
    exact h1
  · rw [indicator_of_notMem (by exact hM)]; exact zero_le

theorem expected_le {C : ℝ} (hC : ∀ p, f p ≤ C) {n : ℕ} (hn : 0 < n) {k l : ℕ} (h : 0 < k + l) :
    expectedRingCount n k l ≤ 4 * n * C ^ 2 / normalizedZ n * ringKernel k l := by
  have hZ := P659.normalizedZ_pos hn
  have h0 := P85.ringKernel_nonneg k l
  have h1 : ((constrainedPair n k l) univ).toReal ≤ 1 := by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, constrainedPair, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (P85.independentDisks_univ_le k l)
  have h2 := P1311.prefactor_le hC hn h
  unfold expectedRingCount
  calc _ ≤ (4 * n * C ^ 2 / normalizedZ n * ringKernel k l) * 1 :=
        mul_le_mul h2 h1 ENNReal.toReal_nonneg (by positivity)
    _ = _ := mul_one _

/-- The tail of the ring kernel. -/
def Tail (c C : ℝ) (K : ℕ) : Prop := ∀ k : ℕ, K ≤ k → P660.far k ≤ ENNReal.ofReal (C * Real.exp (-c * √k))

theorem map_off {C c C' : ℝ} {K : ℕ} (hC : ∀ p, f p ≤ C) (hc : 0 < c) (hC' : 0 < C') (ht : Tail c C' K) (n : ℕ+) {d : ℝ}
    (hd : (K : ℝ) ≤ d) (hd0 : 0 < d) : FiniteModel.finiteModelMeasure n {M | MapOff d M} ≤
      ENNReal.ofReal ((2 * (n : ℕ) + 1) * (4 * (n : ℕ) * C ^ 2 / normalizedZ n * (C' * Real.exp (-c * √d)))) := by
  have hZ := P659.normalizedZ_pos n.pos
  set R := Finset.range (2 * (n : ℕ) + 1) with hR
  set a : ℝ := 4 * (n : ℕ) * C ^ 2 / normalizedZ n with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 : {M : ST1.F n | MapOff d M} ⊆ ⋃ k ∈ R, ⋃ l ∈ R,
      {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount k l M} := by
    rintro M ⟨L, h2, h3⟩
    have h4 := perimeter_le (representative M) L
    simp only [mem_iUnion]
    refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le h4.1), _, Finset.mem_range.2 (Nat.lt_succ_of_le h4.2), ⟨h2, h3⟩, ?_⟩
    exact Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have one : ∀ k ∈ R, ∑ l ∈ R, FiniteModel.finiteModelMeasure n {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount k l M} ≤
      ENNReal.ofReal (a * (C' * Real.exp (-c * √d))) := by
    intro k _
    by_cases hk : d ≤ k
    · have hk0 : 0 < k := by exact_mod_cast hd0.trans_le hk
      have h2 : ∀ l ∈ R, FiniteModel.finiteModelMeasure n {M | (d ≤ k ∧ ¬ centralWindow k l) ∧ 0 < loopTypeCount k l M} ≤
          ENNReal.ofReal a * (if ¬ centralWindow k l then P660.rk k l else 0) := by
        intro l _
        by_cases hw : centralWindow k l
        · simp [hw]
        · rw [ite_eq_left hw, P660.rk, ← ENNReal.ofReal_mul ha0]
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

/-- The weight of a flag in a map with n edges is at most a power of n times the partition function. -/
theorem weight_le {c P : ℝ} (hc : 0 < c) (hf : ∀ p : ℕ, c / ((p : ℝ) + 1) ^ 2 ≤ f p) (hP : 1 ≤ P) (x : PalmSample) :
    palmWeight P x ≤ ENNReal.ofReal ((3 * ((x.1 : ℝ) + 1)) ^ 4 / c ^ 2 * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1)))) := by
  have hP0 : 0 < P := by linarith
  have hZ := P659.normalizedZ_pos (Nat.succ_pos x.1)
  have hN : (0 : ℝ) < 3 * ((x.1 : ℝ) + 1) := by positivity
  have low : ∀ a : ℕ, a ≤ 2 * (ST4.size x.1 : ℕ) → c / (3 * ((x.1 : ℝ) + 1)) ^ 2 ≤ f a := fun a ha => by
    refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_) (hf a)
    have h : (a : ℝ) ≤ 2 * ((x.1 : ℝ) + 1) := by
      have : (ST4.size x.1 : ℕ) = x.1 + 1 := rfl
      rw [this] at ha; exact_mod_cast ha
    exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg x.1 : (0 : ℝ) ≤ x.1)]) 2
  unfold palmWeight
  split_ifs
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c / (3 * ((x.1 : ℝ) + 1)) ^ 2 ≤ f (palmBlue x) := low _ (perimeter_le _ _).1
    have h2 : c / (3 * ((x.1 : ℝ) + 1)) ^ 2 ≤ f (palmRed x) := low _ (perimeter_le _ _).2
    have h0 : 0 < c / (3 * ((x.1 : ℝ) + 1)) ^ 2 := by positivity
    have h3 := mul_le_mul h1 h2 h0.le (h0.le.trans h1)
    have h4 : perimeterDensity P (palmBlue x) ≤ 1 := by
      refine (P659.density_bound hP0 _).trans ((div_le_one hP0).2 ((Real.exp_le_one_iff.2 ?_).trans hP))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hP0.le
    have h5 : 0 ≤ normalizedZ (x.1 + 1) / (4 * (x.1 + 1)) := by positivity
    calc _ = perimeterDensity P (palmBlue x) * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / (f (palmBlue x) * f (palmRed x)) := by
          rw [mul_div_assoc', div_div]; ring_nf
      _ ≤ 1 * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / ((c / (3 * ((x.1 : ℝ) + 1)) ^ 2) * (c / (3 * ((x.1 : ℝ) + 1)) ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h4 h5) (by positivity) h3
      _ = _ := by field_simp
  · exact zero_le

theorem mapOff_measurable (d : ℝ) : MeasurableSet {x : PalmSample | MapOff d x.2.1.1.1} := by
  have hm : Measurable fun x : PalmSample => MapOff d x.2.1.1.1 := by
    apply P191.measurable_sigma_out
    intro k
    exact (P191.measurable_class (n := ST4.size k) (fun M => MapOff d M)).comp (measurable_fst.comp measurable_fst)
  exact hm (t := {p | p}) trivial

/-- The unnormalized mass of the maps with k+1 edges which have a large loop off the window. -/
theorem slice_mass : ∃ A c : ℝ, ∃ K : ℕ, 0 < A ∧ 0 < c ∧ ∀ (P d : ℝ) (k : ℕ), 1 ≤ P → (K : ℝ) ≤ d → 0 < d →
    ∫⁻ x in P594.sizeSet k, {x : PalmSample | MapOff d x.2.1.1.1}.indicator (palmWeight P) x ∂palmSource ≤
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
  calc _ ≤ ∫⁻ z, {z : FiniteSample k × Flag (ST4.size k) | MapOff d z.1.1.1}.indicator (fun _ => ENNReal.ofReal
          ((3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (normalizedZ (k + 1) / (4 * (k + 1))))) z ∂((finiteLaw k).prod Measure.count) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : MapOff d z.1.1.1
        · rw [indicator_of_mem (by exact hz), indicator_of_mem (by exact hz)]
          exact weight_le ha hf hP ⟨k, z⟩
        · rw [indicator_of_notMem (by exact hz)]; exact zero_le
    _ ≤ ENNReal.ofReal ((3 * ((k : ℝ) + 1)) ^ 4 / a ^ 2 * (normalizedZ (k + 1) / (4 * (k + 1)))) *
          (ENNReal.ofReal ((2 * ((k : ℝ) + 1) + 1) * (4 * ((k : ℝ) + 1) * C ^ 2 / normalizedZ (k + 1) * (C' * E))) *
            ENNReal.ofReal (4 * ((k : ℝ) + 1))) := by
        refine (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl ?_)
        have e : {z : FiniteSample k × Flag (ST4.size k) | MapOff d z.1.1.1} =
            {x : FiniteSample k | x.1.1 ∈ {M | MapOff d M}} ×ˢ (univ : Set (Flag (ST4.size k))) := by ext z; simp
        have hs : IsProbabilityMeasure seedsLaw := inferInstance
        have h1 : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
        rw [e, Measure.prod_prod, P526.finiteLaw_class, Measure.count_apply_finite _ finite_univ]
        refine mul_le_mul' ?_ (le_of_eq ?_)
        · have h := map_off hC hc hC' ht (ST4.size k) hd hd0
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

end CriticalFK.P1835
