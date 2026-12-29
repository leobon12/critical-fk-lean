import CriticalFK.P1906Child
import CriticalFK.P1906Close2

/-! P1906: **good holes are likely** (`HolesLikely`), so all pieces of the law of the limit tree at exact size are proved. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 S48 P594 P1691

/-- The inputs of the first side for which one of the two children has a perimeter outside of the window. -/
def Off (n : ℕ) (c : ℝ) (M : ℕ) : Set FanInput := {x | ¬ (Win n c (capSize [M] x) ∧ Win n c (capSize [M+1] x))}

theorem off_measurable (n c M) : MeasurableSet (Off n c M) :=
  (((capSize_measurable [M]) (win_measurable n c)).inter ((capSize_measurable [M+1]) (win_measurable n c))).compl

theorem free_prob {P : ℝ} (hP : 0 < P) : IsProbabilityMeasure (free P) := by
  have p1 : IsProbabilityMeasure (mixedCode P) := P659.mixedCode_probability P660.ring_law hP
  have p2 : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  infer_instance

theorem view_law {P : ℝ} (hP : 0 < P) {W : Set P1691.View} (mW : MeasurableSet W) : pairLaw P {x | view x ∈ W} = free P W := by
  unfold free
  rw [← code_stapes_law hP]
  exact (Measure.map_apply view_measurable mW).symm

/-- One size: the event passes to code and tapes. -/
theorem size_view {P : ℝ} (hP : 0 < P) (m : ℕ) {W : Set P1691.View} (mW : MeasurableSet W) :
    pairLaw P ({x | view x ∈ W} ∩ sizeSet m) ≤ free P ({z | Fits (m + 1) z} ∩ W) := by
  rw [← view_law hP ((fits_measurable _).inter mW)]
  refine measure_mono_ae ?_
  filter_upwards [P1161.code_volume P] with x hv
  rintro ⟨h4, h5⟩
  have h5' : x.1 = m := h5
  rw [h5'] at hv
  exact ⟨hv, h4⟩

/-- The free mass of an event of the first side. -/
theorem side_mass (P : ℝ) {A : Set FanInput} (mA : MeasurableSet A) :
    ∫⁻ p, ∫⁻ x, A.indicator 1 x ∂fanLaw (per false p) ∂idx P = free P (Seen false A) := by
  have m1 : Measurable ((Seen false A).indicator (1 : P1691.View → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator (seen_measurable false mA)
  rw [← lintegral_indicator_one (seen_measurable false mA), free_integral P m1]
  refine lintegral_congr fun p => ?_
  have m2 : Measurable (A.indicator (1 : FanInput → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator mA
  rw [← cell_side, lintegral_map m2 (sideInput_measurable false)]
  rfl

/-- The two perimeters are close. -/
def Mid : Set P1691.View := {z | centralWindow z.1.1.1 z.1.1.2}

theorem mid_measurable : MeasurableSet Mid :=
  measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | centralWindow c.1.1 c.1.2}))

theorem mid_bounds {k l : ℕ} (h : centralWindow k l) (hk : (16 : ℝ) ≤ k) : (k : ℝ) / 2 ≤ l ∧ (l : ℝ) ≤ 2 * k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ k / 2 := by
    set t := (k : ℝ) ^ (1 / 4 : ℝ) with ht
    have t4 : t ^ 4 = k := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hk0]; norm_num
    have t3 : (k : ℝ) ^ (3 / 4 : ℝ) = t ^ 3 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hk0]; norm_num
    have t2 : 2 ≤ t := by
      have h2 : ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ t := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h2
    rw [t3, ← t4]
    nlinarith [pow_pos (by linarith : 0 < t) 3]
  have h2 := abs_le.1 (show |(l : ℝ) - k| ≤ (k : ℝ) ^ (3 / 4 : ℝ) from h)
  constructor <;> linarith [h2.1, h2.2]

theorem out_window {n N : ℕ} {m : ℝ} (hm : 1 < m) (h0 : 16 * m ≤ B n) (h1 : B n ≤ B N) (h2 : B N ≤ 5 / 4 * B n) {z : P1691.View} (hc : z ∈ Mid) (h : ¬ Out m (B n) z.1.1.1) :
    z ∈ InWindow (4 * m) (B N) false := by
  obtain ⟨a1, a2⟩ := not_not.1 h
  have hm0 : 0 < m := by linarith
  have hn : 0 < B n := by nlinarith
  have hN : 0 < B N := hn.trans_le h1
  rw [div_le_iff₀ hn] at a2
  rw [le_div_iff₀ hn] at a1
  have hi : 0 < m⁻¹ := by positivity
  have h16 : (16 : ℝ) ≤ z.1.1.1 := by
    refine le_trans ?_ a1
    calc (16 : ℝ) = m⁻¹ * (16 * m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 hi.le
  obtain ⟨c1, c2⟩ := mid_bounds hc h16
  refine (show (4 * m)⁻¹ ≤ (z.1.1.2 : ℝ) / B N ∧ (z.1.1.2 : ℝ) / B N ≤ 4 * m from ⟨?_, ?_⟩)
  · rw [le_div_iff₀ hN, mul_inv]
    have h3 : m⁻¹ * B N ≤ m⁻¹ * (5 / 4 * B n) := mul_le_mul_of_nonneg_left h2 hi.le
    have h4 : 0 < m⁻¹ * B n := by positivity
    nlinarith
  · rw [div_le_iff₀ hN]
    have h3 : m * B n ≤ m * B N := mul_le_mul_of_nonneg_left h1 hm0.le
    have h4 : 0 < m * B N := by positivity
    nlinarith

/-- **Good holes are likely.** -/
theorem holes_likely (hM : CriticalFK.S48.FanMesh) (t1 : CriticalFK.S48.TreeExists) (t3 : CriticalFK.S48.FanTheorem) : HolesLikely := by
  intro M ε hε
  obtain ⟨C, hC, e1⟩ := size_probability'
  obtain ⟨C', hC', e2⟩ := code_out'
  -- the window
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℝ, 1 < m ∧ C * (C' * ENNReal.ofReal (Real.exp (-(3 * m / 8)))) ≤ ENNReal.ofReal (ε / 2) := by
    have h1 : Tendsto (fun m : ℝ => ENNReal.ofReal (Real.exp (-(3 * m / 8)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℝ => 3 * m / 8) atTop atTop := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by norm_num)
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2)
      rwa [ENNReal.ofReal_zero] at this
    have h3 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.const_mul (a := C') h1 (.inr hC')) (.inr hC)
    rw [mul_zero, mul_zero] at h3
    exact ((eventually_gt_atTop 1).and (h3.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε))))).exists
  obtain ⟨K, hK, e3⟩ := side_bound (m := 4 * m) (by linarith)
  obtain ⟨N0, e3⟩ := eventually_atTop.1 e3
  obtain ⟨η, hη, hηε⟩ : ∃ η > (0:ℝ), C * (K * ENNReal.ofReal η) ≤ ENNReal.ofReal (ε / 2) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    have h3 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.const_mul (a := K) h1 (.inr hK)) (.inr hC)
    rw [mul_zero, mul_zero] at h3
    have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    exact (h4.and (h3.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε))))).exists
  obtain ⟨c, hc, -, e4⟩ := free_children hM t1 t3 M hη
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨c, hc, 1 / 4, by norm_num, ?_⟩
  filter_upwards [e1, (tendsto_add_atTop_nat 1).eventually e2, e4, eventually_ge_atTop N0, hB.eventually_ge_atTop 2, hB.eventually_ge_atTop (16 * m), (tendsto_add_atTop_nat 1).eventually scale_close]
    with n e1 e2 e4 hn hB2 hBm hcl k hk hk'
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < unitScale n := unitScale_pos n
  have k2 : ((k + 1 : ℕ) : ℝ) ≤ (1 + 1 / 4) * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨b1, b2⟩ := hcl (k+1) (by omega) k2
  have e1 := e1 k hk hk'
  have e2 := e2 (k+1) (by omega) k2 m hm
  have p1 : IsProbabilityMeasure (pairLaw (unitScale n)) := pairLaw_prob hP0
  have hz : pairLaw (unitScale n) (sizeSet k) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw _ (sizeSet k) at e1
    rw [h0, mul_zero] at e1; exact absurd e1 (by simp)
  have ht := measure_ne_top (pairLaw (unitScale n)) (sizeSet k)
  have hinv : (pairLaw (unitScale n) (sizeSet k))⁻¹ ≤ C * ((k + 1 : ℕ) : ℝ≥0∞) := by
    calc _ = 1 * (pairLaw (unitScale n) (sizeSet k))⁻¹ := (one_mul _).symm
      _ ≤ C * ((k + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) (sizeSet k) * (pairLaw (unitScale n) (sizeSet k))⁻¹ := mul_le_mul_left e1 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  have mO := off_measurable n c M
  have mS := seen_measurable false mO
  have mT := mS.inter mid_measurable
  -- a bad pair of children has a perimeter outside of the window
  have step1 : exactPalmLaw k (unitScale n) {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ≤ exactPalmLaw k (unitScale n) {x | view x ∈ Seen false (Off n c M) ∩ Mid} := by
    refine measure_mono_ae ?_
    filter_upwards [(P1164.exact_ac_pair k hP0).ae_le (weight_ae (unitScale n))] with x hx
    rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    swap
    · show centralWindow (P659.readCode x).1.1 (P659.readCode x).1.2
      rw [P659.readCode_perimeters P660.ring_law hx]
      exact (P659.weight_support hx).2.2
    show ¬ (Win n c (capSize [M] (sideInput false (view x))) ∧ Win n c (capSize [M+1] (sideInput false (view x))))
    rw [← child_read hx, ← child_read hx]
    rintro ⟨w1, w2⟩
    have pos : ∀ {p : ℕ}, Win n c p → 0 < p := fun h => by
      have : (0:ℝ) < _ := (mul_pos hc hP0).trans_le h.1
      exact_mod_cast this
    rcases one_cut (show M ≠ M + 1 by omega) (pos w1) (pos w2) with h | h
    · exact h1 ⟨h, w1⟩
    · exact h2 ⟨h, w2⟩
  have step2 : exactPalmLaw k (unitScale n) {x | view x ∈ Seen false (Off n c M) ∩ Mid} ≤ C * (((k + 1 : ℕ) : ℝ≥0∞) * free (unitScale n) ({z | Fits (k + 1) z} ∩ (Seen false (Off n c M) ∩ Mid))) := by
    rw [exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (show MeasurableSet {x | view x ∈ Seen false (Off n c M) ∩ Mid} from view_measurable mT), ← mul_assoc]
    exact mul_le_mul' hinv (size_view hP0 k mT)
  have mw : MeasurableSet {q : P191.CutCode | q.2.2 ∈ volumeConstraint (k+1) q.1.1 q.1.2 ∧ Out m (B (n+1)) q.1.1} := .of_discrete
  have step3 : free (unitScale n) ({z | Fits (k + 1) z} ∩ (Seen false (Off n c M) ∩ Mid)) ≤
      mixedCode (B (n+1)) {q | q.2.2 ∈ volumeConstraint (k+1) q.1.1 q.1.2 ∧ Out m (B (n+1)) q.1.1} +
        ∫⁻ z in {z | Fits (k + 1) z} ∩ InWindow (4 * m) (B (k+1)) false, (Off n c M).indicator 1 (sideInput false z) ∂free (unitScale n) := by
    have p2 : IsProbabilityMeasure seedsLaw := P659.seeds_probability
    have a1 : mixedCode (B (n+1)) {q | q.2.2 ∈ volumeConstraint (k+1) q.1.1 q.1.2 ∧ Out m (B (n+1)) q.1.1} =
        free (unitScale n) (Prod.fst ⁻¹' {q | q.2.2 ∈ volumeConstraint (k+1) q.1.1 q.1.2 ∧ Out m (B (n+1)) q.1.1}) := by
      rw [hP, ← prod_univ]
      unfold free
      rw [Measure.prod_prod, measure_univ, mul_one]
    have a2 : ∫⁻ z in {z | Fits (k + 1) z} ∩ InWindow (4 * m) (B (k+1)) false, (Off n c M).indicator 1 (sideInput false z) ∂free (unitScale n) =
        free (unitScale n) (Seen false (Off n c M) ∩ ({z | Fits (k + 1) z} ∩ InWindow (4 * m) (B (k+1)) false)) := by
      rw [← Measure.restrict_apply mS, ← lintegral_indicator_one mS]; rfl
    rw [a1, a2]
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases ho : Out m (B (n+1)) z.1.1.1
    · exact .inl ⟨hz.1, ho⟩
    · exact .inr ⟨hz.2.1, hz.1, out_window hm hBm b1 b2 hz.2.2 ho⟩
  have step4 := e3 (k+1) (by omega) (unitScale n) false (fun _ => (Off n c M).indicator 1) (fun _ => (measurable_const (a := (1 : ℝ≥0∞))).indicator mO)
  rw [side_mass _ mO] at step4
  have step5 : free (unitScale n) (Seen false (Off n c M)) ≤ ENNReal.ofReal η := by
    rw [← view_law hP0 mS]
    refine (measure_mono_ae ?_).trans e4
    filter_upwards [weight_ae (unitScale n)] with x hx h1
    show ¬ _
    rw [child_read hx, child_read hx]
    exact h1
  calc _ ≤ C * (((k + 1 : ℕ) : ℝ≥0∞) * free (unitScale n) ({z | Fits (k + 1) z} ∩ (Seen false (Off n c M) ∩ Mid))) := step1.trans step2
    _ ≤ C * (C' * ENNReal.ofReal (Real.exp (-(3 * m / 8))) + K * ENNReal.ofReal η) := by
        refine mul_le_mul_right ((mul_le_mul_right step3 _).trans ?_) _
        rw [mul_add]
        exact add_le_add e2 (step4.trans (mul_le_mul_right step5 _))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by rw [mul_add]; exact add_le_add hmε hηε
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- **The law of the limit tree at exact size.** -/
theorem tree_law (hM : CriticalFK.S48.FanMesh) (t1 : CriticalFK.S48.TreeExists) (t3 : CriticalFK.S48.FanTheorem) : TreeLaw :=
  TreeLaw_of (smooth_of (holes_likely hM t1 t3)) (free_window hM) slab_limit P1908.Gap3_of

end CriticalFK.P1906
#print axioms CriticalFK.P1906.tree_law
