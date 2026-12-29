import CriticalFK.P34Horizon
import CriticalFK.F04CauchyCharacteristic
import IGBlueprint.Lib.ContinuousLevy
import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-! Page 207: the maximal inequality for the symmetric Cauchy process,
`P(max_{[0,d]} |Y| > y) ≤ 16 c d / y` (Ottaviani's argument along grids). -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open IGBlueprint.Lib.ContinuousLevy
namespace CriticalFK.P34

/-- The tail of the Cauchy law. -/
theorem cauchy_tail (γ : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (cauchyMeasure 0 γ).real {x | r < |x|} ≤ 4 * γ / r := by
  refine (measureReal_abs_gt_le_integral_charFun hr).trans ?_
  have hb : ‖∫ t in (-2 * r⁻¹)..(2 * r⁻¹), 1 - charFun (cauchyMeasure 0 γ) t‖ ≤
      (γ * (2 * r⁻¹)) * |2 * r⁻¹ - -2 * r⁻¹| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    rw [uIoc_of_le (by linarith)] at ht
    have ht' : |t| ≤ 2 * r⁻¹ := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    rw [F04.cauchy_characteristic, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ (γ : ℝ) * |t| := by positivity
    have h1 := Real.add_one_le_exp (-((γ : ℝ) * |t|))
    have h2 : Real.exp (-((γ : ℝ) * |t|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith)]
    calc _ ≤ (γ : ℝ) * |t| := by linarith
      _ ≤ _ := by gcongr
  calc _ ≤ 2⁻¹ * r * ((γ * (2 * r⁻¹)) * |2 * r⁻¹ - -2 * r⁻¹|) := by gcongr
    _ = _ := by
      rw [show 2 * r⁻¹ - -2 * r⁻¹ = 4 * r⁻¹ by ring, abs_of_pos (by positivity)]
      field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℝ≥0 → Ω → ℝ}

/-- **Ottaviani's inequality** for a chain of times. -/
theorem ottaviani (hm : ∀ t, Measurable (Y t)) (hX : HasIndepIncrements Y μ) {c : ℕ → ℝ≥0}
    (hc : Monotone c) (h0 : ∀ ω, Y (c 0) ω = 0) (N : ℕ) {a : ℝ} {q : ℝ≥0∞}
    (hq : ∀ k ≤ N, q ≤ μ {ω | |Y (c N) ω - Y (c k) ω| ≤ a}) :
    μ (exc Y c N (2 * a)) * q ≤ μ {ω | a < |Y (c N) ω|} := by
  classical
  let A : ℕ → Set Ω := fun k =>
    {ω | 2 * a < |Y (c k) ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |Y (c j) ω| ≤ 2 * a}
  let B : ℕ → Set Ω := fun k => {ω | |Y (c N) ω - Y (c k) ω| ≤ a}
  have hA : ∀ k, MeasurableSet[mI Y c (Iio k)] (A k) := fun k =>
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_point_mI h0 fun i hi => hi))).inter
      (Finset.measurableSet_biInter _ fun j hj => measurableSet_le
        (continuous_abs.measurable.comp (measurable_point_mI h0 fun i hi =>
          (lt_trans hi (Finset.mem_range.1 hj) : i < k))) measurable_const)
  have hB : ∀ k ≤ N, MeasurableSet[mI Y c (Ici k)] (B k) := fun k hk =>
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_diff_mI hk (fun i hi _ => (hi : k ≤ i)))) measurable_const
  have hAB : ∀ k ≤ N, μ (A k ∩ B k) = μ (A k) * μ (B k) := fun k hk =>
    (Indep_iff _ _ _).1
      (indep_mI hm hX hc (Set.disjoint_left.2 (by
        intro i h1 h2
        exact absurd (show i < k from h1) (not_lt.2 (show k ≤ i from h2))))) _ _ (hA k) (hB k hk)
  have hdisj : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint A := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [A, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at h1 h2
    rcases lt_or_gt_of_ne hkl with h | h
    · exact absurd h1.1 (not_lt.2 (h2.2 k h))
    · exact absurd h2.1 (not_lt.2 (h1.2 l h))
  have hcover : exc Y c N (2 * a) ⊆ ⋃ k ∈ Finset.range (N + 1), A k := by
    intro ω hω
    simp only [exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop] at hω
    obtain ⟨j, hjN, hj⟩ := hω
    have hex : ∃ k, 2 * a < |Y (c k) ω| := ⟨j, hj⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨Nat.find hex, Finset.mem_range.2 ?_, Nat.find_spec hex, ?_⟩
    · exact (Nat.find_min' hex hj).trans_lt hjN
    · simp only [Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
      exact fun i hi => le_of_not_gt (Nat.find_min hex hi)
  calc μ (exc Y c N (2 * a)) * q
      ≤ (∑ k ∈ Finset.range (N + 1), μ (A k)) * q := by
        gcongr; exact (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (N + 1), μ (A k) * q := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), μ (A k ∩ B k) := Finset.sum_le_sum fun k hk => by
        have hk' : k ≤ N := by have := Finset.mem_range.1 hk; omega
        rw [hAB k hk']; gcongr; exact hq k hk'
    _ = μ (⋃ k ∈ Finset.range (N + 1), (A k ∩ B k)) := by
        refine (measure_biUnion_finset (fun k hk l hl h =>
          (hdisj hk hl h).mono inter_subset_left inter_subset_left) fun k hk => ?_).symm
        have hk' : k ≤ N := by have := Finset.mem_range.1 hk; omega
        exact (mI_le hm _ _ (hA k)).inter (mI_le hm _ _ (hB k hk'))
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_iUnion, exists_prop] at hω
        obtain ⟨k, -, ⟨h1, -⟩, h2⟩ := hω
        have h1' : 2 * a < |Y (c k) ω| := h1
        have h2' : |Y (c N) ω - Y (c k) ω| ≤ a := h2
        have h3 := abs_sub_abs_le_abs_sub (Y (c k) ω) (Y (c N) ω)
        rw [abs_sub_comm] at h3
        show a < |Y (c N) ω|
        linarith

lemma law_tail (hm : ∀ t, Measurable (Y t)) (hY : MoT.Lev.IsLevy Y μ) {c : ℝ≥0}
    (hlaw : ∀ t, μ.map (Y t) = cauchyMeasure 0 (c * t)) {s t d : ℝ≥0} (hst : s ≤ t)
    (hd : t - s ≤ d) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < |Y t ω - Y s ω|} ≤ 4 * c * d / a := by
  have hset : MeasurableSet {x : ℝ | a < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have h := (hY.stat s t hst).map_eq
  rw [hlaw] at h
  have h1 : μ.real {ω | a < |Y t ω - Y s ω|} =
      (cauchyMeasure 0 (c * (t - s))).real {x | a < |x|} := by
    rw [← h, measureReal_def, measureReal_def, Measure.map_apply (f := fun ω => Y t ω - Y s ω)
      ((hm t).sub (hm s)) hset]; rfl
  rw [h1]
  refine (cauchy_tail _ ha).trans ?_
  push_cast
  have : ((t - s : ℝ≥0) : ℝ) ≤ d := NNReal.coe_le_coe.2 hd
  rw [← mul_assoc]
  gcongr

/-- The maximal inequality at the dyadic times up to `d`. -/
theorem maximal (hm : ∀ t, Measurable (Y t)) (h0 : ∀ ω, Y 0 ω = 0) (hY : MoT.Lev.IsLevy Y μ)
    {c : ℝ≥0} (hlaw : ∀ t, μ.map (Y t) = cauchyMeasure 0 (c * t)) (d : ℝ≥0) {y : ℝ} (hy : 0 < y) :
    μ {ω | ∃ s ∈ dy, s ≤ d ∧ y < |Y s ω|} ≤ ENNReal.ofReal (16 * c * d / y) := by
  let g : ℕ → ℕ → ℝ≥0 := fun m k => (k : ℝ≥0) / 2 ^ m
  let N : ℕ → ℕ := fun m => ⌊d * 2 ^ m⌋₊
  have key (m k : ℕ) : k ≤ N m ↔ g m k ≤ d := by
    simp only [N, g]
    rw [Nat.le_floor_iff zero_le, div_le_iff₀ (by positivity)]
  have hgm (m : ℕ) : Monotone (g m) := fun i j h => by simp only [g]; gcongr
  -- one grid
  have grid (m : ℕ) : μ (exc Y (g m) (N m) y) ≤ ENNReal.ofReal (16 * c * d / y) := by
    have ha : 0 < y / 2 := by positivity
    rcases le_or_gt (1 / 2 : ℝ) (4 * c * d / (y / 2)) with hbig | hsmall
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 16 * c * d / y = 2 * (4 * c * d / (y / 2)) := by field_simp; ring
      rw [this]; linarith
    · have hq (k : ℕ) (hk : k ≤ N m) : ENNReal.ofReal (1 / 2) ≤
          μ {ω | |Y (g m (N m)) ω - Y (g m k) ω| ≤ y / 2} := by
        have h1 := law_tail hm hY hlaw (hgm m hk)
          (tsub_le_self.trans ((key m _).1 le_rfl)) ha
        have hset : MeasurableSet {ω | y / 2 < |Y (g m (N m)) ω - Y (g m k) ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hm _).sub (hm _)))
        have h2 : {ω | |Y (g m (N m)) ω - Y (g m k) ω| ≤ y / 2} =
            {ω | y / 2 < |Y (g m (N m)) ω - Y (g m k) ω|}ᶜ := by ext ω; simp
        rw [h2, ← ofReal_measureReal, measureReal_compl hset]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [probReal_univ]
        linarith
      have h3 := ottaviani hm hY.indep (hgm m) (fun ω => by simp [g, h0]) (N m) hq
      rw [show 2 * (y / 2) = y by ring] at h3
      have h4 := law_tail hm hY hlaw (zero_le : 0 ≤ g m (N m))
        (tsub_le_self.trans ((key m _).1 le_rfl)) ha
      simp only [h0, sub_zero] at h4
      rw [← ofReal_measureReal (s := {ω | y / 2 < |Y (g m (N m)) ω|})] at h3
      have h5 := h3.trans (ENNReal.ofReal_le_ofReal h4)
      have h6 : μ (exc Y (g m) (N m) y) =
          μ (exc Y (g m) (N m) y) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [h6]
      calc _ ≤ ENNReal.ofReal (4 * c * d / (y / 2)) * ENNReal.ofReal 2 := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
  -- all grids
  have hmono : Monotone fun m => exc Y (g m) (N m) y := by
    refine monotone_nat_of_le_succ fun m ω hω => ?_
    simp only [exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop] at hω ⊢
    obtain ⟨k, hk, h⟩ := hω
    have e : g (m + 1) (2 * k) = g m k := by
      simp only [g]; push_cast; rw [pow_succ]; field_simp
    refine ⟨2 * k, ?_, by rw [e]; exact h⟩
    have := (key (m + 1) (2 * k)).2 (by rw [e]; exact (key m k).1 (by omega))
    omega
  have hsub : {ω | ∃ s ∈ dy, s ≤ d ∧ y < |Y s ω|} ⊆ ⋃ m, exc Y (g m) (N m) y := by
    rintro ω ⟨s, hs, hsd, h⟩
    obtain ⟨m, k, rfl⟩ := mem_iUnion.1 hs
    refine mem_iUnion.2 ⟨m, ?_⟩
    simp only [exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
    exact ⟨k, Nat.lt_succ_of_le ((key m k).2 hsd), h⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le grid

/-- The increments after `t` form the same process. -/
lemma levy_shift (hY : MoT.Lev.IsLevy Y μ) (hc : ∀ ω, IsCadlag fun t => Y t ω) (t : ℝ≥0) :
    MoT.Lev.IsLevy (fun s ω => Y (t + s) ω - Y t ω) μ where
  meas s := (hY.meas _).sub (hY.meas _)
  zero := ae_of_all _ fun ω => by simp
  indep := by
    intro n r hr
    have := hY.indep n (fun i => t + r i) fun i j h => by dsimp only; gcongr; exact hr h
    simpa only [sub_sub_sub_cancel_right] using this
  stat r s h := by
    have h1 := hY.stat (t + r) (t + s) (by gcongr)
    rw [add_tsub_add_eq_tsub_left] at h1
    have h2 := hY.stat t (t + (s - r)) le_self_add
    rw [add_tsub_cancel_left] at h2
    simp only [sub_sub_sub_cancel_right]
    exact h1.trans h2.symm
  cadlag := by
    refine ae_of_all _ fun ω => ⟨fun s => ?_, fun s => ?_⟩
    · have h1 : ContinuousWithinAt (fun r => Y r ω) (Ioi (t + s)) (t + s) :=
        (hc ω).isRightContinuous _
      have h2 : Tendsto (fun r : ℝ≥0 => t + r) (𝓝[>] s) (𝓝[>] (t + s)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add t).tendsto s).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun r hr => add_lt_add_right hr t⟩
      exact (h1.tendsto.comp h2).sub_const _
    · obtain ⟨l, hl⟩ := (hc ω).tendsto_nhdsLT (t + s)
      have h2 : Tendsto (fun r : ℝ≥0 => t + r) (𝓝[<] s) (𝓝[<] (t + s)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add t).tendsto s).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun r hr => add_lt_add_right hr t⟩
      exact ⟨l - Y t ω, (hl.comp h2).sub_const _⟩

end CriticalFK.P34
