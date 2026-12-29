import CriticalFK.P966Stop
import CriticalFK.P966Runs
import CriticalFK.P966Words
import Mathlib.Probability.StrongLaw

/-! P966: the runs of a chunk of the first reference stage: their path lies in a fixed compact set with probability close to one. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P966
open I01

/-- A compact set of paths is bounded on bounded times. -/
theorem compact_bound {K : Set S12.SidePath} (hK : IsCompact K) (T : ℝ≥0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ u ≤ T, ‖x u‖ ≤ M := by
  have : TopologicalSpace.MetrizableSpace S12.SidePath := P574.path_metrizable
  by_contra! h
  have h' : ∀ n : ℕ, ∃ x ∈ K, ∃ u ≤ T, (n : ℝ) + 1 < ‖x u‖ := fun n => h _ (by positivity)
  choose x hx u hu hb using h'
  obtain ⟨y, -, φ, hφ, hl⟩ := hK.tendsto_subseq hx
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange] at hl
  obtain ⟨B, hB⟩ := (isBounded_image_of_isCadlag_of_isCompact y.cadlag
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1))).exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_ge (B + 1)
  obtain ⟨n, ⟨l, l1, l2⟩, hn⟩ := ((hl 1 one_pos (T + 1)).and (eventually_ge_atTop m)).exists
  set v := l.symm (u (φ n)) with hv
  have e : l v = u (φ n) := l.apply_symm_apply _
  have h1 : v ≤ T + 1 := by
    have h2 := abs_le.1 (l1 v)
    rw [e] at h2
    have h3 : (u (φ n) : ℝ) ≤ T := by exact_mod_cast hu _
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have h2 := l2 v h1
  rw [e] at h2
  have h3 : ‖y v‖ ≤ B := hB _ ⟨v, ⟨zero_le, h1⟩, rfl⟩
  have h4 : ‖x (φ n) (u (φ n))‖ ≤ ‖y v‖ + dist (x (φ n) (u (φ n))) (y v) := by
    rw [dist_eq_norm]
    exact norm_le_norm_add_norm_sub' _ _
  have h5 := hb (φ n)
  have h6 : (m : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
  have h7 : dist (x (φ n) (u (φ n))) (y v) ≤ 1 := h2
  linarith

/-! ### Geometric runs -/

theorem geo_ofReal (n : ℕ) : S13.geometricRunMass n = ENNReal.ofReal ((1 / 2) ^ (n + 1)) := by
  change (1 / 2 : ℝ≥0∞) ^ (n + 1) = _
  rw [ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem geo_integral (h : ℕ → ℝ) (hs : Summable fun n => (1 / 2 : ℝ) ^ (n + 1) * |h n|) :
    Integrable h geoLaw ∧ ∫ n, h n ∂geoLaw = ∑' n, (1 / 2 : ℝ) ^ (n + 1) * h n := by
  have hr : ∀ n, geoLaw.real {n} = (1 / 2 : ℝ) ^ (n + 1) := fun n => by
    rw [measureReal_def, geoLaw, atomic_single, geo_ofReal, ENNReal.toReal_ofReal (by positivity)]
  have hi : Integrable h geoLaw := by
    refine ⟨(measurable_of_countable h).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_countable']
    have e : ∀ n, ENNReal.ofReal ‖h n‖ * geoLaw {n} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * |h n|) := fun n => by
      rw [geoLaw, atomic_single, geo_ofReal, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm, Real.norm_eq_abs]
    simp only [e]
    exact hs.tsum_ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simp only [hr, smul_eq_mul]

theorem geo_mean : Integrable (fun n : ℕ => (n : ℝ)) geoLaw ∧ ∫ n : ℕ, (n : ℝ) ∂geoLaw = 1 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2) / (1 - 1 / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * n) 1 := by
    have h3 := h1.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * ((1 / 2) / (1 - 1 / 2) ^ 2) = 1 by norm_num] at h3
    exact h3.congr_fun fun n => by rw [pow_succ]; ring
  obtain ⟨h3, h4⟩ := geo_integral (fun n => (n : ℝ)) (by simpa using h2.summable)
  exact ⟨h3, h4.trans h2.tsum_eq⟩

/-- **The law of large numbers for the runs.** -/
theorem geo_lln : ∀ᵐ x ∂P574.iid geoLaw ℕ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (x i : ℝ)) / n) atTop (𝓝 1) := by
  have he : ∀ i, (P574.iid geoLaw ℕ).map (fun x : ℕ → ℕ => x i) = geoLaw := fun i =>
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => geoLaw) i
  have hm : ∀ i, Measurable fun x : ℕ → ℕ => (x i : ℝ) := fun i =>
    (measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_pi_apply i)
  have hI : ∀ i, Integrable (fun x : ℕ → ℕ => (x i : ℝ)) (P574.iid geoLaw ℕ) ∧
      ∫ x : ℕ → ℕ, (x i : ℝ) ∂P574.iid geoLaw ℕ = 1 := fun i => by
    obtain ⟨g1, g2⟩ := geo_mean
    rw [← he i] at g1 g2
    refine ⟨(integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 g1, ?_⟩
    rwa [integral_map (measurable_pi_apply i).aemeasurable (measurable_of_countable _).aestronglyMeasurable] at g2
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℕ) => (x i : ℝ)) (P574.iid geoLaw ℕ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => geoLaw) (X := fun _ n => ((n : ℕ) : ℝ)) (fun _ => measurable_of_countable _)
  have h := strong_law_ae_real (fun (i : ℕ) (x : ℕ → ℕ) => (x i : ℝ)) (hI 0).1
    (fun i j hij => hind.indepFun hij) fun i => ⟨(hm i).aemeasurable, (hm 0).aemeasurable, by
      have e : ∀ i, (P574.iid geoLaw ℕ).map (fun x : ℕ → ℕ => (x i : ℝ)) = geoLaw.map fun n : ℕ => (n : ℝ) := fun i =>
        (Measure.map_map (g := fun n : ℕ => (n : ℝ)) (f := fun x : ℕ → ℕ => x i) (measurable_of_countable _)
          (measurable_pi_apply i)).symm.trans (congrArg (Measure.map fun n : ℕ => (n : ℝ)) (he i))
      rw [e i, e 0]⟩
  rwa [(hI 0).2] at h

/-! ### The path of all runs -/

def seqRun (P : ℝ) (x : ℕ → ℕ) : S12.SidePath :=
  GMCTilings.stepPath (Real.toNNReal (1 / P)) fun k => WithLp.toLp 2 ![(k : ℝ) / P, ((∑ i ∈ Finset.range k, x i : ℕ) : ℝ) / P]

theorem seqRun_apply {P : ℝ} (hP : 0 < P) (x : ℕ → ℕ) (t : ℝ≥0) : seqRun P x t =
    WithLp.toLp 2 ![(⌊t / Real.toNNReal (1 / P)⌋₊ : ℝ) / P,
      ((∑ i ∈ Finset.range ⌊t / Real.toNNReal (1 / P)⌋₊, x i : ℕ) : ℝ) / P] := by
  have h : 0 < Real.toNNReal (1 / P) := Real.toNNReal_pos.2 (by positivity)
  unfold seqRun GMCTilings.stepPath
  rw [dite_eq_left h]
  rfl

theorem seqRun_measurable (P : ℝ) : Measurable (seqRun P) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath _).comp
  refine measurable_pi_iff.mpr fun k => ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp (measurable_pi_iff.mpr fun a => ?_)
  have hs : Measurable fun x : ℕ → ℕ => ∑ i ∈ Finset.range k, x i := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  fin_cases a
  · exact measurable_const
  · exact (measurable_of_countable fun n : ℕ => (n : ℝ) / P).comp hs

def linePath : S12.SidePath := ⟨fun t => WithLp.toLp 2 ![(t : ℝ), (t : ℝ)], Continuous.isCadlag (by fun_prop)⟩

theorem seqRun_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {x : ℕ → ℕ}
    (hx : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (x i : ℝ)) / n) atTop (𝓝 1)) :
    Tendsto (fun j => seqRun (P j) x) atTop (𝓝 linePath) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro ε hε T
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (x i : ℝ) with hS
  set η := ε / 6 with hη
  have hη0 : 0 < η := by positivity
  set δ := η / ((T : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hx) δ hδ0)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k ≤ N, |S k - k| ≤ C := by
    obtain ⟨C, hC⟩ := ((Set.finite_Iic N).image fun k : ℕ => |S k - k|).bddAbove
    exact ⟨C, fun k hk => hC ⟨k, hk, rfl⟩⟩
  filter_upwards [hP.eventually_ge_atTop (1 / η), hP.eventually_ge_atTop (C / η), hP.eventually_gt_atTop 0] with j h1 h2 h3
  refine ⟨OrderIso.refl _, fun t => by simp [hε.le], fun t ht => ?_⟩
  change dist (seqRun (P j) x t) (linePath t) ≤ ε
  rw [seqRun_apply h3]
  have e0 : ((t / Real.toNNReal (1 / P j) : ℝ≥0) : ℝ) = t * P j := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]; field_simp
  have e1 := Nat.floor_le (show 0 ≤ (t / Real.toNNReal (1 / P j)) from bot_le)
  have e2 := Nat.lt_floor_add_one (t / Real.toNNReal (1 / P j))
  rw [← NNReal.coe_le_coe, e0] at e1
  rw [← NNReal.coe_lt_coe, e0] at e2
  push_cast at e1 e2
  set k := ⌊t / Real.toNNReal (1 / P j)⌋₊
  have hT : (t : ℝ) ≤ T := by exact_mod_cast ht
  have b0 : 1 / P j ≤ η := by rw [div_le_iff₀ h3]; rwa [div_le_iff₀ hη0, mul_comm] at h1
  have b1 : |(k : ℝ) / P j - t| ≤ η := by
    rw [abs_le]
    constructor
    · have : (t : ℝ) ≤ (k + 1) / P j := by rw [le_div_iff₀ h3]; exact e2.le
      rw [add_div] at this; linarith
    · have : (k : ℝ) / P j ≤ t := by rw [div_le_iff₀ h3]; exact e1
      linarith
  have b2 : |S k - k| ≤ η * P j := by
    rcases le_total k N with hk | hk
    · refine (hC k hk).trans ?_
      rwa [div_le_iff₀ hη0, mul_comm] at h2
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0]; simp only [hS, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, abs_zero]; positivity
      have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
      have h4 := (hN k hk).le
      rw [Real.dist_eq, div_sub_one hk0.ne', abs_div, abs_of_pos hk0, div_le_iff₀ hk0] at h4
      refine h4.trans ?_
      have h5 : (k : ℝ) ≤ ((T : ℝ) + 1) * P j := e1.trans (mul_le_mul_of_nonneg_right (by linarith) h3.le)
      calc δ * k ≤ δ * (((T : ℝ) + 1) * P j) := mul_le_mul_of_nonneg_left h5 hδ0.le
        _ = η * P j := by rw [hδ]; field_simp
  have b3 : |((∑ i ∈ Finset.range k, x i : ℕ) : ℝ) / P j - t| ≤ 2 * η := by
    have : |((∑ i ∈ Finset.range k, x i : ℕ) : ℝ) / P j - k / P j| ≤ η := by
      rw [← sub_div, abs_div, abs_of_pos h3, div_le_iff₀ h3]
      push_cast; exact b2
    calc _ ≤ |((∑ i ∈ Finset.range k, x i : ℕ) : ℝ) / P j - k / P j| + |(k : ℝ) / P j - t| := abs_sub_le _ _ _
      _ ≤ 2 * η := by linarith
  refine (dist_pair (b1.trans (by linarith)) b3).trans ?_
  rw [hη]; linarith

/-- The first runs of a sequence are the sequence stopped. -/
theorem floor_stop {m : ℝ≥0} (hm : 0 < m) (u : ℝ≥0) (n : ℕ) : ⌊min u (n * m) / m⌋₊ = min ⌊u / m⌋₊ n := by
  rw [← min_div_div_right hm.le, mul_div_cancel_right₀ _ hm.ne']
  rcases le_total (u / m) n with h | h
  · rw [min_eq_left h, min_eq_left]
    have := Nat.floor_mono h
    rwa [Nat.floor_natCast] at this
  · rw [min_eq_right h, Nat.floor_natCast, min_eq_right]
    have := Nat.floor_mono h
    rwa [Nat.floor_natCast] at this

theorem start_length {S : Type} (n : ℕ) (x : ℕ → S) : (start n x).length = n := by simp [start]

theorem start_take {S : Type} (n k : ℕ) (x : ℕ → S) : (start n x).take k = start (min k n) x := by
  rw [start, ← List.map_take, List.take_range]; rfl

theorem start_sum (n : ℕ) (x : ℕ → ℕ) : (start n x).sum = ∑ i ∈ Finset.range n, x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start, List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ← ih]; simp [start]

theorem run_stop {P : ℝ} (hP : 0 < P) (n : ℕ) (x : ℕ → ℕ) :
    runPath P (start n x) = stopPath (seqRun P x) (n * Real.toNNReal (1 / P)) := by
  have hm : 0 < Real.toNNReal (1 / P) := Real.toNNReal_pos.2 (by positivity)
  refine P574.path_ext fun u => ?_
  rw [stopPath_apply, runPath_apply hP, seqRun_apply hP, seqRun_apply hP, floor_stop hm, start_length, start_take, start_sum]
  ext a
  fin_cases a <;> simp

theorem small_tail {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal (tailC * Real.exp (-R / 2)) ≤ ε := by
  have h1 : Tendsto (fun R : ℝ => ENNReal.ofReal (tailC * Real.exp (-R / 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ => tailC * Real.exp (-R / 2)) atTop (𝓝 (tailC * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      have := (tendsto_id (α := ℝ) (x := atTop)).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
      refine (tendsto_neg_atTop_atBot.comp this).congr fun R => ?_
      simp [neg_div]
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  obtain ⟨R, hR, h0⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  exact ⟨R, h0, hR⟩

/-- **The runs of the first stage.** -/
theorem stage_runs {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {s t : ℕ} (i : Fin t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set S12.SidePath, IsCompact K ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, stageLaw s t (P j)
      {a | ¬(runPath (P j) (a.2.2 i) ∈ K ∧ (a.2.1 i : ℝ) ≤ M * P j ∧ ((a.2.2 i).sum : ℝ) ≤ M * P j)} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR, hR'⟩ := small_tail hε2
  have : TopologicalSpace.MetrizableSpace S12.SidePath := P574.path_metrizable
  have : StandardBorelSpace S12.SidePath := P574.path_standard
  obtain ⟨K₀, hK₀, h0⟩ := OT.of_tendsto (ν := P574.iid geoLaw ℕ) (S := fun _ : ℕ => univ) (fun _ => .univ)
    (h := fun j => seqRun (P j)) (fun j => (seqRun_measurable _).aemeasurable)
    (geo_lln.mono fun x hx => ⟨linePath, fun U hU => ((seqRun_tendsto hP hx).eventually hU).mono fun _ h _ => h⟩) (ε / 2) hε2
  obtain ⟨K, hK, h1⟩ := stop_compact hK₀ R.toNNReal
  obtain ⟨M, hM, h2⟩ := compact_bound hK R.toNNReal
  refine ⟨K, hK, max M R, hM.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hP.eventually_ge_atTop 2] with j hj
  have hP0 : 0 < P j := by linarith
  have hm : 0 < Real.toNNReal (1 / P j) := Real.toNNReal_pos.2 (by positivity)
  set E : Set (List ℕ) := {r | ¬(runPath (P j) r ∈ K ∧ (r.length : ℝ) ≤ max M R * P j ∧ (r.sum : ℝ) ≤ max M R * P j)} with hE
  refine (measure_mono fun a ha => ?_).trans (stage_chunk (by linarith) i (E := E) (δ := ε) ?_)
  · by_cases h : (a.2.2 i).length = a.2.1 i
    · left; intro h'; exact ha (by rw [← h]; exact h')
    · exact .inr h
  refine (list_tail geoLaw hj R (B := {x | seqRun (P j) x ∉ K₀}) fun n hn x hx => ?_).trans (mul_le_mul_left ?_ _)
  · have hx : seqRun (P j) x ∈ K₀ := not_not.1 hx
    have hnm : (n * Real.toNNReal (1 / P j) : ℝ≥0) ≤ R.toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hR.le,
        NNReal.coe_natCast, mul_one_div, div_le_iff₀ hP0]
      exact hn
    have h3 : runPath (P j) (start n x) ∈ K := by rw [run_stop hP0]; exact h1 _ hx _ hnm
    refine not_not.2 ⟨h3, ?_, ?_⟩
    · rw [start_length]; exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le)
    · have h3' : ‖runPath (P j) (start n x) R.toNNReal‖ ≤ M := h2 _ h3 _ le_rfl
      have h4 : |runPath (P j) (start n x) R.toNNReal 1| ≤ M :=
        (by simpa using PiLp.norm_apply_le (runPath (P j) (start n x) R.toNNReal) 1 : _ ≤ _).trans h3'
      rw [runPath_apply hP0, List.take_of_length_le] at h4
      · have h6 : ((start n x).sum : ℝ) / P j ≤ M := (abs_le.1 h4).2
        rw [div_le_iff₀ hP0] at h6
        exact h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le)
      · rw [start_length]
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hm]; exact_mod_cast hnm
  · have h3 := h0 j
    rw [Measure.restrict_univ] at h3
    exact (add_le_add h3 hR').trans_eq (ENNReal.add_halves ε)

end CriticalFK.P966
