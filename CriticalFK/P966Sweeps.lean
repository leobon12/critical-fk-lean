import CriticalFK.P966Walk
import CriticalFK.P873Small

/-! P966: the sweeps of the first reference stage: with probability close to one the path lies in a fixed compact set, and the
number of steps, the endpoint and all detached perimeters are of the order of their scales. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P966
open I01 S08

/-- The rescaled raw walk is tight along every sequence of scales. -/
theorem raw_tight {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set S12.SidePath, IsCompact K ∧ ∀ j, P574.raw {x | rawSequencePath (P j) (0, 0) x ∉ K} ≤ ε := by
  have : TopologicalSpace.MetrizableSpace S12.SidePath := P574.path_metrizable
  let G : ℝ → ProbabilityMeasure S12.SidePath := fun p => ⟨P574.raw.map (rawSequencePath p (0, 0)),
    (Measure.isProbabilityMeasure_map_iff (P162.measurable_rawSequencePath p _).aemeasurable).2 inferInstance⟩
  obtain ⟨ν, hν⟩ := P574.law_tendsto
  have ht : IsTightMeasureSet (range fun i => (G (P i) : Measure S12.SidePath)) := by
    refine P574.tight_of_tendsto' (fun i => G (P i)) ν ((hν G fun p => rfl).comp ?_)
      (fun i => P574.path_tight _) (P574.path_tight _)
    rw [Nat.cofinite_eq_atTop]; exact hP
  obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨K, hK, fun j => ?_⟩
  refine le_trans (le_of_eq ?_) (hKm _ ⟨j, rfl⟩)
  exact (Measure.map_apply (P162.measurable_rawSequencePath _ _) hK.measurableSet.compl).symm

theorem peeling_le {P : ℝ} (hP : 3 ≤ P) : F05.peelingTime P ≤ 5 * P := by
  have h1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact Real.exp_one_lt_three.le.trans hP
  unfold F05.peelingTime
  rw [div_le_iff₀ (by linarith)]
  have h2 : Real.pi ^ 2 / 2 ≤ 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ 5 * P := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ ≤ 5 * P * Real.log P := le_mul_of_one_le_right (by linarith) h1

/-- Some letter of the first `n` letters is bad: union bound. -/
theorem first_bad {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (A : Set S) (N : ℕ) : P574.iid ρ ℕ {x | ∃ k < N, x k ∈ A} ≤ N * ρ A := by
  have h : {x : ℕ → S | ∃ k < N, x k ∈ A} = ⋃ k ∈ Finset.range N, (fun x : ℕ → S => x k) ⁻¹' A := by
    ext x; simp
  rw [h]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h2 : ∀ k, P574.iid ρ ℕ ((fun x : ℕ → S => x k) ⁻¹' A) = ρ A := fun k => by
    rw [← Measure.map_apply (measurable_pi_apply k) A.to_countable.measurableSet]
    congr 1
    exact Measure.infinitePi_map_eval (fun _ : ℕ => ρ) k
  simp [h2]

theorem no_improper : P574.iid decoLaw ℕ {x | ∃ k, ¬ Proper (x k)} = 0 := by
  have h : {x : ℕ → DecoStep | ∃ k, ¬ Proper (x k)} = ⋃ N : ℕ, {x | ∃ k < N, x k ∈ {z | ¬ Proper z}} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨k, h⟩ => ⟨k + 1, k, by omega, h⟩, fun ⟨_, k, _, h⟩ => ⟨k, h⟩⟩
  rw [h, measure_iUnion_null_iff]
  intro N
  have := first_bad decoLaw {z | ¬ Proper z} N
  rw [improper_null, mul_zero] at this
  exact le_antisymm this zero_le

theorem odd_tendsto (R C : ℝ) : Tendsto (fun L : ℕ => ENNReal.ofReal (R * (5 * L)) * ENNReal.ofReal (C * (81 / 128) ^ L * (L + 1)))
    atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (show (0 : ℝ) ≤ 81 / 128 by norm_num) (by norm_num)
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0 : ℝ) ≤ 81 / 128 by norm_num) (by norm_num)
  have h3 : Tendsto (fun L : ℕ => |R| * 5 * |C| * ((L : ℝ) ^ 2 * (81 / 128) ^ L + (L : ℝ) ^ 1 * (81 / 128) ^ L)) atTop (𝓝 0) := by
    simpa using (h2.add h1).const_mul (|R| * 5 * |C|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ENNReal.tendsto_ofReal h3)
    (fun _ => zero_le) fun L => ?_
  have e1 : ENNReal.ofReal (R * (5 * L)) ≤ ENNReal.ofReal (|R| * (5 * L)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self R) (by positivity))
  have e2 : ENNReal.ofReal (C * (81 / 128) ^ L * (L + 1)) ≤ ENNReal.ofReal (|C| * (81 / 128) ^ L * (L + 1)) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self C)
  refine (mul_le_mul' e1 e2).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- A proper step with a small increment, not an odd face, detaches a small perimeter. -/
theorem child_small {z : DecoStep} (h : Proper z) {D : ℝ} (hz : |(z.1.2 : ℝ)| ≤ D) {L : ℕ} (hL : D + 2 ≤ L)
    (ho : z.2.1 ∉ Odd L) : (z.2.2.1 : ℝ) ≤ 3 * L := by
  obtain ⟨a, st, T⟩ := z
  obtain ⟨h1, h2⟩ := h
  change forgetStep st = a at h1
  change T.1 = st.child at h2
  change (T.1 : ℝ) ≤ 3 * L
  subst h1
  rw [h2]
  cases st with
  | bridge s j =>
    change |((-(j : ℤ) - 2 : ℤ) : ℝ)| ≤ D at hz
    change (j : ℝ) ≤ _
    push_cast at hz
    have := (abs_le.1 hz).1
    linarith
  | face s r =>
    change |(((r.length : ℤ) - 2 : ℤ) : ℝ)| ≤ D at hz
    change (r.sum : ℝ) ≤ _
    push_cast at hz
    have h3 := (abs_le.1 hz).2
    have h4 : r.length ≤ L := by exact_mod_cast (by linarith : (r.length : ℝ) ≤ L)
    by_contra h5
    exact ho ⟨s, r, rfl, h4, by exact_mod_cast not_le.1 h5⟩

theorem walk_succ (x : ℕ → RawMove) (k : ℕ) (a : Fin 2) : P574.walk x (k + 1) a = P574.walk x k a + P574.moveCoord (x k) a :=
  Finset.sum_range_succ _ _

theorem move_small {x : ℕ → RawMove} {k : ℕ} {D : ℝ} (h1 : ∀ a, |(P574.walk x k a : ℝ)| ≤ D)
    (h2 : ∀ a, |(P574.walk x (k + 1) a : ℝ)| ≤ D) : |((x k).2 : ℝ)| ≤ 2 * D := by
  have h : ∀ a, |(P574.moveCoord (x k) a : ℝ)| ≤ 2 * D := fun a => by
    have e : (P574.moveCoord (x k) a : ℝ) = P574.walk x (k + 1) a - P574.walk x k a := by rw [walk_succ]; push_cast; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith [h1 a, h2 a])
  rcases hx : (x k).1 with _ | _
  · simpa [P574.moveCoord, hx] using h 0
  · simpa [P574.moveCoord, hx] using h 1

/-- What is wanted of one sweep. -/
def Good (K : Set S12.SidePath) (M P : ℝ) (l : List DecoStep) : Prop :=
  stepWordPath P (l.map Prod.fst) ∈ K ∧ (l.length : ℝ) ≤ M * F05.peelingTime P ∧
    |((wordEndpoint (l.map Prod.fst)).1 : ℝ)| ≤ M * P ∧ |((wordEndpoint (l.map Prod.fst)).2 : ℝ)| ≤ M * P ∧
    ∀ z ∈ l, (z.2.2.1 : ℝ) ≤ M * P

theorem start_map (n : ℕ) (x : ℕ → DecoStep) : (start n x).map Prod.fst = start n fun k => (x k).1 := by simp [start]

/-- All prefixes of a walk in the compact set are bounded. -/
theorem walk_bound {K : Set S12.SidePath} {R M P : ℝ} (hP : 1 < P) (h2 : ∀ x ∈ K, ∀ u ≤ R.toNNReal, ‖x u‖ ≤ M) (hR : 0 < R)
    {n : ℕ} (hn : (n : ℝ) ≤ R * F05.peelingTime P) {x : ℕ → RawMove} (h : stepWordPath P (start n x) ∈ K) :
    ∀ k ≤ n, ∀ a, |(P574.walk x k a : ℝ)| ≤ M * P := by
  intro k hk a
  have hT := P163.clock_pos hP
  have hm := P163.clockMesh_pos hP
  have hu : (k * P163.clockMesh P : ℝ≥0) ≤ R.toNNReal := by
    rw [← NNReal.coe_le_coe, mesh_mul hP, Real.coe_toNNReal _ hR.le, div_le_iff₀ hT]
    exact (Nat.cast_le.2 hk).trans hn
  have h3 := (PiLp.norm_apply_le (stepWordPath P (start n x) (k * P163.clockMesh P)) a).trans (h2 _ h _ hu)
  rw [stepWordPath_apply hP, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast, start_take, min_eq_left hk, start_walk] at h3
  have hP0 : 0 < P := by linarith
  have h4 : |(P574.walk x k a : ℝ)| / |P| ≤ M := by
    fin_cases a
    · simpa using h3
    · simpa using h3
  rwa [abs_of_pos hP0, div_le_iff₀ hP0] at h4

theorem good_start {K₀ K : Set S12.SidePath} {R M P : ℝ} (hP : 3 ≤ P) (hR : 0 < R) (hM : 0 < M)
    (h1 : ∀ x ∈ K₀, ∀ t ≤ R.toNNReal, stopPath x t ∈ K) (h2 : ∀ x ∈ K, ∀ u ≤ R.toNNReal, ‖x u‖ ≤ M)
    {n : ℕ} (hn : (n : ℝ) ≤ R * F05.peelingTime P) {x : ℕ → DecoStep}
    (hx1 : rawSequencePath P (0, 0) (fun k => (x k).1) ∈ K₀) (hx2 : ∀ k, Proper (x k))
    (hx3 : ∀ k < n, (x k).2.1 ∉ Odd ⌈2 * M * P + P⌉₊) : Good K (R + 6 * M + 6) P (start n x) := by
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hT := P163.clock_pos hP1
  have hK : stepWordPath P (start n fun k => (x k).1) ∈ K := by
    rw [walk_stop hP1]
    refine h1 _ hx1 _ ?_
    rw [← NNReal.coe_le_coe, mesh_mul hP1, Real.coe_toNNReal _ hR.le, div_le_iff₀ hT]
    exact hn
  have hb := walk_bound hP1 h2 hR hn hK
  have hMP : M * P ≤ (R + 6 * M + 6) * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  refine ⟨by rwa [start_map], ?_, ?_, ?_, ?_⟩
  · rw [start_length]; exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) hT.le)
  · rw [start_map, start_walk]; exact (hb n le_rfl 0).trans hMP
  · rw [start_map, start_walk]; exact (hb n le_rfl 1).trans hMP
  · intro z hz
    obtain ⟨k, hk, rfl⟩ : ∃ k < n, x k = z := by simpa [start] using hz
    have h3 := move_small (hb k hk.le) (hb (k + 1) hk)
    have hc : 2 * M * P + P ≤ (⌈2 * M * P + P⌉₊ : ℝ) := Nat.le_ceil _
    have hc' : (⌈2 * M * P + P⌉₊ : ℝ) < 2 * M * P + P + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 := child_small (hx2 k) (D := 2 * (M * P)) h3 (by linarith) (hx3 k hk)
    refine h4.trans ?_
    have : 0 ≤ R * P := by positivity
    linarith

theorem stage_sweeps {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {s t : ℕ} (i : Fin s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set S12.SidePath, IsCompact K ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, stageLaw s t (P j)
      {a | ¬ Good K M (P j) (List.ofFn (a.1.2 i))} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < ε / 2 / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨R, hR, hR'⟩ := small_tail hε2
  obtain ⟨K₀, hK₀, h0⟩ := raw_tight hP hε4
  obtain ⟨K, hK, h1⟩ := stop_compact hK₀ R.toNNReal
  obtain ⟨M, hM, h2⟩ := compact_bound hK R.toNNReal
  obtain ⟨C, hC, hodd⟩ := odd_mass
  have hL : Tendsto (fun j => ⌈2 * M * P j + P j⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp (tendsto_atTop_mono' _ ?_ hP)
    filter_upwards [hP.eventually_ge_atTop 0] with j hj
    have : 0 ≤ 2 * M * P j := by positivity
    linarith
  refine ⟨K, hK, R + 6 * M + 6, by positivity, ?_⟩
  filter_upwards [hP.eventually_ge_atTop 3, (P873.peelingTime_atTop.comp hP).eventually_ge_atTop 2,
    ((odd_tendsto R C).comp hL).eventually_le_const hε4] with j hj hT ho
  have hT : 2 ≤ F05.peelingTime (P j) := hT
  set L := ⌈2 * M * P j + P j⌉₊ with hLdef
  refine stage_sweep (E := {l | ¬ Good K (R + 6 * M + 6) (P j) l}) (by linarith) i ?_
  set N := ⌊R * F05.peelingTime (P j)⌋₊
  let B1 : Set (ℕ → DecoStep) := {x | rawSequencePath (P j) (0, 0) (fun k => (x k).1) ∉ K₀}
  let B2 : Set (ℕ → DecoStep) := {x | ∃ k, ¬ Proper (x k)}
  let B3 : Set (ℕ → DecoStep) := {x | ∃ k < N, x k ∈ {z : DecoStep | z.2.1 ∈ Odd L}}
  refine (list_tail decoLaw hT R (B := B1 ∪ B2 ∪ B3) fun n hn x hx => ?_).trans (mul_le_mul_left ?_ _)
  · have hx1 : x ∉ B1 := fun h => hx (.inl (.inl h))
    have hx2 : x ∉ B2 := fun h => hx (.inl (.inr h))
    have hx3 : x ∉ B3 := fun h => hx (.inr h)
    exact not_not.2 (good_start hj hR hM h1 h2 hn (not_not.1 hx1) (fun k => by_contra fun h => hx2 ⟨k, h⟩)
      fun k hk h => hx3 ⟨k, hk.trans_le (Nat.le_floor hn), h⟩)
  · have e1 : P574.iid decoLaw ℕ B1 ≤ ε / 2 / 2 := by
      refine le_trans (le_of_eq ?_) (h0 j)
      rw [← deco_seq]
      have hf : Measurable fun (x : ℕ → DecoStep) (k : ℕ) => (x k).1 :=
        measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k)
      have hB : MeasurableSet {x | rawSequencePath (P j) (0, 0) x ∉ K₀} :=
        P162.measurable_rawSequencePath _ _ hK₀.measurableSet.compl
      exact (Measure.map_apply hf hB).symm
    have e3 : P574.iid decoLaw ℕ B3 ≤ ε / 2 / 2 := by
      refine (first_bad decoLaw _ N).trans (le_trans (mul_le_mul' ?_ (hodd L)) ho)
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
      refine mul_le_mul_of_nonneg_left ((peeling_le hj).trans ?_) hR.le
      have : 2 * M * P j + P j ≤ (L : ℝ) := Nat.le_ceil _
      have : 0 ≤ 2 * M * P j := by have : 0 < P j := by linarith
                                   positivity
      linarith
    have e : P574.iid decoLaw ℕ (B1 ∪ B2 ∪ B3) ≤ ε / 2 := by
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans ?_) e3).trans_eq (ENNReal.add_halves _))
      rw [no_improper, add_zero]; exact e1
    exact (add_le_add e hR').trans_eq (ENNReal.add_halves ε)

end CriticalFK.P966
