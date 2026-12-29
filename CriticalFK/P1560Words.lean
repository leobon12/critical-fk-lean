import CriticalFK.P1560Jumps

/-! P1560: a peeling word has few steps with a large detached disk, uniformly over the splits which
are not pinched. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1560
open F14 S08
open P967 (routePath)

/-- One word: it is admissible, short, its path lies in S and its large rings are balanced. -/
theorem word_few {S : Set S12.SidePath} {T : ℝ≥0} {δ P : ℝ} {N : ℕ} (hP : 1 < P) (hδP : 12 ≤ δ * P)
    (hN : ∀ w ∈ S, ∀ (m : ℝ≥0) (I : Finset ℕ),
      (∀ i ∈ I, ((i + 1 : ℕ) : ℝ≥0) * m ≤ T ∧
        δ / 4 ≤ dist (w ((i : ℝ≥0) * m)) (w (((i + 1 : ℕ) : ℝ≥0) * m))) → I.card ≤ N)
    {b : SideLengths} {w : List Step} (ha : ∀ i, ∃ c, runLengths b (w.take i) = some c)
    (hS : routePath P (b,w) ∈ S) (hT : (w.length : ℝ) ≤ T * F05.peelingTime P) {K : ℕ} (hK : (K : ℝ) ≤ δ * P)
    (ho : ∀ (i : ℕ) (a : Step), w[i]? = some a → ¬ P909.Odd K (1/2) a) : (bigSteps (δ * P) w).card ≤ N := by
  have hP0 : 0 < P := by linarith
  refine hN _ hS (P163.clockMesh P) _ fun i hi => ?_
  obtain ⟨h1, a, h2, h3⟩ := Finset.mem_filter.1 hi
  have hlt := Finset.mem_range.1 h1
  constructor
  · rw [← NNReal.coe_le_coe, P1694.mesh_real hP, div_le_iff₀ (P163.clock_pos hP)]
    refine le_trans ?_ hT
    exact_mod_cast hlt
  · obtain ⟨c, hc⟩ := ha i
    obtain ⟨c', hc'⟩ := ha (i + 1)
    have h4 : lengthStep c a = some c' := by
      rw [List.take_add_one, h2, Option.toList_some, P483.append_lengths, hc, Option.bind_some] at hc'
      simp only [runLengths] at hc'
      cases h5 : lengthStep c a with
      | none => simp [h5] at hc'
      | some e => simpa [h5] using hc'
    have h5 := step_jump h4 hδP h3 hK (ho i a h2)
    rw [route_at hP, route_at hP, hc, hc', Option.getD_some, Option.getD_some]
    have h6 := dist_ge ((c.left : ℝ) / P) ((c.right : ℝ) / P) ((c'.left : ℝ) / P) ((c'.right : ℝ) / P)
    have h7 : ((c.left : ℝ) / P + (c.right : ℝ) / P) - ((c'.left : ℝ) / P + (c'.right : ℝ) / P) =
        ((c.perimeter : ℝ) - c'.perimeter) / P := by
      unfold SideLengths.perimeter
      push_cast
      field_simp
      ring
    rw [h7, abs_div, abs_of_pos hP0] at h6
    have h8 : δ / 2 ≤ |(c.perimeter : ℝ) - c'.perimeter| / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith

/-- Few steps with a large detached disk. -/
theorem words_few (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hl : Tendsto P atTop atTop) (K : ℝ) (L : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ N : ℕ, ∀ᶠ j in atTop, ∀ b : SideLengths,
      (b.perimeter : ℝ) ≤ K * P j → (∀ s, b.perimeter ≤ L * (b.get s + 1)) →
        peelingSequenceLaw b {s | N < (bigSteps (δ * P j) (S48.stopWord s)).card} ≤ η := by
  -- finite η
  wlog hfin : η ≠ ⊤ generalizing η
  · obtain ⟨N, hN⟩ := this (η := 1) one_pos ENNReal.one_ne_top
    exact ⟨N, hN.mono fun j h b h1 h2 => (h b h1 h2).trans (by rw [not_not.1 hfin]; exact le_top)⟩
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hη3' : η / 3 ≠ ⊤ := ENNReal.div_ne_top hfin (by norm_num)
  have he : 0 < (η / 3).toReal := ENNReal.toReal_pos hη3.ne' hη3'
  obtain ⟨S, hS, h1⟩ := P1661.RoutesTight_of P hP hl K L (η / 3) hη3
  obtain ⟨C, hC, h2⟩ := P1062.Gap9_of
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  let T : ℝ≥0 := Real.toNNReal (C * (4 * K') / (η / 3).toReal)
  have hT : (T : ℝ) = C * (4 * K') / (η / 3).toReal := Real.coe_toNNReal _ (by positivity)
  have hT0 : (0 : ℝ) < T := by rw [hT]; positivity
  obtain ⟨N, hN⟩ := few_jumps hS T (δ := δ / 4) (by positivity)
  obtain ⟨k₀, -, h3⟩ := P909.odd_small (δ := δ / 2) (ε := 1 / 2) (by positivity) (by norm_num) hη3
  refine ⟨N, ?_⟩
  have hc := tendsto_nat_ceil_atTop (α := ℝ)
  filter_upwards [h1, hl.eventually (clock_le hK'), hl.eventually_ge_atTop 3,
    hl.eventually_ge_atTop (12 / δ), (hc.comp hl).eventually_ge_atTop k₀,
    hl.eventually_ge_atTop (T * 5)] with j g1 g2 g3 g4 g5 g6 b hb hb'
  have hPj := hP j
  have ht : 0 < F05.peelingTime (P j) := P163.clock_pos (by linarith)
  let k := ⌈P j⌉₊
  have hk1 : P j ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < P j + 1 := Nat.ceil_lt_add_one hPj.le
  -- the length
  have g7 : peelingSequenceLaw b {s | (T : ℝ) * F05.peelingTime (P j) < (S48.stopWord s).length} ≤ η / 3 := by
    have hm : Measurable fun s : PeelingSequence => ((S48.stopWord s).length : ℝ≥0∞) := by
      have := P163.countable_step
      exact (Measurable.of_discrete (f := fun w : List Step => (w.length : ℝ≥0∞))).comp P488.measurable_stopWord
    have a1 := mul_meas_ge_le_lintegral₀ (μ := peelingSequenceLaw b) hm.aemeasurable
      (ENNReal.ofReal (T * F05.peelingTime (P j)))
    have a2 := g2 b.perimeter (by unfold SideLengths.perimeter; omega) (hb.trans (by gcongr; exact le_max_left _ _))
    have a3 := (a1.trans (h2 b)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left a2 hC.le))
    have a4 : C * (4 * K' * F05.peelingTime (P j)) = T * F05.peelingTime (P j) * (η / 3).toReal := by
      rw [hT]; field_simp
    have a5 : 0 < T * F05.peelingTime (P j) := by positivity
    rw [a4, ENNReal.ofReal_mul a5.le, ENNReal.ofReal_toReal hη3'] at a3
    have a6 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 a5).ne' ENNReal.ofReal_ne_top).1 a3
    refine (measure_mono fun s hs => ?_).trans a6
    change ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hs)
  have g8 := h3 k g5 b
  have g9 := g1 b hb hb'
  have hδP : 12 ≤ δ * P j := by rwa [div_le_iff₀ hδ, mul_comm] at g4
  calc _ ≤ peelingSequenceLaw b (({s | routePath (P j) (b,S48.stopWord s) ∉ S} ∪
        {s | (T : ℝ) * F05.peelingTime (P j) < (S48.stopWord s).length}) ∪
        {s | ∃ i < k ^ 2, ∃ x, (S48.stopWord s)[i]? = some x ∧ P909.Odd ⌈δ / 2 * k⌉₊ (1/2) x}) := by
        refine measure_mono_ae ?_
        filter_upwards [P1661.admissible_word b] with s hs hbig
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hcon
        obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
        refine absurd hbig (not_lt.2 (word_few (by linarith) hδP hN hs c1 c2 (K := ⌈δ / 2 * k⌉₊) ?_ ?_))
        · have : (⌈δ / 2 * k⌉₊ : ℝ) < δ / 2 * k + 1 := Nat.ceil_lt_add_one (by positivity)
          nlinarith
        · intro i a hi ho
          refine c3 ⟨i, ?_, a, hi, ho⟩
          have hil : i < (S48.stopWord s).length := (List.getElem?_eq_some_iff.1 hi).1
          have e1 : ((S48.stopWord s).length : ℝ) ≤ (k : ℝ) ^ 2 := by
            calc _ ≤ (T : ℝ) * F05.peelingTime (P j) := c2
              _ ≤ T * (5 * P j) := by gcongr; exact P966.peeling_le g3
              _ = T * 5 * P j := by ring
              _ ≤ k * k := by gcongr; exact g6.trans hk1
              _ = _ := by ring
          exact lt_of_lt_of_le hil (by exact_mod_cast e1)
    _ ≤ (η / 3 + η / 3) + η / 3 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add g9 g7)) g8)
    _ = η := ENNReal.add_thirds η

end CriticalFK.P1560
