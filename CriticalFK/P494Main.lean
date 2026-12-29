import CriticalFK.P494Uniform
import CriticalFK.P494Glue
import CriticalFK.P494Cells
import CriticalFK.S48StatementsSphere

/-! P494, **E1, p. 84**: `S48.ExactPairs`, the coupling at exact volume, both sides at once. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03 S09

attribute [local instance] standard_state standard_loops

theorem seenNear_mono {ε₁ ε : ℝ} (h : ε₁ ≤ ε) {n : ℕ} {c : P191.CutCode} {q : Seen} (H : SeenNear ε₁ n c q) : SeenNear ε n c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  exact ⟨resolved_mono h h1, resolved_mono h h2, h3.trans_le h, h4.trans_le h, h5.trans_le h, h6.trans_le h,
    fun i => ⟨(h7 i).1.trans_le h, (h7 i).2.trans_le h⟩⟩

theorem window_mass {a b : ℝ} (ha : 0 < a) : S48.pairWindow a b univ = limitLaw (Icc a b) univ := by
  have h := congrArg (fun m : Measure Seen => m univ) (view_law (b := b) ha)
  simp only [map_mass measurable_view] at h
  rwa [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := unif), mul_one] at h

theorem standard_pairs : StandardBorelSpace PairSample := by
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : StandardBorelSpace ST3.LoopCollection := inferInstance
  exact inferInstanceAs (StandardBorelSpace (((ℝ × ℝ) × (S04.DiskState × S04.DiskState) × ℝ) × (Bool → ST3.LoopCollection)))

/-- The sample of the limit law and its label are attached to what is seen of them. -/
theorem lift_view {a b : ℝ} (ha : 0 < a) (hV : limitLaw (Icc a b) univ ≠ ⊤) {ε : ℝ} {n : ℕ} {R : Measure (P191.CutCode × Seen)} [IsFiniteMeasure R]
    (h2 : R.map Prod.snd ≤ limitLaw (Icc a b)) {e : ℝ≥0∞} (h3 : R {z | ¬ SeenNear ε n z.1 z.2} ≤ e) :
    ∃ R' : Measure (P191.CutCode × PairSample), R'.map Prod.fst = R.map Prod.fst ∧ R'.map Prod.snd ≤ S48.pairWindow a b ∧
      R' {z | ¬ PairNear ε n z.1 z.2} ≤ e := by
  have hu : IsProbabilityMeasure unif := inferInstance
  have hw : S48.pairWindow a b univ ≠ ⊤ := by rw [window_mass ha]; exact hV
  have fw : IsFiniteMeasure (S48.pairWindow a b) := ⟨hw.lt_top⟩
  have mg : Measurable fun q : PairSample × ℝ => (view q, q) := measurable_view.prodMk measurable_id
  let M : Measure (Seen × (PairSample × ℝ)) := ((S48.pairWindow a b).prod unif).map fun q => (view q, q)
  have hM : M.map Prod.fst = limitLaw (Icc a b) := by
    rw [← view_law ha, Measure.map_map measurable_fst mg]; rfl
  have fM : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  have ne : Nonempty (PairSample × ℝ) := by
    have h0 : Nonempty ST3.LoopCollection := nonempty_of_isProbabilityMeasure loops
    have h1 : IsProbabilityMeasure (S04.diskLaw 2 1) := inferInstance
    have h2 : Nonempty S04.DiskState := nonempty_of_isProbabilityMeasure (S04.diskLaw 2 1)
    infer_instance
  have sP0 := standard_pairs
  have sP : StandardBorelSpace (PairSample × ℝ) := inferInstance
  obtain ⟨μR, f1, b1, b2⟩ := attach (R := R) measurable_snd (M := M) (h2.trans (le_of_eq hM.symm))
  have mf : Measurable fun z : (P191.CutCode × Seen) × (PairSample × ℝ) => (z.1.1, z.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have ms : Measurable fun z : (P191.CutCode × Seen) × (PairSample × ℝ) => (z.1.2, z.2) := measurable_fst.snd.prodMk measurable_snd
  refine ⟨μR.map fun z => (z.1.1, z.2.1), ?_, ?_, ?_⟩
  · rw [← b1, Measure.map_map measurable_fst mf, Measure.map_map measurable_fst measurable_fst]; rfl
  · have mt : Measurable fun q : Seen × (PairSample × ℝ) => q.2.1 := measurable_snd.fst
    have e1 : (μR.map fun z => (z.1.1, z.2.1)).map Prod.snd = (μR.map fun z => (z.1.2, z.2)).map fun q => q.2.1 := by
      rw [Measure.map_map measurable_snd mf, Measure.map_map mt ms]; rfl
    have e2 : M.map (fun q => q.2.1) = S48.pairWindow a b := by
      have : M.map (fun q => q.2.1) = ((S48.pairWindow a b).prod unif).map Prod.fst := by rw [Measure.map_map mt mg]; rfl
      rw [this, Measure.map_fst_prod, measure_univ, one_smul]
    rw [e1, ← e2]
    exact Measure.map_mono b2 mt
  · let N := toMeasurable R {z | ¬ SeenNear ε n z.1 z.2}
    have mN : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN : μR (Prod.fst ⁻¹' N) ≤ e := by
      rw [← Measure.map_apply measurable_fst mN, b1, measure_toMeasurable]; exact h3
    have g1 : ∀ᵐ q ∂M, q.1 = view q.2 := by
      have mS : MeasurableSet {q : Seen × (PairSample × ℝ) | q.1 = view q.2} := measurableSet_eq_fun measurable_fst (measurable_view.comp measurable_snd)
      exact (ae_map_iff mg.aemeasurable mS).2 (ae_of_all _ fun _ => rfl)
    have g2 : ∀ᵐ z ∂μR, z.1.2 = view z.2 := ae_of_ae_map (f := fun z : (P191.CutCode × Seen) × (PairSample × ℝ) => (z.1.2, z.2)) ms.aemeasurable (ae_mono b2 g1)
    refine push_bad (p := fun q : P191.CutCode × PairSample => PairNear ε n q.1 q.2) mf (measurable_fst mN) hN (g2.mono fun z hz hz' => ?_)
    have h4 : SeenNear ε n z.1.1 z.1.2 := by
      by_contra h
      exact hz' (subset_toMeasurable _ _ h)
    rw [hz] at h4
    exact pairNear_of h4

theorem ExactPairs_of (h1 : CriticalFK.S48.ReservoirTheorem) (h2 : CriticalFK.S48.DiskTheorem) (h3 : CriticalFK.S48.TreeExists) :
    CriticalFK.S48.ExactPairs := by
  intro a b ha hab side ε hε
  -- masses
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp (-2) / a ^ 2 + 1) with hK
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  set L := scaleLaw (Icc a b) univ with hL
  have hLt : L ≠ ⊤ := (scaleLaw_finite measurableSet_Icc ha subset_rfl).measure_univ_lt_top.ne
  set V := limitLaw (Icc a b) univ with hV
  have hV0 : V ≠ 0 := limitLaw_pos ha hab
  have mass : ∀ J, MeasurableSet J → J ⊆ Icc a b → limitLaw J univ ≤ K * scaleLaw J univ := fun J mJ hJ =>
    (limitLaw_mass mJ ha fun t ht => (hJ ht).1).trans (by gcongr; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hVt : V ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hKt hLt) (mass _ measurableSet_Icc subset_rfl)
  have hP : S48.pairWindow a b univ = V := window_mass ha
  -- the errors
  set e₀ : ℝ≥0∞ := ENNReal.ofReal (min ε 1) * V / 8 with he₀
  have e₀0 : e₀ ≠ 0 := (ENNReal.div_pos (mul_ne_zero (ENNReal.ofReal_pos.2 (lt_min hε one_pos)).ne' hV0) (by norm_num)).ne'
  obtain ⟨x₁, p1, q1⟩ := ENNReal.exists_nnreal_pos_mul_lt hLt e₀0
  set ε' : ℝ := min ε x₁ with hε'
  have pε' : 0 < ε' := lt_min hε (by exact_mod_cast p1)
  have qε' : L * ENNReal.ofReal ε' ≤ e₀ := by
    refine le_trans ?_ q1.le
    rw [mul_comm]
    gcongr
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq (ENNReal.ofReal_coe_nnreal))
  -- the cells
  obtain ⟨η, hη, hcell⟩ := cell_uniform h1 h2 h3 ha hab pε'
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (b - a) / η)
  have hba : 0 < b - a := by linarith
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  set w := (b - a) / M with hw
  have w0 : 0 < w := by positivity
  have wη : w ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hM
    rw [hw, div_le_iff₀ hM0]; linarith
  have hMw : a + M * w = b := by rw [hw]; field_simp; ring
  obtain ⟨ζ, pζ, qζ⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hKt) e₀0
  obtain ⟨θ, pθ, qθ⟩ := ENNReal.exists_nnreal_pos_mul_lt hKt e₀0
  have gL : ∑ i ∈ Finset.range M, scaleLaw (cell a w i) univ = L := by
    have h := grid_sum scaleLaw (by simp [scaleLaw]) (fun J J' _ hJ' h => scaleLaw_union hJ' h) a w0.le M
    rw [hMw] at h
    rw [hL, (closed_window ha hab).2, h, Measure.finsetSum_apply]
  have gV : ∑ i ∈ Finset.range M, limitLaw (cell a w i) = limitLaw (Icc a b) := by
    have h := grid_sum limitLaw (by simp [limitLaw, weight]) (fun J J' hJ _ h => limitLaw_union hJ h) a w0.le M
    rw [hMw] at h
    rw [(closed_window ha hab).1, h]
  filter_upwards [hcell, grid_ready ha hab w0.le hMw side (show 0 < η / 2 by positivity) (ζ := (ζ : ℝ≥0∞)) (θ := (θ : ℝ≥0∞)) (by exact_mod_cast pζ)
    (by exact_mod_cast pθ) ENNReal.coe_ne_top, P191.local_bound reservoir_limit ha hab] with n hcell hgrid hloc
  obtain ⟨hgrid, hrest⟩ := hgrid
  have hκ : ∀ p : ℕ × ℕ, scaleWindow a b n (tested side p) → cellCode n p.1 p.2 univ ≤ K := fun p hp =>
    cell_mass_tested side n p fun out => hloc _ out hp.1 hp.2
  -- one cell
  have one : ∀ i : ℕ, ∃ R : Measure (P191.CutCode × Seen), i < M →
      R.map Prod.fst ≤ Measure.sum (fun p => cellWeight a w side (η / 2) n i p • cellCode n p.1 p.2) ∧ R.map Prod.snd ≤ limitLaw (cell a w i) ∧
        R {z | ¬ SeenNear ε' n z.1 z.2} ≤ scaleLaw (cell a w i) univ * ENNReal.ofReal ε' ∧
        Measure.sum (fun p => cellWeight a w side (η / 2) n i p • cellCode n p.1 p.2) univ ≤
          R univ + (scaleLaw (cell a w i) univ * ENNReal.ofReal ε' + K * ζ) ∧
        limitLaw (cell a w i) univ ≤ R univ + (scaleLaw (cell a w i) univ * ENNReal.ofReal ε' + K * ζ) := fun i => by
    by_cases hi : i < M
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    have hsub := cell_subset w0.le hMw hi
    have mJ : MeasurableSet (cell a w i) := measurableSet_Ico
    have close : ∀ p, cellWeight a w side (η / 2) n i p ≠ 0 → InCell side (cell a w i) (η / 2) n p := fun p hp => by
      by_contra h; exact hp (ite_eq_right h)
    have h4 : ∀ p : ℕ × ℕ, ∃ S : Measure (P191.CutCode × Seen), cellWeight a w side (η / 2) n i p ≠ 0 →
        S.map Prod.fst ≤ scaleLaw (cell a w i) univ • cellCode n p.1 p.2 ∧ S.map Prod.snd ≤ limitLaw (cell a w i) ∧
        S {z | ¬ SeenNear ε' n z.1 z.2} ≤ scaleLaw (cell a w i) univ * ENNReal.ofReal ε' ∧
        scaleLaw (cell a w i) univ * cellCode n p.1 p.2 univ ≤ S univ + scaleLaw (cell a w i) univ * ENNReal.ofReal ε' ∧
        limitLaw (cell a w i) univ ≤ S univ + scaleLaw (cell a w i) univ * ENNReal.ofReal ε' ∧ cellCode n p.1 p.2 univ ≤ K := fun p => by
      by_cases hp : cellWeight a w side (η / 2) n i p = 0
      · exact ⟨0, fun h => absurd hp h⟩
      obtain ⟨c1, c2⟩ := close p hp
      obtain ⟨S, s1, s2, s3, s4, s5⟩ := hcell (cell a w i) mJ hsub ⟨_, c1⟩ p.1 p.2 fun t ht => by
        have h5 := (cell_width c1 ht).trans wη
        have h6 := abs_le.1 h5
        have h7 := abs_le.1 c2.le
        cases side
        · have h8 : |(p.1 : ℝ) / B n - t| ≤ η / 2 := h5
          have h9 := abs_le.1 h8
          exact ⟨h8.trans (by linarith), abs_le.2 ⟨by linarith, by linarith⟩⟩
        · have h8 : |(p.2 : ℝ) / B n - t| ≤ η / 2 := h5
          have h9 := abs_le.1 h8
          exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, h8.trans (by linarith)⟩
      exact ⟨S, fun _ => ⟨s1, s2, s3, s4, s5, hκ p (hsub c1)⟩⟩
    choose S hS using h4
    have m0 : scaleLaw (cell a w i) univ ≠ 0 := by
      have hlt : a + i * w < a + (i + 1 : ℕ) * w := by push_cast; linarith
      have pos := limitLaw_pos (ha.trans_le (cell_sub w0.le hMw hi).1) hlt
      intro h0
      have h5 := limitLaw_mass (J := Icc (a + i * w) (a + (i + 1 : ℕ) * w)) measurableSet_Icc (ha.trans_le (cell_sub w0.le hMw hi).1) (fun t ht => ht.1)
      rw [(closed_window (ha.trans_le (cell_sub w0.le hMw hi).1) hlt).2] at h5
      change _ ≤ _ * scaleLaw (cell a w i) univ at h5
      rw [h0, mul_zero] at h5
      exact pos (le_zero_iff.1 h5)
    have m1 : scaleLaw (cell a w i) univ ≠ ⊤ := (scaleLaw_finite mJ ha hsub).measure_univ_lt_top.ne
    obtain ⟨g1, g2⟩ := hgrid i (Finset.mem_range.2 hi)
    obtain ⟨R, r⟩ := glue_cell (p := SeenNear ε' n) (K := K) m0 m1 ENNReal.coe_ne_top g1 g2 hS (mass _ mJ hsub)
    exact ⟨R, fun _ => r⟩
  choose R hR using one
  -- the sum over the cells
  let Rt : Measure (P191.CutCode × Seen) := ∑ i ∈ Finset.range M, R i
  have hR' : ∀ i ∈ Finset.range M, _ := fun i hi => hR i (Finset.mem_range.1 hi)
  have t2 : Rt.map Prod.snd ≤ limitLaw (Icc a b) := by
    rw [← gV]
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Measure.map_apply measurable_snd hA]
    exact (hR' i hi).2.1 A
  have t1 : Rt.map Prod.fst ≤ codeWindow a b side n := by
    rw [codeWindow_sum ha]
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply measurable_fst hA, Measure.finsetSum_apply, Measure.sum_apply _ hA]
    calc _ ≤ ∑ i ∈ Finset.range M, ∑' p : ℕ × ℕ, cellWeight a w side (η / 2) n i p * cellCode n p.1 p.2 A := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← Measure.map_apply measurable_fst hA]
          refine ((hR' i hi).1 A).trans (le_of_eq ?_)
          rw [Measure.sum_apply _ hA]; rfl
      _ = ∑' p : ℕ × ℕ, (∑ i ∈ Finset.range M, cellWeight a w side (η / 2) n i p) * cellCode n p.1 p.2 A := by
          rw [← Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
          exact tsum_congr fun p => (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          rw [Measure.smul_apply, smul_eq_mul, ← weights_split w0.le hMw side (η / 2) n p]
          gcongr
          exact le_self_add
  have t3 : Rt {z | ¬ SeenNear ε n z.1 z.2} ≤ e₀ := by
    rw [Measure.finsetSum_apply]
    calc _ ≤ ∑ i ∈ Finset.range M, scaleLaw (cell a w i) univ * ENNReal.ofReal ε' := by
          have hs : {z : P191.CutCode × Seen | ¬ SeenNear ε n z.1 z.2} ⊆ {z | ¬ SeenNear ε' n z.1 z.2} := fun z hz h =>
            hz (seenNear_mono (min_le_left _ _) h)
          exact Finset.sum_le_sum fun i hi => (measure_mono hs).trans (hR' i hi).2.2.1
      _ = L * ENNReal.ofReal ε' := by rw [← Finset.sum_mul, gL]
      _ ≤ e₀ := qε'
  have err : ∑ i ∈ Finset.range M, (scaleLaw (cell a w i) univ * ENNReal.ofReal ε' + K * ζ) ≤ 2 * e₀ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, gL, Finset.sum_const, Finset.card_range, nsmul_eq_mul, two_mul]
    refine add_le_add qε' (le_trans (le_of_eq ?_) qζ.le)
    ring
  have t5 : V ≤ Rt univ + 3 * e₀ := by
    rw [hV, ← gV, Measure.finsetSum_apply, Measure.finsetSum_apply]
    calc _ ≤ ∑ i ∈ Finset.range M, (R i univ + (scaleLaw (cell a w i) univ * ENNReal.ofReal ε' + K * ζ)) := Finset.sum_le_sum fun i hi => (hR' i hi).2.2.2.2
      _ ≤ ∑ i ∈ Finset.range M, R i univ + 2 * e₀ := by rw [Finset.sum_add_distrib]; gcongr
      _ ≤ _ := by gcongr; norm_num
  have t4 : codeWindow a b side n univ ≤ Rt univ + 3 * e₀ := by
    rw [codeWindow_sum ha, Measure.sum_apply _ .univ, Measure.finsetSum_apply]
    calc _ = ∑' p : ℕ × ℕ, (∑ i ∈ Finset.range M, cellWeight a w side (η / 2) n i p * cellCode n p.1 p.2 univ +
            restWeight a w b M side (η / 2) n p * cellCode n p.1 p.2 univ) := by
          refine tsum_congr fun p => ?_
          rw [Measure.smul_apply, smul_eq_mul, ← weights_split w0.le hMw side (η / 2) n p, add_mul, Finset.sum_mul]
      _ = ∑ i ∈ Finset.range M, ∑' p : ℕ × ℕ, cellWeight a w side (η / 2) n i p * cellCode n p.1 p.2 univ +
            ∑' p : ℕ × ℕ, restWeight a w b M side (η / 2) n p * cellCode n p.1 p.2 univ := by
          rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
      _ ≤ ∑ i ∈ Finset.range M, (R i univ + (scaleLaw (cell a w i) univ * ENNReal.ofReal ε' + K * ζ)) + ∑' p, restWeight a w b M side (η / 2) n p * K := by
          refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (ENNReal.tsum_le_tsum fun p => ?_)
          · refine le_trans (le_of_eq ?_) (hR' i hi).2.2.2.1
            rw [Measure.sum_apply _ .univ]; rfl
          · unfold restWeight
            split
            · rename_i hp
              gcongr; exact hκ p hp.1
            · rw [zero_mul, zero_mul]
      _ ≤ (∑ i ∈ Finset.range M, R i univ + 2 * e₀) + e₀ := by
          rw [Finset.sum_add_distrib, ENNReal.tsum_mul_right]
          gcongr
          exact (mul_le_mul_left hrest K).trans qθ.le
      _ = _ := by ring
  have fR : IsFiniteMeasure Rt := ⟨by
    rw [← map_mass measurable_snd]
    exact (t2 univ).trans_lt hVt.lt_top⟩
  obtain ⟨R', u1, u2, u3⟩ := lift_view ha hVt t2 t3
  have u0 : R' univ = Rt univ := by
    rw [← map_mass (μ := R') measurable_fst, u1, map_mass measurable_fst]
  have e₀t : e₀ ≠ ⊤ := (ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) (by norm_num)).ne
  have he : 8 * e₀ = ENNReal.ofReal (min ε 1) * V := by
    rw [he₀]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hcode : codeWindow a b side n univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(measure_ne_top Rt univ), ENNReal.mul_ne_top (by norm_num) e₀t⟩) t4
  have hcode0 : codeWindow a b side n univ ≠ 0 := by
    intro h0
    have h5 : Rt univ = 0 := by
      have h6 := t1 univ
      rw [map_mass measurable_fst, h0] at h6
      exact le_zero_iff.1 h6
    rw [h5, zero_add] at t5
    have h6 : 8 * e₀ ≤ 3 * e₀ := by
      refine le_trans ?_ t5
      rw [he]
      calc _ ≤ 1 * V := by gcongr; exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (by simp)
        _ = V := one_mul _
    have h7 := (ENNReal.mul_le_mul_iff_left e₀0 e₀t).1 h6
    norm_num at h7
  refine coupled_normalized (R := R') (e := 3 * e₀) (u1.trans_le t1) u2 hcode (by rw [hP]; exact hVt) hcode0 (by rw [hP]; exact hV0)
    (u3.trans ?_) (by rw [u0]; exact t4) (by rw [u0, hP]; exact t5) ?_
  · calc e₀ = 1 * e₀ := (one_mul _).symm
      _ ≤ 3 * e₀ := by gcongr; norm_num
  · rw [hP]
    calc 2 * (3 * e₀) = 6 * e₀ := by rw [← mul_assoc]; norm_num
      _ ≤ 8 * e₀ := by gcongr; norm_num
      _ = ENNReal.ofReal (min ε 1) * V := he
      _ ≤ _ := by gcongr; exact min_le_left _ _

end CriticalFK.P494
