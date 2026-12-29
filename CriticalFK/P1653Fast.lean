import CriticalFK.P1382Tail

/-! P1653: fast convergence. A reader `G i` of the stages with values in functions of a mark m; if along x it converges for
almost every m, then along every recoupling which follows suitable events it converges for almost every m to the same
limit. Tails would give convergence in measure only; the number of controlled events grows fast instead. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1653
open I01 P1382

section Marks
variable {M : Type} [MeasurableSpace M] {ν : Measure M}

/-- Countably many functions are dense in the integrable ones. -/
theorem exists_dense [MeasurableSpace.CountablyGenerated M] [IsFiniteMeasure ν] :
    ∃ D : ℕ → M → ℝ, (∀ n, Measurable (D n)) ∧ ∀ f : M → ℝ, Integrable f ν → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ n, ∫⁻ m, ‖f m - D n m‖ₑ ∂ν < ε := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  refine ⟨fun n => TopologicalSpace.denseSeq (Lp ℝ 1 ν) n, fun n => (Lp.stronglyMeasurable _).measurable,
    fun f hf ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 ν)).exists_mem_open
    (Metric.isOpen_eball (x := hf.toL1 f) (r := ε)) ⟨_, Metric.mem_eball_self hε⟩
  refine ⟨n, ?_⟩
  rw [Metric.mem_eball, edist_comm, Lp.edist_def, eLpNorm_one_eq_lintegral_enorm] at hn
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hn
  filter_upwards [hf.coeFn_toL1] with m hm
  rw [Pi.sub_apply, hm]

/-- Fast convergence in mean gives convergence almost everywhere. -/
theorem ae_tendsto_of_fast {f : ℕ → M → ℝ} {g : M → ℝ} (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (h : ∀ᶠ j : ℕ in atTop, ∫⁻ m, ‖f j m - g m‖ₑ ∂ν ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ j) :
    ∀ᵐ m ∂ν, Tendsto (fun j => f j m) atTop (𝓝 (g m)) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  have hm : ∀ j, Measurable fun m => ‖f (j+J) m - g m‖ₑ := fun j => ((hf _).sub hg).enorm
  have h1 : ∫⁻ m, ∑' j, ‖f (j+J) m - g m‖ₑ ∂ν ≠ ∞ := by
    rw [lintegral_tsum fun j => (hm j).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j =>
      (hJ (j+J) (Nat.le_add_left _ _)).trans (mul_le_mul_right
        (pow_le_pow_right_of_le_one' (by simp : (2⁻¹ : ℝ≥0∞) ≤ 1) (Nat.le_add_right j J)) 2))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (by simp) (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hm) h1] with m h2
  rw [← tendsto_add_atTop_iff_nat J, tendsto_iff_edist_tendsto_0]
  simpa only [edist_eq_enorm_sub] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2.ne

end Marks

variable {Ω : Type} [MeasurableSpace Ω] {M : Type} [MeasurableSpace M]

/-- The ball around the centre D n of radius 2^(-k), for the reader of stage i. -/
def ball (ν : Measure M) (G : ℕ → RawStage → M → ℝ) (D : ℕ → M → ℝ) (c i : ℕ) : Set RawStage :=
  {s | ∫⁻ m, ‖G i s m - D c.unpair.1 m‖ₑ ∂ν < (2⁻¹ : ℝ≥0∞) ^ c.unpair.2}

theorem ball_measurable {ν : Measure M} [SFinite ν] {G : ℕ → RawStage → M → ℝ} {D : ℕ → M → ℝ}
    (hG : ∀ i, Measurable (Function.uncurry (G i))) (hD : ∀ n, Measurable (D n)) (c i : ℕ) :
    MeasurableSet (ball ν G D c i) := by
  have h : Measurable fun p : RawStage × M => ‖G i p.1 p.2 - D c.unpair.1 p.2‖ₑ :=
    ((hG i).sub ((hD _).comp measurable_snd)).enorm
  exact measurableSet_lt (Measurable.lintegral_prod_right' h) measurable_const

/-- **Fast convergence.** The limit is the one of x at the limit sample. -/
theorem fast [MeasurableSpace.CountablyGenerated M] (ν : Measure M) [IsFiniteMeasure ν]
    (x : RawSurfaceData Ω) [IsProbabilityMeasure x.primary.law] (hx : ∀ j, Measurable (rawStage x j))
    (G : ℕ → RawStage → M → ℝ) (hG : ∀ i, Measurable (Function.uncurry (G i)))
    (hp : ∀ i s s', partOf s = partOf s' → G i s = G i s') (hb : ∀ i s m, |G i s m| ≤ 1)
    (hc : ∀ᵐ ω ∂x.primary.law, ∀ᵐ m ∂ν, ∃ l, Tendsto (fun j => G j (rawStage x j ω) m) atTop (𝓝 l)) :
    ∃ e : Events Ω, e.Valid x ∧ ∀ (Ω' : Type) [MeasurableSpace Ω'] (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      Follows x e y r → ∃ π : Ω' → Ω, Measurable π ∧ y.primary.law.map π = x.primary.law ∧
        (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
          y.height ω = x.height (π ω)) ∧
        ∀ᵐ ω ∂y.primary.law, ∀ᵐ m ∂ν, ∃ l, Tendsto (fun j => G j (rawStage x j (π ω)) m) atTop (𝓝 l) ∧
          Tendsto (fun j => G (r j) (rawStage y j ω) m) atTop (𝓝 l) := by
  obtain ⟨D, hD, hd⟩ := exists_dense (ν := ν)
  have hGm : ∀ i s, Measurable (G i s) := fun i s => (hG i).comp measurable_prodMk_left
  let L : ℕ → Set Ω := fun c => {ω | ∀ᶠ j in atTop, rawStage x j ω ∈ ball ν G D c j}
  have hL : ∀ c, MeasurableSet (L c) := fun c => by
    have e : L c = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), rawStage x j ⁻¹' ball ν G D c j := by
      ext ω; simp [L, eventually_atTop]
    rw [e]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      hx j (ball_measurable hG hD c j)
  -- the limit function at a good sample
  have key : ∀ ω, (∀ᵐ m ∂ν, ∃ l, Tendsto (fun j => G j (rawStage x j ω) m) atTop (𝓝 l)) →
      ∃ g : M → ℝ, Measurable g ∧ Integrable g ν ∧
        (∀ᵐ m ∂ν, Tendsto (fun j => G j (rawStage x j ω) m) atTop (𝓝 (g m))) ∧
        Tendsto (fun j => ∫⁻ m, ‖G j (rawStage x j ω) m - g m‖ₑ ∂ν) atTop (𝓝 0) := by
    intro ω h
    obtain ⟨g, hg, h1⟩ := measurable_limit_of_tendsto_metrizable_ae
      (fun j => (hGm j (rawStage x j ω)).aemeasurable) h
    have h2 : ∀ᵐ m ∂ν, ‖g m‖ ≤ 1 := h1.mono fun m hm =>
      le_of_tendsto hm.norm (Eventually.of_forall fun j => hb _ _ _)
    refine ⟨g, hg, .of_bound hg.aestronglyMeasurable 1 h2, h1, ?_⟩
    have h3 := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (F := fun j m => ‖G j (rawStage x j ω) m - g m‖ₑ) (f := fun _ => 0) (fun _ => 2)
      (fun j => ((hGm _ _).sub hg).enorm) (fun j => by
        filter_upwards [h2] with m hm
        refine (enorm_sub_le).trans ?_
        rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
        refine add_le_add ?_ ?_
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hb _ _ _)
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 hm)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (by
        filter_upwards [h1] with m hm
        simpa only [edist_eq_enorm_sub] using tendsto_iff_edist_tendsto_0.1 hm)
    simpa using h3
  -- the balls cover
  have hcov : ∀ k, ∀ᵐ ω ∂x.primary.law, ∃ n, ω ∈ L (Nat.pair n k) := fun k => by
    filter_upwards [hc] with ω h
    obtain ⟨g, hg, hi, -, h1⟩ := key ω h
    obtain ⟨n, hn⟩ := hd g hi ((2⁻¹ : ℝ≥0∞) ^ k) (ENNReal.pow_pos (by simp) k)
    refine ⟨n, ?_⟩
    obtain ⟨b, hb1, hb2⟩ := exists_between hn
    have h2 : (0 : ℝ≥0∞) < 2⁻¹ ^ k - b := tsub_pos_of_lt hb2
    filter_upwards [h1.eventually_lt_const h2] with j hj
    change ∫⁻ m, _ ∂ν < _
    simp only [Nat.unpair_pair]
    calc ∫⁻ m, ‖G j (rawStage x j ω) m - D n m‖ₑ ∂ν
        ≤ ∫⁻ m, ‖G j (rawStage x j ω) m - g m‖ₑ + ‖g m - D n m‖ₑ ∂ν := lintegral_mono fun m => by
          simpa only [edist_eq_enorm_sub] using edist_triangle (G j (rawStage x j ω) m) (g m) (D n m)
      _ = _ + _ := lintegral_add_left ((hGm _ _).sub hg).enorm _
      _ < (2⁻¹ ^ k - b) + b := ENNReal.add_lt_add hj hb1
      _ = _ := tsub_add_cancel_of_le hb2.le
  have hN : ∀ k : ℕ, ∃ N : ℕ, x.primary.law {ω | ∀ n < N, ω ∉ L (Nat.pair n k)} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h1 : Antitone fun N : ℕ => {ω | ∀ n < N, ω ∉ L (Nat.pair n k)} :=
      fun a b hab ω h n hn => h n (hn.trans_le hab)
    have h2 := tendsto_measure_iInter_atTop (μ := x.primary.law) (fun N : ℕ => by
      have : {ω | ∀ n < N, ω ∉ L (Nat.pair n k)} = ⋂ n : ℕ, ⋂ (_ : n < N), (L (Nat.pair n k))ᶜ := by
        ext; simp
      rw [this]
      exact (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hL _).compl).nullMeasurableSet)
      h1 ⟨0, measure_ne_top _ _⟩
    have h3 : x.primary.law (⋂ N : ℕ, {ω | ∀ n < N, ω ∉ L (Nat.pair n k)}) = 0 :=
      measure_mono_null (fun ω h => by
        rintro ⟨n, hn⟩
        exact mem_iInter.1 h (n+1) n (Nat.lt_succ_self n) hn) (hcov k)
    rw [h3] at h2
    exact (h2.eventually_le_const (ENNReal.pow_pos (by simp) k)).exists
  choose N hN using hN
  refine ⟨⟨ball ν G D, L, fun j => (Finset.range (N j)).sup fun n => Nat.pair n j⟩,
    fun c => ⟨ball_measurable hG hD c, hL c, Eventually.of_forall fun ω h => h⟩, ?_⟩
  intro Ω' _ y r hf
  obtain ⟨-, -, -, π, Z, a1, a2, a3, -, a5, a6, a7⟩ := hf
  refine ⟨π, a1.1, a2, a3, ?_⟩
  have hsum : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j ≠ ∞ := by
    rw [ENNReal.tsum_geometric]; norm_num
  have b1 := ae_eventually_notMem (μ := y.primary.law)
    (s := fun j => π ⁻¹' {ω | ∀ n < N j, ω ∉ L (Nat.pair n j)})
    (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun j => (a1.2.2 _).trans_le (hN j)))
  have b2 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum a6))
  have b3 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum a7))
  have b4 : ∀ᵐ ω ∂y.primary.law, ∀ᵐ m ∂ν, ∃ l, Tendsto (fun j => G j (rawStage x j (π ω)) m) atTop (𝓝 l) :=
    ae_of_ae_map a1.1.aemeasurable (by rw [a2]; exact hc)
  filter_upwards [a5, b1, b2, b3, b4] with ω c1 c2 c3 c4 c5
  obtain ⟨g, hg, -, h1, h2⟩ := key _ c5
  have h3 := ae_tendsto_of_fast (ν := ν) (f := fun j => G (r j) (rawStage y j ω)) (fun j => hGm _ _) hg (by
    filter_upwards [c2, c3, c4] with j d1 d2 d3
    simp only [mem_preimage, mem_ofPred_eq, not_forall, not_not] at d1
    obtain ⟨n, hn, d1⟩ := d1
    have hle : Nat.pair n j ≤ (Finset.range (N j)).sup fun n => Nat.pair n j :=
      Finset.le_sup (f := fun n => Nat.pair n j) (Finset.mem_range.2 hn)
    have d4 : (Z j ω).2 (Nat.pair n j) = true := by
      by_contra h
      exact d2 ⟨_, hle, fun e => h (e.trans (decide_eq_true d1))⟩
    have d5 : (Z j ω).1 ∈ ball ν G D (Nat.pair n j) (r j) := by
      by_contra h
      exact d3 ⟨_, hle, d4, h⟩
    have d6 : G (r j) (Z j ω).1 = G (r j) (rawStage y j ω) := hp _ _ _ (Prod.ext (c1 j).1 (c1 j).2)
    have d7 : ∫⁻ m, ‖G (r j) (rawStage y j ω) m - D n m‖ₑ ∂ν < (2⁻¹ : ℝ≥0∞) ^ j := by
      have : ∫⁻ m, _ ∂ν < _ := d5
      simpa only [Nat.unpair_pair, d6] using this
    have d8 : ∫⁻ m, ‖D n m - g m‖ₑ ∂ν ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
      have h4 : Tendsto (fun i => (2⁻¹ : ℝ≥0∞) ^ j + ∫⁻ m, ‖G i (rawStage x i (π ω)) m - g m‖ₑ ∂ν) atTop
          (𝓝 (2⁻¹ ^ j + 0)) := h2.const_add _
      rw [add_zero] at h4
      refine ge_of_tendsto h4 ?_
      have d1' : ∀ᶠ i in atTop, rawStage x i (π ω) ∈ ball ν G D (Nat.pair n j) i := d1
      filter_upwards [d1'] with i hi
      have hi' : ∫⁻ m, ‖G i (rawStage x i (π ω)) m - D n m‖ₑ ∂ν < (2⁻¹ : ℝ≥0∞) ^ j := by
        have : ∫⁻ m, _ ∂ν < _ := hi
        simpa only [Nat.unpair_pair] using this
      calc ∫⁻ m, ‖D n m - g m‖ₑ ∂ν
          ≤ ∫⁻ m, ‖G i (rawStage x i (π ω)) m - D n m‖ₑ + ‖G i (rawStage x i (π ω)) m - g m‖ₑ ∂ν :=
            lintegral_mono fun m => by
              have := edist_triangle_left (D n m) (g m) (G i (rawStage x i (π ω)) m)
              simpa only [edist_eq_enorm_sub] using this
        _ = _ + _ := lintegral_add_left ((hGm _ _).sub (hD n)).enorm _
        _ ≤ _ := add_le_add hi'.le le_rfl
    calc ∫⁻ m, ‖G (r j) (rawStage y j ω) m - g m‖ₑ ∂ν
        ≤ ∫⁻ m, ‖G (r j) (rawStage y j ω) m - D n m‖ₑ + ‖D n m - g m‖ₑ ∂ν := lintegral_mono fun m => by
          simpa only [edist_eq_enorm_sub] using
            edist_triangle (G (r j) (rawStage y j ω) m) (D n m) (g m)
      _ = _ + _ := lintegral_add_left ((hGm _ _).sub (hD n)).enorm _
      _ ≤ _ := by rw [two_mul]; exact add_le_add d7.le d8)
  filter_upwards [h1, h3] with m h4 h5
  exact ⟨g m, h4, h5⟩

#print axioms fast
end CriticalFK.P1653
