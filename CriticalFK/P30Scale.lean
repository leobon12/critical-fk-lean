import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! P30: how one-dimensional Hausdorff measure changes under a map which is locally almost a
similarity with factor `lam`. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- `g` is on `S`, near every point, almost a similarity with the factor `lam`. -/
def LocSim (g : X → Y) (S : Set X) (lam : X → ℝ≥0) : Prop :=
  ∀ x ∈ S, 0 < lam x ∧ ∀ K : ℝ≥0, 1 < K → ∃ r > (0 : ℝ),
    (∀ a ∈ Metric.ball x r ∩ S, ∀ b ∈ Metric.ball x r ∩ S,
      dist (g a) (g b) ≤ K * lam x * dist a b ∧ lam x * dist a b ≤ K * dist (g a) (g b)) ∧
    ∀ a ∈ Metric.ball x r ∩ S, lam a ≤ K * lam x ∧ lam x ≤ K * lam a

theorem locSim_piece {g : X → Y} {S : Set X} {lam : X → ℝ≥0} {x : X} (h0 : 0 < lam x) {K : ℝ≥0}
    (hK : 1 < K) {r : ℝ}
    (h1 : ∀ a ∈ Metric.ball x r ∩ S, ∀ b ∈ Metric.ball x r ∩ S,
      dist (g a) (g b) ≤ K * lam x * dist a b ∧ lam x * dist a b ≤ K * dist (g a) (g b))
    (h2 : ∀ a ∈ Metric.ball x r ∩ S, lam a ≤ K * lam x ∧ lam x ≤ K * lam a)
    {E : Set X} (hE : MeasurableSet E) (hs : E ⊆ Metric.ball x r ∩ S) :
    Measure.hausdorffMeasure 1 (g '' E) ≤
      (K : ℝ≥0∞) ^ 2 * ∫⁻ a in E, lam a ∂Measure.hausdorffMeasure 1 ∧
    ∫⁻ a in E, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 ≤
      (K : ℝ≥0∞) ^ 2 * Measure.hausdorffMeasure 1 (g '' E) := by
  have hK0 : K ≠ 0 := (zero_lt_one.trans hK).ne'
  -- the Hausdorff measures of the piece and of its image
  have a1 : Measure.hausdorffMeasure 1 (g '' E) ≤
      (K * lam x : ℝ≥0) * Measure.hausdorffMeasure 1 E := by
    have : LipschitzOnWith (K * lam x) g E :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
        push_cast; exact (h1 a (hs ha) b (hs hb)).1
    simpa using this.hausdorffMeasure_image_le (d := 1) zero_le_one
  have a2 : (lam x : ℝ≥0∞) * Measure.hausdorffMeasure 1 E ≤
      K * Measure.hausdorffMeasure 1 (g '' E) := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    have : Nonempty X := ⟨e⟩
    have hinj : InjOn g E := by
      intro a ha b hb e
      have := (h1 a (hs ha) b (hs hb)).2
      rw [e, dist_self, mul_zero] at this
      have h3 : dist a b ≤ 0 := by
        by_contra h; push Not at h
        have : (0 : ℝ) < lam x * dist a b := mul_pos (by exact_mod_cast h0) h
        linarith
      exact dist_le_zero.1 h3
    have hl : LipschitzOnWith (K / lam x) (Function.invFunOn g E) (g '' E) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb]
      have := (h1 a (hs ha) b (hs hb)).2
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast h0), mul_comm (dist a b)]
      exact this
    have h4 := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [hinj.leftInvOn_invFunOn.image_image] at h4
    simp only [ENNReal.rpow_one] at h4
    calc (lam x : ℝ≥0∞) * Measure.hausdorffMeasure 1 E
        ≤ lam x * ((K / lam x : ℝ≥0) * Measure.hausdorffMeasure 1 (g '' E)) := by gcongr
      _ = K * Measure.hausdorffMeasure 1 (g '' E) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ h0.ne']
  -- the integral
  have b1 : (lam x : ℝ≥0∞) * Measure.hausdorffMeasure 1 E ≤
      K * ∫⁻ a in E, lam a ∂Measure.hausdorffMeasure 1 := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hE (Eventually.of_forall fun a ha => ?_)
    exact_mod_cast (h2 a (hs ha)).2
  have b2 : ∫⁻ a in E, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 ≤
      K * lam x * Measure.hausdorffMeasure 1 E := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae' hE (Eventually.of_forall fun a ha => ?_)
    exact_mod_cast (h2 a (hs ha)).1
  constructor
  · refine a1.trans ?_
    push_cast
    rw [pow_two, mul_assoc, mul_assoc]
    gcongr
  · refine b2.trans ?_
    rw [pow_two, mul_assoc, mul_assoc]
    gcongr

/-- **Change of one-dimensional measure under a local similarity.** -/
theorem hausdorff_image_eq [SecondCountableTopology X] {g : X → Y} {S : Set X} {lam : X → ℝ≥0}
    (hinj : InjOn g S) (hmeas : ∀ E ⊆ S, MeasurableSet E → MeasurableSet (g '' E))
    (h : LocSim g S lam) {E : Set X} (hE : MeasurableSet E) (hES : E ⊆ S) :
    Measure.hausdorffMeasure 1 (g '' E) =
      ∫⁻ a in E, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 := by
  have key : ∀ K : ℝ≥0, 1 < K →
      Measure.hausdorffMeasure 1 (g '' E) ≤
        (K : ℝ≥0∞) ^ 2 * ∫⁻ a in E, lam a ∂Measure.hausdorffMeasure 1 ∧
      ∫⁻ a in E, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 ≤
        (K : ℝ≥0∞) ^ 2 * Measure.hausdorffMeasure 1 (g '' E) := by
    intro K hK
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    have h' : ∀ x : X, ∃ r > (0 : ℝ), x ∈ S → (∀ a ∈ Metric.ball x r ∩ S,
        ∀ b ∈ Metric.ball x r ∩ S,
        dist (g a) (g b) ≤ K * lam x * dist a b ∧ lam x * dist a b ≤ K * dist (g a) (g b)) ∧
        ∀ a ∈ Metric.ball x r ∩ S, lam a ≤ K * lam x ∧ lam x ≤ K * lam a := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨r, hr, h3⟩ := (h x hx).2 K hK; exact ⟨r, hr, fun _ => h3⟩
      · exact ⟨1, one_pos, fun h => absurd h hx⟩
    choose r hr hr' using h'
    obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := S) (f := fun x => Metric.ball x (r x))
      (fun x _ => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (hr x)))
    have htne : t.Nonempty := by
      obtain ⟨e, he⟩ := hne
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov (hES he)); exact ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := htc.exists_eq_range htne
    let P : ℕ → Set X := fun n => E ∩ disjointed (fun n => Metric.ball (u n) (r (u n))) n
    have hPm : ∀ n, MeasurableSet (P n) := fun n =>
      hE.inter (MeasurableSet.disjointed (fun n => measurableSet_ball) n)
    have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
      (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
    have hPE : ⋃ n, P n = E := by
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
      intro e he
      obtain ⟨x, ⟨n, rfl⟩, hx⟩ := mem_iUnion₂.1 (hcov (hES he)); exact mem_iUnion.2 ⟨n, hx⟩
    have hPS : ∀ n, P n ⊆ S := fun n => inter_subset_left.trans hES
    have hpc : ∀ n, P n ⊆ Metric.ball (u n) (r (u n)) ∩ S := fun n =>
      subset_inter (inter_subset_right.trans (disjointed_subset _ _)) (hPS n)
    have hp := fun n => locSim_piece (h (u n) (htS ⟨n, rfl⟩)).1 hK (hr' (u n) (htS ⟨n, rfl⟩)).1
      (hr' (u n) (htS ⟨n, rfl⟩)).2 (hPm n) (hpc n)
    have e1 : Measure.hausdorffMeasure 1 (g '' E) =
        ∑' n, Measure.hausdorffMeasure 1 (g '' P n) := by
      rw [← hPE, image_iUnion, measure_iUnion]
      · intro m n hmn
        refine disjoint_left.2 ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
        have := hinj (hPS n hb) (hPS m ha) e
        exact disjoint_left.1 (hPd hmn) ha (this ▸ hb)
      · exact fun n => hmeas _ (hPS n) (hPm n)
    have e2 : ∫⁻ a in E, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 =
        ∑' n, ∫⁻ a in P n, (lam a : ℝ≥0∞) ∂Measure.hausdorffMeasure 1 := by
      conv_lhs => rw [← hPE]
      exact lintegral_iUnion hPm hPd _
    rw [e1, e2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun n => (hp n).1, ENNReal.tsum_le_tsum fun n => (hp n).2⟩
  have hlim : ∀ I : ℝ≥0∞, Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ^ 2 * I)
      atTop (𝓝 I) := by
    intro I
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ≥0) + 1) : ℝ≥0)) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add 1
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const (b := I)
      (((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.tendsto_coe.2 h1)) (Or.inl (by simp))
    simpa using h2
  have hK : ∀ n : ℕ, (1 : ℝ≥0) < 1 + 1 / ((n : ℝ≥0) + 1) := fun n =>
    lt_add_of_pos_right _ (by positivity)
  exact le_antisymm (ge_of_tendsto' (hlim _) fun n => (key _ (hK n)).1)
    (ge_of_tendsto' (hlim _) fun n => (key _ (hK n)).2)

/-- The same in the form of a change of variables. -/
theorem lintegral_hausdorff_image [SecondCountableTopology X] {g : X → Y} {S : Set X}
    {lam : X → ℝ≥0} (hg : Measurable g) (hlam : Measurable lam) (hS : MeasurableSet S)
    (hinj : InjOn g S) (hmeas : ∀ E ⊆ S, MeasurableSet E → MeasurableSet (g '' E))
    (h : LocSim g S lam) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in g '' S, F y ∂Measure.hausdorffMeasure 1 =
      ∫⁻ x in S, F (g x) * lam x ∂Measure.hausdorffMeasure 1 := by
  have h1 : (Measure.hausdorffMeasure 1 : Measure Y).restrict (g '' S) =
      (((Measure.hausdorffMeasure 1 : Measure X).restrict S).withDensity
        (fun x => (lam x : ℝ≥0∞))).map g := by
    ext B hB
    rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB), Measure.restrict_apply hB,
      Measure.restrict_restrict (hg hB), ← hausdorff_image_eq hinj hmeas h ((hg hB).inter hS)
        inter_subset_right, image_preimage_inter]
  rw [h1, lintegral_map hF hg]
  refine (lintegral_withDensity_eq_lintegral_mul _ hlam.coe_nnreal_ennreal (hF.comp hg)).trans ?_
  exact lintegral_congr fun x => mul_comm _ _

end CriticalFK.P30
