import CriticalFK.P1753Close
import CriticalFK.P1402Plan

/-! P1753: `P1402.Gap3`, the block atoms of the reference near every point of the scales. No key and no
scale is left out: the limit density is positive and continuous everywhere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1753
open I01 P1402

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- The limit of `atomDens`. -/
def limitAtom (x : P883.Coord c b) : ℝ :=
  ((∏ i, bump (x.2.1 i) / P883.countLimit) * ∏ j, bump (x.2.2 j) / P883.countLimit) *
  (S13.gaussian 0 1 x.1 / P883.limitSum c b x.1)

theorem bump_continuous : Continuous bump := by unfold bump; fun_prop

theorem limitAtom_pos (x : P883.Coord c b) : 0 < limitAtom c b x :=
  mul_pos (mul_pos (Finset.prod_pos fun _ _ => div_pos (bump_pos _) P883.countLimit_pos)
    (Finset.prod_pos fun _ _ => div_pos (bump_pos _) P883.countLimit_pos))
    (div_pos (P310.gaussian_pos _ _ _) (P883.limitSum_pos c b _))

theorem limit_of {A B : ℕ → ℝ} {S : ℕ → (Fin (c.dim b) → ℝ) → ℝ} {x : ℕ → P883.Coord c b}
    {x₀ : P883.Coord c b} (hx : Tendsto x atTop (𝓝 x₀)) (hA : Tendsto A atTop (𝓝 P883.countLimit))
    (hB : Tendsto B atTop (𝓝 P883.countLimit))
    (hS : Tendsto (fun n => S n (x n).1) atTop (𝓝 (P883.limitSum c b x₀.1))) :
    Tendsto (fun n => ((∏ i, bump ((x n).2.1 i) / A n) * ∏ j, bump ((x n).2.2 j) / B n) *
      (S13.gaussian 0 1 (x n).1 / S n (x n).1)) atTop (𝓝 (limitAtom c b x₀)) := by
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) := (continuous_fst.tendsto _).comp hx
  have h2 : ∀ i, Tendsto (fun n => (x n).2.1 i) atTop (𝓝 (x₀.2.1 i)) := fun i =>
    ((show Continuous fun z : P883.Coord c b => z.2.1 i by fun_prop).tendsto _).comp hx
  have h3 : ∀ i, Tendsto (fun n => (x n).2.2 i) atTop (𝓝 (x₀.2.2 i)) := fun i =>
    ((show Continuous fun z : P883.Coord c b => z.2.2 i by fun_prop).tendsto _).comp hx
  have hl := P883.countLimit_pos.ne'
  exact ((tendsto_finsetProd _ fun i _ => ((bump_continuous.tendsto _).comp (h2 i)).div hA hl).mul
    (tendsto_finsetProd _ fun i _ => ((bump_continuous.tendsto _).comp (h3 i)).div hB hl)).mul
    ((P310.gaussian_tendsto one_pos tendsto_const_nhds tendsto_const_nhds h1).div hS
      (P883.limitSum_pos c b _).ne')

theorem limitAtom_continuous : Continuous (limitAtom c b) :=
  continuous_iff_seqContinuous.2 fun _ _ hx =>
    limit_of c b (S := fun _ => P883.limitSum c b) hx tendsto_const_nhds tendsto_const_nhds
      (P310.normalizer_tendsto _ (P883.latticeMap_injective _) one_pos
        ((continuous_fst.tendsto _).comp hx) tendsto_const_nhds tendsto_const_nhds)

theorem atomDens_tendsto {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {x : ℕ → P883.Coord c b}
    {x₀ : P883.Coord c b} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => atomDens c b (P n) (x n)) atTop (𝓝 (limitAtom c b x₀)) := by
  refine limit_of c b (S := fun n => P883.affineSum (P883.fibreLattice c b) (P n)) hx
    (P883.total_tendsto (P883.peeling_atTop hP)) (P883.total_tendsto hP) ?_
  simp only [P883.affineSum_eq]
  exact P310.affineSum_tendsto _ (P883.latticeMap_injective _) hP one_pos
    ((continuous_fst.tendsto _).comp hx) tendsto_const_nhds tendsto_const_nhds

/-- The scaled numbers of the block, read from the scales. -/
def reading (s : ChartScales) : P883.Coord c b := P883.coord c b (scaleParameter c b s)

theorem reading_continuous : Continuous (reading c b) :=
  (P883.coord_continuous c b).comp (P1298.scaleParameter_continuous c b)

/-- Uniform convergence near one point, also when the limit is taken at a second nearby point. -/
theorem near_uniform {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (y : P883.Coord c b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ᶠ j in atTop, ∀ x z : P883.Coord c b, dist x z < η → dist z y < η →
      |atomDens c b (P j) x - limitAtom c b z| ≤ δ := by
  obtain ⟨η, hη, hc1⟩ := Metric.continuousAt_iff.1 (limitAtom_continuous c b).continuousAt (δ / 4)
    (by positivity : 0 < δ / 4)
  have hu := P883.ball_uniform (V := fun j => atomDens c b (P j)) (limitAtom_continuous c b)
    (fun _ _ _ hk hx => atomDens_tendsto c b (hP.comp hk) hx) (‖y‖ + η) (δ / 4) (by positivity)
  refine ⟨η / 2, half_pos hη, ?_⟩
  filter_upwards [hu] with j h1 x z d1 d2
  have d3 : dist x y < η := (dist_triangle x z y).trans_lt (by linarith)
  have hx : ‖x‖ ≤ ‖y‖ + η := by
    have h := norm_add_le (x - y) y
    rw [sub_add_cancel, ← dist_eq_norm] at h
    linarith
  have t1 := h1 x hx
  have t2 := (hc1 d3).le
  have t3 := (hc1 (d2.trans (half_lt_self hη))).le
  rw [Real.dist_eq] at t2 t3
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> linarith

theorem block_ne_zero {c : FiniteChartCode} {P : ℝ} {k : RawChartKey c}
    (hk : completedReferenceLaw c P {k} ≠ 0) (b : Fin c.blocks) : referenceBlockLaw c b P {k.1 b} ≠ 0 := by
  intro h0
  have := reference_probability c P
  have h3 := (ENNReal.toReal_pos hk (measure_ne_top _ _)).ne'
  refine h3 ((reference_atom c P k).trans (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ b) ?_) _))
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- **Block atoms of the reference** (`P1402.Gap3`). -/
theorem Gap3_of : CriticalFK.P1402.Gap3 := by
  intro c hc _ P hP hlim b
  refine ⟨fun _ _ => True, fun s => limitAtom c b (reading c b s), univ, ?_, ⟨isOpen_univ, ?_⟩,
    ((limitAtom_continuous c b).comp (reading_continuous c b)).continuousOn,
    fun s _ => limitAtom_pos c b _, ?_⟩
  · simp [Usual]
  · intro R₀ _; simp
  intro s _ K _ δ hδ
  obtain ⟨η, hη, hu⟩ := near_uniform c b hlim (reading c b s) hδ
  have hz : Tendsto (fun j => errorConst c * P j ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num)).comp hlim).const_mul (errorConst c)
  refine ⟨reading c b ⁻¹' Metric.ball (reading c b s) η,
    Metric.isOpen_ball.preimage (reading_continuous c b), Metric.mem_ball_self hη, ?_⟩
  filter_upwards [hu, hz.eventually (gt_mem_nhds hη)] with j h1 h2 k hk hV _
  have hw : 0 ≤ (headBias (compiledLayout c b) (k.1 b).1.1).toReal *
    P1300.blockWeight P1300.At.now c b (P j) (k.1 b) :=
      mul_nonneg ENNReal.toReal_nonneg (block_nonneg c b (hP j) _)
  have d1 : dist (P883.coord c b (blockParameter (k.1 b) (P j))) (reading c b (keyScales c (P j) k)) < η := by
    rw [dist_eq_norm]; exact (coord_close hc (hP j) hk.1 b).trans_lt h2
  have t := h1 _ _ d1 hV
  rw [block_atom c b hc (hP j) (k.1 b) (block_ne_zero hk.1.1 b), ← sub_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right t hw

end CriticalFK.P1753
