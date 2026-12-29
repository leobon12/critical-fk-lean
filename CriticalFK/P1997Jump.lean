import CriticalFK.P1997Pair
import CriticalFK.P1771Cross

/-! P1997: a side of a path crosses a level by a jump of a given size (`Drop`), in a countable form, and what it means. Used for the labels which a child takes from its parent. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1997
open P1771

/-- The side σ of X stays above D + q up to some time and goes there below D - q, by a jump of size p. -/
def Drop (σ : Fin 2) (D p : ℝ) (X : S12.SidePath) : Prop :=
  ∃ q : ℚ, 0 < q ∧ ∀ n : ℕ, ∃ i i' : ℕ, tm i < tm i' ∧ (tm i' : ℝ) < tm i + 1 / ((n : ℝ) + 1) ∧ X (tm i') σ < D - q ∧ (∀ k, tm k ≤ tm i → D + q ≤ X (tm k) σ) ∧
    |X (tm i) σ - X (tm i') σ - p| < 1 / ((n : ℝ) + 1)

theorem coord_left (X : S12.SidePath) (σ : Fin 2) (θ : ℝ≥0) : Tendsto (fun s => X s σ) (𝓝[<] θ) (𝓝 (Function.leftLim (fun s => X s) θ σ)) :=
  ((EuclideanSpace.proj σ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto _).comp (P1694.left_tendsto X θ)

/-- What a drop is: before some time τ the side is above D + q, at τ it is below, and the jump has size p. -/
theorem Drop.at {σ : Fin 2} {D p : ℝ} {X : S12.SidePath} (h : Drop σ D p X) (hD : 0 ≤ D) {T : ℝ≥0} (hT : ∀ s, T ≤ s → X s σ = 0) :
    ∃ τ : ℝ≥0, 0 < τ ∧ X τ σ < D ∧ (∀ s < τ, D < X s σ) ∧ Function.leftLim (fun s => X s) τ σ - X τ σ = p := by
  obtain ⟨q, hq, h⟩ := h
  have hq : (0 : ℝ) < q := by exact_mod_cast hq
  choose i i' k1 k2 k3 k4 k5 using h
  have hle : ∀ n, tm (i n) ≤ T := fun n => by
    by_contra hc
    have := k4 n (i n) le_rfl
    rw [hT _ (not_le.1 hc).le] at this
    linarith
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => (⟨zero_le, hle n⟩ : tm (i n) ∈ Icc 0 T))
  have hn : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have l1 : Tendsto (fun n => (tm (i (φ n)) : ℝ)) atTop (𝓝 (τ : ℝ)) := (NNReal.continuous_coe.tendsto _).comp hlim
  have l2 : Tendsto (fun n => (tm (i' (φ n)) : ℝ)) atTop (𝓝 (τ : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l1 (by simpa using l1.add hn) (fun n => (NNReal.coe_lt_coe.2 (k1 _)).le) fun n => (k2 _).le
  have near : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
      (tm (i (φ n)) < τ → |X (tm (i (φ n))) σ - Function.leftLim (fun s => X s) τ σ| < ε) ∧ (τ ≤ tm (i (φ n)) → |X (tm (i (φ n))) σ - X τ σ| < ε) ∧
      (tm (i' (φ n)) < τ → |X (tm (i' (φ n))) σ - Function.leftLim (fun s => X s) τ σ| < ε) ∧ (τ ≤ tm (i' (φ n)) → |X (tm (i' (φ n))) σ - X τ σ| < ε) := by
    intro ε hε
    obtain ⟨r, hr, h1⟩ := P1694.path_near X τ hε
    have e1 := (Metric.tendsto_nhds.1 l1) r hr
    have e2 := (Metric.tendsto_nhds.1 l2) r hr
    filter_upwards [e1, e2] with n e1 e2
    rw [Real.dist_eq] at e1 e2
    exact ⟨fun h => (P1694.coord_dist _ _ σ).trans_lt ((h1 _ e1).1 h), fun h => (P1694.coord_dist _ _ σ).trans_lt ((h1 _ e1).2 h),
      fun h => (P1694.coord_dist _ _ σ).trans_lt ((h1 _ e2).1 h), fun h => (P1694.coord_dist _ _ σ).trans_lt ((h1 _ e2).2 h)⟩
  have split : ∀ᶠ n in atTop, tm (i (φ n)) < τ ∧ τ ≤ tm (i' (φ n)) := by
    filter_upwards [near hq] with n ⟨a1, a2, a3, a4⟩
    have b1 := k4 (φ n) _ le_rfl
    have b2 := k3 (φ n)
    constructor
    · by_contra hc
      have hc := not_lt.1 hc
      have c1 := abs_lt.1 (a2 hc)
      have c2 := abs_lt.1 (a4 (hc.trans (k1 _).le))
      linarith [c1.1, c1.2, c2.1, c2.2]
    · by_contra hc
      have hc := not_le.1 hc
      have c1 := abs_lt.1 (a1 ((k1 _).trans hc))
      have c2 := abs_lt.1 (a3 hc)
      linarith [c1.1, c1.2, c2.1, c2.2]
  have m1 : Tendsto (fun n => X (tm (i (φ n))) σ) atTop (𝓝 (Function.leftLim (fun s => X s) τ σ)) :=
    Metric.tendsto_nhds.2 fun ε hε => by filter_upwards [near hε, split] with n a b using a.1 b.1
  have m2 : Tendsto (fun n => X (tm (i' (φ n))) σ) atTop (𝓝 (X τ σ)) :=
    Metric.tendsto_nhds.2 fun ε hε => by filter_upwards [near hε, split] with n a b using a.2.2.2 b.2
  obtain ⟨n₀, hn₀⟩ := split.exists
  refine ⟨τ, zero_le.trans_lt hn₀.1, ?_, fun s hs => ?_, ?_⟩
  · have := le_of_tendsto m2 (.of_forall fun n => (k3 (φ n)).le)
    linarith
  · -- from the dense times to all times, by right continuity
    have hev : ∀ᶠ n in atTop, s < tm (i (φ n)) := hlim.eventually (lt_mem_nhds hs)
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨r, hr, h1⟩ := P1694.path_near X s (half_pos hq)
    obtain ⟨k, hk⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 (lt_min hn (lt_add_of_pos_right s (Real.toNNReal_pos.2 hr))))
    have a1 := k4 (φ n) k (hk.2.le.trans (min_le_left _ _))
    have a2 : (tm k : ℝ) < s + r := by
      have := NNReal.coe_lt_coe.2 (hk.2.trans_le (min_le_right _ _))
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hr.le] at this
    have a3 : (s : ℝ) < tm k := NNReal.coe_lt_coe.2 hk.1
    have a4 := abs_lt.1 ((P1694.coord_dist _ _ σ).trans_lt ((h1 (tm k) (by rw [abs_lt]; constructor <;> linarith)).2 hk.1.le))
    linarith [a4.2]
  · have h1 : Tendsto (fun n => |X (tm (i (φ n))) σ - X (tm (i' (φ n))) σ - p|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun n => (k5 (φ n)).le) hn
    have h2 := ((m1.sub m2).sub_const p).abs
    have := abs_eq_zero.1 (tendsto_nhds_unique h2 h1)
    linarith

/-- A crossing by a jump at τ is a drop. -/
theorem drop_of {σ : Fin 2} {D p : ℝ} {X : S12.SidePath} {τ : ℝ≥0} (h0 : 0 < τ) {l : ℝ} (h1 : X τ σ < D) (h2 : D < l) (h3 : ∀ s < τ, l ≤ X s σ)
    (h4 : Function.leftLim (fun s => X s) τ σ - X τ σ = p) : Drop σ D p X := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < min (l - D) ((D - X τ σ) / 2) from lt_min (by linarith) (by linarith))
  have q1 := hq.trans_le (min_le_left _ _)
  have q2 := hq.trans_le (min_le_right _ _)
  refine ⟨q, by exact_mod_cast hq0, fun n => ?_⟩
  have hn : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have e : 1 / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by field_simp; norm_num
  obtain ⟨δ, hδ, hr⟩ := P1694.path_near X τ (lt_min hq0 hn)
  have hm : 0 < min δ (1 / (2 * ((n : ℝ) + 1))) := lt_min hδ hn
  obtain ⟨i, hi⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 (tsub_lt_self h0 (Real.toNNReal_pos.2 hm)))
  obtain ⟨i', hi'⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 (lt_add_of_pos_right τ (Real.toNNReal_pos.2 hm)))
  have b1 : (tm i' : ℝ) < τ + min δ (1 / (2 * ((n : ℝ) + 1))) := by
    have := NNReal.coe_lt_coe.2 hi'.2
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hm.le] at this
  have b2 : (τ : ℝ) < tm i + min δ (1 / (2 * ((n : ℝ) + 1))) := by
    have := NNReal.coe_lt_coe.2 (lt_add_of_tsub_lt_right hi.1)
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hm.le] at this
  have b3 : (τ : ℝ) < tm i' := hi'.1
  have b4 : (tm i : ℝ) < τ := hi.2
  have m1 := min_le_left δ (1 / (2 * ((n : ℝ) + 1)))
  have m2 := min_le_right δ (1 / (2 * ((n : ℝ) + 1)))
  have c1 := (P1694.coord_dist _ _ σ).trans_lt ((hr (tm i') (by rw [abs_lt]; constructor <;> linarith)).2 hi'.1.le)
  have c2 := (P1694.coord_dist _ _ σ).trans_lt ((hr (tm i) (by rw [abs_lt]; constructor <;> linarith)).1 hi.2)
  have d1 := abs_lt.1 (c1.trans_le (min_le_left _ _))
  have d2 := abs_lt.1 (c1.trans_le (min_le_right _ _))
  have d3 := abs_lt.1 (c2.trans_le (min_le_right _ _))
  refine ⟨i, i', hi.2.trans hi'.1, by rw [e]; linarith, by linarith [d1.2], fun k hk => ?_, ?_⟩
  · have := h3 (tm k) (hk.trans_lt hi.2)
    linarith
  · rw [e, abs_lt]
    constructor <;> linarith [d2.1, d2.2, d3.1, d3.2]

/-- **The property of a node and a child**: a label of the parent which is on the list of the child lies on a side and is cut off by a jump of the size of the child. -/
def Cutoff (e : Both2 × Both2) : Prop :=
  e.2.1.1 = true → e.2.1.2.1 = 0 → ∀ j, e.2.1.2.2.2.2 j < 1 →
    (Int.fract (e.1.1.2.2.2.2 j - e.1.1.2.1) * (e.1.2 0 0 + e.1.2 0 1) < e.1.2 0 0 ∧
      Drop 0 (e.1.2 0 0 - Int.fract (e.1.1.2.2.2.2 j - e.1.1.2.1) * (e.1.2 0 0 + e.1.2 0 1)) e.2.1.2.2.2.1 e.1.2) ∨
    (e.1.2 0 0 < Int.fract (e.1.1.2.2.2.2 j - e.1.1.2.1) * (e.1.2 0 0 + e.1.2 0 1) ∧
      Drop 1 (Int.fract (e.1.1.2.2.2.2 j - e.1.1.2.1) * (e.1.2 0 0 + e.1.2 0 1) - e.1.2 0 0) e.2.1.2.2.2.1 e.1.2)

theorem drop_meas {f g : Both2 × Both2 → ℝ} (hf : Measurable f) (hg : Measurable g) (σ : Fin 2) : Measurable fun e : Both2 × Both2 => Drop σ (f e) (g e) e.1.2 := by
  have me : ∀ (t : ℝ≥0) (i : Fin 2), Measurable fun e : Both2 × Both2 => e.1.2 t i := fun t i => (P661.eval_measurable t i).comp measurable_fst.snd
  have lt : ∀ {f g : Both2 × Both2 → ℝ}, Measurable f → Measurable g → Measurable fun e => f e < g e := fun hf hg => (measurableSet_lt hf hg).mem
  have le : ∀ {f g : Both2 × Both2 → ℝ}, Measurable f → Measurable g → Measurable fun e => f e ≤ g e := fun hf hg => (measurableSet_le hf hg).mem
  exact .exists fun q => measurable_const.and (.forall fun n => .exists fun i => .exists fun i' => measurable_const.and (measurable_const.and
    ((lt (me _ σ) (hf.sub measurable_const)).and ((Measurable.forall fun k => measurable_const.imp (le (hf.add measurable_const) (me _ σ))).and
      (lt (((me _ σ).sub (me _ σ)).sub hg).abs measurable_const)))))

theorem measurableSet_cutoff : MeasurableSet {e | Cutoff e} := by
  have me : ∀ (t : ℝ≥0) (i : Fin 2), Measurable fun e : Both2 × Both2 => e.1.2 t i := fun t i => (P661.eval_measurable t i).comp measurable_fst.snd
  have ml : ∀ j, Measurable fun e : Both2 × Both2 => e.1.1.2.2.2.2 j := fun j => (measurable_pi_apply j).comp measurable_fst.fst.snd.snd.snd.snd
  have ml' : ∀ j, Measurable fun e : Both2 × Both2 => e.2.1.2.2.2.2 j := fun j => (measurable_pi_apply j).comp measurable_snd.fst.snd.snd.snd.snd
  have mp : ∀ j, Measurable fun e : Both2 × Both2 => Int.fract (e.1.1.2.2.2.2 j - e.1.1.2.1) * (e.1.2 0 0 + e.1.2 0 1) := fun j =>
    (((ml j).sub measurable_fst.fst.snd.fst).fract).mul ((me 0 0).add (me 0 1))
  have mc : Measurable fun e : Both2 × Both2 => e.2.1.2.2.2.1 := measurable_snd.fst.snd.snd.snd.fst
  have lt : ∀ {f g : Both2 × Both2 → ℝ}, Measurable f → Measurable g → Measurable fun e => f e < g e := fun hf hg => (measurableSet_lt hf hg).mem
  have h1 : Measurable fun e : Both2 × Both2 => e.2.1.1 = true := (measurable_snd.fst.fst (measurableSet_singleton true)).mem
  have h2 : Measurable fun e : Both2 × Both2 => e.2.1.2.1 = 0 := (measurable_snd.fst.snd.fst (measurableSet_singleton (0 : ℝ))).mem
  refine measurableSet_setOfPred.2 (h1.imp (h2.imp (.forall fun j => (lt (ml' j) measurable_const).imp
    (((lt (mp j) (me 0 0)).and (drop_meas ((me 0 0).sub (mp j)) mc 0)).or ((lt (me 0 0) (mp j)).and (drop_meas ((mp j).sub (me 0 0)) mc 1))))))

end CriticalFK.P1997
