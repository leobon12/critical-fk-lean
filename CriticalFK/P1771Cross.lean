import CriticalFK.P1771Joint
import CriticalFK.P1694Eval

/-! P1771: a side of a path crosses a level by a jump, with room on both sides; a countable form, and what it excludes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1771

/-- The countable dense set of times. -/
abbrev tm (i : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 i

/-- The right side of X stays above D + q up to some time and goes there below D - q. -/
def Cross (D : ℝ) (X : S12.SidePath) : Prop :=
  ∃ q : ℚ, 0 < q ∧ ∀ n : ℕ, ∃ i i' : ℕ, (tm i' : ℝ) < tm i + 1 / ((n : ℝ) + 1) ∧ X (tm i') 1 < D - q ∧ ∀ k, tm k ≤ tm i → D + q ≤ X (tm k) 1

theorem tm_in {U : Set ℝ≥0} (hU : IsOpen U) (h : U.Nonempty) : ∃ i, tm i ∈ U :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hU h

/-- The side does not touch the level from above. -/
theorem Cross.no_touch {D : ℝ} {X : S12.SidePath} (h : Cross D X) {θ : ℝ≥0} (h1 : X θ 1 = D) (h2 : ∀ s ≤ θ, D ≤ X s 1) : False := by
  obtain ⟨q, hq, h⟩ := h
  have hq : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨δ, hδ, hr⟩ := P1694.path_near X θ hq
  have near : ∀ s : ℝ≥0, θ ≤ s → (s : ℝ) < θ + δ → |X s 1 - D| < q := fun s h3 h4 => by
    have h5 : (θ : ℝ) ≤ s := h3
    rw [← h1]
    exact (P1694.coord_dist _ _ 1).trans_lt ((hr s (by rw [abs_lt]; constructor <;> linarith)).2 h3)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨i, i', k1, k2, k3⟩ := h n
  have h3 : θ < tm i' := by
    by_contra h4
    have := h2 _ (not_lt.1 h4)
    linarith
  have h4 : tm i ≤ θ := by
    by_contra h4
    have h4 := not_le.1 h4
    have h5 : θ < θ + δ.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ)
    obtain ⟨k, hk⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 (lt_min h4 h5))
    have h6 : (tm k : ℝ) < θ + δ := by
      have : (tm k : ℝ) < ((θ + δ.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 (hk.2.trans_le (min_le_right _ _))
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
    have h7 := abs_lt.1 (near _ hk.1.le h6)
    have h8 := k3 k (hk.2.le.trans (min_le_left _ _))
    linarith [h7.2]
  have h5 : (tm i : ℝ) ≤ θ := h4
  have h6 := abs_lt.1 (near _ h3.le (by linarith))
  linarith [h6.1]

/-- A crossing by a jump at τ. -/
theorem cross_of {D : ℝ} {X : S12.SidePath} {τ : ℝ≥0} (h0 : 0 < τ) {l : ℝ} (h1 : X τ 1 < D) (h2 : D < l) (h3 : ∀ s < τ, l ≤ X s 1) : Cross D X := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < min (l - D) ((D - X τ 1) / 2) from lt_min (by linarith) (by linarith))
  have q1 := hq.trans_le (min_le_left _ _)
  have q2 := hq.trans_le (min_le_right _ _)
  refine ⟨q, by exact_mod_cast hq0, fun n => ?_⟩
  have hn : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨δ, hδ, hr⟩ := P1694.path_near X τ hq0
  have a1 : τ - (1 / (2 * ((n : ℝ) + 1))).toNNReal < τ := tsub_lt_self h0 (Real.toNNReal_pos.2 hn)
  obtain ⟨i, hi⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 a1)
  have a2 : τ < τ + (min δ (1 / (2 * ((n : ℝ) + 1)))).toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 (lt_min hδ hn))
  obtain ⟨i', hi'⟩ := tm_in isOpen_Ioo (nonempty_Ioo.2 a2)
  have b1 : (tm i' : ℝ) < τ + min δ (1 / (2 * ((n : ℝ) + 1))) := by
    have := NNReal.coe_lt_coe.2 hi'.2
    rwa [NNReal.coe_add, Real.coe_toNNReal _ (lt_min hδ hn).le] at this
  have b2 : (τ : ℝ) < tm i + 1 / (2 * ((n : ℝ) + 1)) := by
    have h4 : τ < tm i + (1 / (2 * ((n : ℝ) + 1))).toNNReal := lt_add_of_tsub_lt_right hi.1
    have := NNReal.coe_lt_coe.2 h4
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hn.le] at this
  have b3 : (τ : ℝ) < tm i' := hi'.1
  refine ⟨i, i', ?_, ?_, fun k hk => ?_⟩
  · have e : 1 / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by field_simp; norm_num
    rw [e]
    linarith [min_le_right δ (1 / (2 * ((n : ℝ) + 1)))]
  · have h5 := (P1694.coord_dist _ _ 1).trans_lt ((hr (tm i') (by rw [abs_lt]; constructor <;> linarith [min_le_left δ (1 / (2 * ((n : ℝ) + 1)))])).2 hi'.1.le)
    have h6 := (abs_lt.1 h5).2
    linarith
  · have := h3 (tm k) (hk.trans_lt hi.2)
    linarith

/-- **The property of the labels and the path of one node**: no label lies at the source, and a label on the right side is cut off by a jump
over it, never touched. -/
def Level (e : Both2) : Prop :=
  ∀ j, e.1.2.2.2.2 j < 1 → 0 < Int.fract (e.1.2.2.2.2 j - e.1.2.1) ∧
    (e.2 0 0 < Int.fract (e.1.2.2.2.2 j - e.1.2.1) * (e.2 0 0 + e.2 0 1) →
      Cross (Int.fract (e.1.2.2.2.2 j - e.1.2.1) * (e.2 0 0 + e.2 0 1) - e.2 0 0) e.2)

theorem measurableSet_level : MeasurableSet {e | Level e} := by
  have me : ∀ (t : ℝ≥0) (i : Fin 2), Measurable fun e : Both2 => e.2 t i := fun t i => (P661.eval_measurable t i).comp measurable_snd
  have ml : ∀ j, Measurable fun e : Both2 => e.1.2.2.2.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_fst.snd.snd.snd.snd
  have mf : ∀ j, Measurable fun e : Both2 => Int.fract (e.1.2.2.2.2 j - e.1.2.1) := fun j => ((ml j).sub measurable_fst.snd.fst).fract
  have mp : ∀ j, Measurable fun e : Both2 => Int.fract (e.1.2.2.2.2 j - e.1.2.1) * (e.2 0 0 + e.2 0 1) := fun j => (mf j).mul ((me 0 0).add (me 0 1))
  have lt : ∀ {f g : Both2 → ℝ}, Measurable f → Measurable g → Measurable fun e => f e < g e := fun hf hg => (measurableSet_lt hf hg).mem
  have le : ∀ {f g : Both2 → ℝ}, Measurable f → Measurable g → Measurable fun e => f e ≤ g e := fun hf hg => (measurableSet_le hf hg).mem
  refine measurableSet_setOfPred.2 (.forall fun j => (lt (ml j) measurable_const).imp ((lt measurable_const (mf j)).and
    ((lt (me 0 0) (mp j)).imp (.exists fun q => measurable_const.and (.forall fun n => .exists fun i => .exists fun i' => measurable_const.and
      ((lt (me _ 1) (((mp j).sub (me 0 0)).sub measurable_const)).and (.forall fun k => measurable_const.imp
        (le (((mp j).sub (me 0 0)).add measurable_const) (me _ 1)))))))))

end CriticalFK.P1771
