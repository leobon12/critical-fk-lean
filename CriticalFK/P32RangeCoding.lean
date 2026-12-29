import CriticalFK.P32StableLaw

/-! Countable, Borel observations of intersections of closed ranges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.RangeCoding

abbrev Seq := (ℕ × ℕ) → ℝ

def jointHit (a b : ℝ) : Set (Seq × Seq) :=
  {z | ∀ n : ℕ, ∃ p q : ℕ × ℕ,
    z.1 p ∈ Ioo (a - 1 / (n + 1)) (b + 1 / (n + 1)) ∧
    |z.1 p - z.2 q| < 1 / (n + 1)}

lemma measurableSet_jointHit (a b : ℝ) : MeasurableSet (jointHit a b) := by
  have he : jointHit a b = ⋂ n : ℕ, ⋃ p : ℕ × ℕ, ⋃ q : ℕ × ℕ,
      {z : Seq × Seq | z.1 p ∈ Ioo (a - 1 / (n + 1)) (b + 1 / (n + 1)) ∧
        |z.1 p - z.2 q| < 1 / (n + 1)} := by ext z; simp [jointHit]
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p =>
    MeasurableSet.iUnion fun q => ?_
  exact ((measurable_pi_apply p |>.comp measurable_fst) measurableSet_Ioo).inter
    (measurableSet_lt
      (((measurable_pi_apply p).comp measurable_fst).sub
        ((measurable_pi_apply q).comp measurable_snd)).abs measurable_const)

lemma mem_jointHit_iff (x y : Seq) (a b : ℝ) :
    (x, y) ∈ jointHit a b ↔
      (closure (range x) ∩ closure (range y) ∩ Icc a b).Nonempty := by
  constructor
  · intro h
    choose p q hp hq using h
    have le1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := a - 1) (b := b + 1)).tendsto_subseq
      (x := fun n => x (p n)) fun n =>
        ⟨by linarith [(hp n).1, le1 n], by linarith [(hp n).2, le1 n]⟩
    have h0 : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hy : Tendsto (fun k => y (q (φ k))) atTop (𝓝 z) := by
      have hlo := hlim.sub h0
      have hhi := hlim.add h0
      simp only [sub_zero, add_zero] at hlo hhi
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      · intro k
        have hk := abs_lt.1 (hq (φ k))
        dsimp only [Function.comp_apply]
        linarith
      · intro k
        have hk := abs_lt.1 (hq (φ k))
        dsimp only [Function.comp_apply]
        linarith
    refine ⟨z, ⟨mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ⟨_, rfl⟩),
      mem_closure_of_tendsto hy (Eventually.of_forall fun k => ⟨_, rfl⟩)⟩, ?_, ?_⟩
    · have hh := (tendsto_const_nhds (x := a)).sub h0
      rw [sub_zero] at hh
      exact le_of_tendsto_of_tendsto' hh hlim fun k => (hp (φ k)).1.le
    · have hh := (tendsto_const_nhds (x := b)).add h0
      rw [add_zero] at hh
      exact le_of_tendsto_of_tendsto' hlim hh fun k => (hp (φ k)).2.le
  · rintro ⟨z, ⟨hx, hy⟩, ha, hb⟩ n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨_, hp, p, rfl⟩ := mem_closure_iff_nhds.1 hx _
      (Ioo_mem_nhds (by linarith : z - (1 / (n + 1)) / 3 < z)
        (by linarith : z < z + (1 / (n + 1)) / 3))
    obtain ⟨_, hq, q, rfl⟩ := mem_closure_iff_nhds.1 hy _
      (Ioo_mem_nhds (by linarith : z - (1 / (n + 1)) / 3 < z)
        (by linarith : z < z + (1 / (n + 1)) / 3))
    exact ⟨p, q, ⟨by linarith [hp.1], by linarith [hp.2]⟩,
      abs_lt.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩⟩

open MoT.Pf.S02_B3b MoT.Pf.S22_C2

def observations (c : ℝ) (x : ℝ≥0 → ℝ) : Seq := fun p => x (dd p / c.toNNReal)

lemma measurable_observations (c : ℝ) : Measurable (observations c) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma closure_observations {c : ℝ} (hc : 0 < c) {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    closure (range (observations c x)) = closure (range x) := by
  have hk : (0 : ℝ≥0) < c.toNNReal := Real.toNNReal_pos.2 hc
  have hr : ∀ v, ContinuousWithinAt (fun t => x (t / c.toNNReal)) (Ici v) v := by
    intro v
    exact (continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous (v / c.toNNReal))).comp
      (f := fun t => t / c.toNNReal) (by fun_prop)
      (fun w hw => div_le_div_of_nonneg_right (show v ≤ w from hw) zero_le)
  have hs : Function.Surjective (fun t : ℝ≥0 => t / c.toNNReal) :=
    fun t => ⟨t * c.toNNReal, mul_div_cancel_right₀ t hk.ne'⟩
  change closure (range fun p => x (dd p / c.toNNReal)) = _
  rw [← closure_dyadic hr]
  exact congrArg closure (hs.range_comp x)

def avoidsPositive : Set (Seq × Seq) :=
  ⋂ n : ℕ, ⋂ m : ℕ, (jointHit (1 / (n + 1)) (m + 1))ᶜ

lemma measurableSet_avoidsPositive : MeasurableSet avoidsPositive :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_jointHit _ _).compl

lemma mem_avoidsPositive_iff (x y : Seq) :
    (x, y) ∈ avoidsPositive ↔
      ∀ z ∈ closure (range x) ∩ closure (range y), z ≤ 0 := by
  simp only [avoidsPositive, mem_iInter, mem_compl_iff, mem_jointHit_iff]
  constructor
  · intro h z hz
    by_contra hn
    have hz0 : 0 < z := lt_of_not_ge hn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz0
    obtain ⟨m, hm⟩ := exists_nat_ge z
    exact h n m ⟨z, hz, hn.le, by linarith⟩
  · rintro h n m ⟨z, hz, hlo, hhi⟩
    have := h z hz
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith

#print axioms mem_jointHit_iff
#print axioms closure_observations

end CriticalFK.P32.RangeCoding
