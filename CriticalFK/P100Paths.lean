import CriticalFK.P100CutLaw

/-! A measurable set of cut measures on which the length changes are right continuous. The
law of the paths alone (evaluations) does not show this property, so it is read from the
measures. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05 CriticalFK.P102

/-- Compensated sum at a dyadic threshold, read from the measure. -/
def partSum (γ : ℝ) (N : Measure Q) (i : Bool) (n : ℕ) (s : ℝ≥0) : ℝ :=
  (∫ a, qTerm i s n a ∂N) - (s : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * ((1 / 2 : ℝ) ^ n) ^ (1 - index γ))

theorem change_eq (γ : ℝ) (N : Measure Q) (i : Bool) (s : ℝ≥0) :
    change γ N i s = limUnder atTop fun n => partSum γ N i n s := rfl

theorem measurable_partSum (γ : ℝ) (i : Bool) (n : ℕ) (s : ℝ≥0) :
    Measurable fun N : Measure Q => partSum γ N i n s :=
  (measurable_integral_measure (measurable_qTerm i s n)).sub_const _

def rat (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem exists_rat {a b : ℝ≥0} (h : a < b) : ∃ q, a < rat q ∧ rat q < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  refine ⟨q, Real.lt_toNNReal_iff_coe_lt.2 h1, ?_⟩
  exact (Real.toNNReal_lt_iff_lt_coe (a.2.trans h1.le)).2 h2

theorem le_of_right_dense {g : ℝ≥0 → ℝ} {s : ℝ≥0} (hg : ContinuousWithinAt g (Ioi s) s) {c : ℝ}
    (h : ∀ q, g (rat q) ≤ c) : g s ≤ c := by
  by_contra hc
  have h1 : ∀ᶠ u in 𝓝[>] s, c < g u := hg.eventually_const_lt (not_le.1 hc)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  obtain ⟨q, q1, q2⟩ := exists_rat (mem_Ioi.1 hu)
  exact absurd (h q) (not_le.2 (hsub ⟨q1, q2⟩))

/-- Finite first moments of the large cuts, and uniform convergence of the sums at the
rational times up to `t`. -/
def RegSet (γ : ℝ) (t : ℝ≥0) : Set (Measure Q) :=
  {N | (∀ i : Bool, ∀ n : ℕ, ∫⁻ a, ‖qTerm i t n a‖ₑ ∂N < ⊤) ∧
    ∀ i : Bool, ∀ m : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ k ≥ n0, ∀ q : ℚ,
      |partSum γ N i n (min (rat q) t) - partSum γ N i k (min (rat q) t)| ≤ 1 / ((m : ℝ) + 1)}

theorem measurableSet_regSet (γ : ℝ) (t : ℝ≥0) : MeasurableSet (RegSet γ t) := by
  refine MeasurableSet.inter ?_ ?_
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun n => ?_)
    exact measurableSet_setOf.1 (measurableSet_lt
      (Measure.measurable_lintegral (measurable_qTerm i t n).enorm) measurable_const)
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun m =>
      Measurable.exists fun n0 => Measurable.forall fun n => Measurable.imp measurable_const
        (Measurable.forall fun k => Measurable.imp measurable_const (Measurable.forall fun q => ?_)))
    exact measurableSet_setOf.1 (measurableSet_le
      ((measurable_partSum γ i n _).sub (measurable_partSum γ i k _)).abs measurable_const)

theorem partSum_right {γ : ℝ} {t : ℝ≥0} {N : Measure Q} {i : Bool} {n : ℕ}
    (h : ∫⁻ a, ‖qTerm i t n a‖ₑ ∂N < ⊤) (s : ℝ≥0) :
    ContinuousWithinAt (fun u => partSum γ N i n (min u t)) (Ioi s) s := by
  have hi : Integrable (qTerm i t n) N := ⟨(measurable_qTerm i t n).aestronglyMeasurable, h⟩
  refine ContinuousWithinAt.sub ?_ ?_
  · refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖qTerm i t n a‖)
      (Eventually.of_forall fun u => (measurable_qTerm i _ n).aestronglyMeasurable)
      (Eventually.of_forall fun u => Eventually.of_forall fun a => ?_) hi.norm
      (Eventually.of_forall fun a => ?_)
    · by_cases ha : a ∈ qSet i (min u t) n
      · have ha' : a ∈ qSet i t n :=
          ⟨ha.1.trans (NNReal.coe_le_coe.2 (min_le_right u t)), ha.2⟩
        rw [qTerm, qTerm, indicator_of_mem ha, indicator_of_mem ha']
      · rw [qTerm, indicator_of_notMem ha, norm_zero]
        exact norm_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      by_cases hs : a.2.1 ≤ (min s t : ℝ≥0)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : a.2.1 ≤ (min u t : ℝ≥0) :=
          hs.trans (NNReal.coe_le_coe.2 (min_le_min_right t (le_of_lt hu)))
        simp only [qTerm, indicator, qSet, mem_ofPred_eq, hs, hu', true_and]
      · have key : ∀ᶠ u in 𝓝[>] s, ¬ a.2.1 ≤ (min u t : ℝ≥0) := by
          rcases le_or_gt a.2.1 (t : ℝ) with ht | ht
          · have hlt : (s : ℝ) < a.2.1 := by
              by_contra hc
              refine hs ?_
              rw [NNReal.coe_min]
              exact le_min (not_lt.1 hc) ht
            filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds
              (show s ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio a.2.1 from hlt))] with u hu hle
            rw [NNReal.coe_min] at hle
            exact absurd (hle.trans (min_le_left _ _)) (not_le.2 hu)
          · refine Eventually.of_forall fun u hle => ?_
            rw [NNReal.coe_min] at hle
            exact absurd (hle.trans (min_le_right _ _)) (not_le.2 ht)
        filter_upwards [key] with u hu
        simp only [qTerm, indicator, qSet, mem_ofPred_eq, hs, hu, false_and]
  · have : Continuous fun u : ℝ≥0 => ((min u t : ℝ≥0) : ℝ) *
        ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * ((1 / 2 : ℝ) ^ n) ^ (1 - index γ)) := by fun_prop
    exact this.continuousWithinAt

theorem change_uniform {γ : ℝ} {t : ℝ≥0} {N : Measure Q} (h : N ∈ RegSet γ t) (i : Bool) (m : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ s, |partSum γ N i n (min s t) - change γ N i (min s t)| ≤ 1 / ((m : ℝ) + 1) := by
  have all : ∀ m : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ k ≥ n0, ∀ s,
      |partSum γ N i n (min s t) - partSum γ N i k (min s t)| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨n0, h0⟩ := h.2 i m
    refine ⟨n0, fun n hn k hk s => ?_⟩
    exact le_of_right_dense
      (g := fun s => |partSum γ N i n (min s t) - partSum γ N i k (min s t)|)
      ((partSum_right (h.1 i n) s).sub (partSum_right (h.1 i k) s)).abs (h0 n hn k hk)
  have conv : ∀ s, Tendsto (fun n => partSum γ N i n (min s t)) atTop (𝓝 (change γ N i (min s t))) := by
    intro s
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    obtain ⟨n0, h0⟩ := all p
    exact ⟨n0, fun n hn k hk => (h0 n hn k hk s).trans_lt hp⟩
  obtain ⟨n0, h0⟩ := all m
  refine ⟨n0, fun n hn s => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (conv s)).abs) ?_
  filter_upwards [eventually_ge_atTop n0] with k hk using h0 n hn k hk s

theorem change_right {γ : ℝ} {t : ℝ≥0} {N : Measure Q} (h : N ∈ RegSet γ t) (i : Bool) (s : ℝ≥0) :
    ContinuousWithinAt (fun u => change γ N i (min u t)) (Ioi s) s := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
  obtain ⟨n0, h0⟩ := change_uniform h i m
  have h1 := Metric.tendsto_nhds.1 (partSum_right (γ := γ) (h.1 i n0) s) (ε / 3) (by linarith)
  filter_upwards [h1] with u hu
  have a := h0 n0 le_rfl u
  have b := h0 n0 le_rfl s
  rw [Real.dist_eq] at hu ⊢
  rw [abs_lt] at hu ⊢
  rw [abs_le] at a b
  constructor <;> linarith [hu.1, hu.2, a.1, a.2, b.1, b.2]

/-- The pair of changes, stopped at `t`, is right continuous. -/
theorem changes_right {γ : ℝ} {t : ℝ≥0} {N : Measure Q} (h : N ∈ RegSet γ t) (s : ℝ≥0) :
    ContinuousWithinAt (changes γ t N) (Ioi s) s :=
  (change_right h false s).prodMk (change_right h true s)

/-! ## Regular jump lists -/

theorem partSum_joint (γ : ℝ) {j : RawJumps × RawJumps} (h1 : Good j.1) (h2 : Good j.2)
    {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    partSum γ (joint t j) false n s = approx γ j.1 n s ∧
    partSum γ (joint t j) true n s = approx γ j.2 n s := by
  constructor
  · rw [partSum, integral_joint h1 h2 hst false n]; rfl
  · rw [partSum, integral_joint h1 h2 hst true n]; rfl

theorem joint_mem {γ : ℝ} (t : ℝ≥0) {j : RawJumps × RawJumps} (h1 : Regular γ j.1)
    (h2 : Regular γ j.2) : joint t j ∈ RegSet γ t := by
  refine ⟨fun i n => (integrable_joint h1.good h2.good t i n).2, fun i m => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
  have two : ∀ {l : RawJumps}, Regular γ l → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0, ∀ s : ℝ≥0, s ≤ t →
      |approx γ l n s - approx γ l k s| ≤ 1 / ((m : ℝ) + 1) := by
    intro l hl
    obtain ⟨n0, h0⟩ := eventually_atTop.1 (hl.unif T _ hε)
    refine ⟨n0, fun n hn k hk s hs => ?_⟩
    have hs' : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hs).trans hT
    have a := h0 n hn s hs'
    have b := h0 k hk s hs'
    rw [← Real.dist_eq]
    refine (dist_triangle_right _ _ (stableCoordinate γ l s)).trans ?_
    linarith
  cases i
  · obtain ⟨n0, h0⟩ := two h1
    refine ⟨n0, fun n hn k hk q => ?_⟩
    rw [(partSum_joint γ h1.good h2.good (min_le_right _ t) n).1,
      (partSum_joint γ h1.good h2.good (min_le_right _ t) k).1]
    exact h0 n hn k hk _ (min_le_right _ t)
  · obtain ⟨n0, h0⟩ := two h2
    refine ⟨n0, fun n hn k hk q => ?_⟩
    rw [(partSum_joint γ h1.good h2.good (min_le_right _ t) n).2,
      (partSum_joint γ h1.good h2.good (min_le_right _ t) k).2]
    exact h0 n hn k hk _ (min_le_right _ t)

end CriticalFK.P100
#print axioms CriticalFK.P100.joint_mem
