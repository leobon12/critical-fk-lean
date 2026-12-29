import CriticalFK.P143Walk

/-! # P143, part 7. Staying above `-3` on a grid, with a prescribed end interval -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {δ : ℝ≥0}

/-- Above `-3` at the first `i` grid times. -/
def low (δ : ℝ≥0) (i : ℕ) : Set SP := {w | ∀ j ≤ i, -3 ≤ w.val (pt δ j)}

lemma past_low (hμ : IsC μ) (i : ℕ) : MeasurableSet[past μ (pt δ i)] (low δ i) :=
  past_forall i fun _ hj => (past_eval hμ (pt_mono δ hj)) measurableSet_Ici

lemma measurable_low (hμ : IsC μ) (i : ℕ) : MeasurableSet (low δ i) :=
  (past μ).le _ _ (past_low hμ i)

/-- The probability of a jump over 3 in one step. -/
def upP (μ : Measure SP) (δ : ℝ≥0) : ℝ≥0∞ := μ {w | 3 ≤ w.val (pt δ 1)}

lemma upP_pos (hμ : IsC μ) (hδ : 0 < δ) : 0 < upP μ δ := by
  have h1 : (0 : ℝ≥0) < pt δ 1 := by simpa [pt] using hδ
  have h := (hμ.law (pt δ 1)).measure_eq (measurableSet_Ici (a := (3 : ℝ)))
  have h2 : upP μ δ = (cauchyMeasure 0 (cauchyTimeScale (pt δ 1))) (Ici 3) := h
  rw [h2]
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (3 : ℝ) 4 ⊆ Ici 3 from fun y hy => hy.1.le))
  let c := 1 / (2 * ((4 : ℝ) ^ 2 + (Real.pi / 2 * (pt δ 1 : ℝ)) ^ 2)) * (pt δ 1 : ℝ)
  have hp : (0 : ℝ) < pt δ 1 := h1
  have hc : 0 < c := by positivity
  refine lt_of_lt_of_le ?_ (SmallBall.interval_lower h1 hc.le (by norm_num) fun u hu => ?_)
  · rw [ENNReal.ofReal_pos]; norm_num; exact hc
  · rw [cauchy_density, div_eq_mul_one_div, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply one_div_le_one_div_of_le
    · have : 0 < u := by linarith [hu.1]
      positivity
    · have : u ^ 2 ≤ 4 ^ 2 := by nlinarith [hu.1, hu.2]
      linarith

lemma low_bound (hμ : IsC μ) (hδ : 0 < δ) (i : ℕ) : upP μ δ * μ (low δ i) ≤ stayP μ (i + 1) := by
  have h := past_future hμ (d := pt δ 1) (E := {w | 3 ≤ w.val (pt δ 1)})
    (past_eval hμ le_rfl measurableSet_Ici) (measurable_low (δ := δ) hμ i)
  rw [upP, ← h, ← stay_scale hμ hδ]
  apply measure_mono_ae
  filter_upwards [hμ.levy.zero] with w h0
  rintro ⟨h1, h2⟩ j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pt_zero, h0]
  · have h3 := h2 (j - 1) (by omega)
    simp only [shift_val, ← pt_add, show 1 + (j - 1) = j by omega] at h3
    have h1' : 3 ≤ w.val (pt δ 1) := h1
    linarith

/-- Convolution bound: an independent increment smooths the end value. -/
lemma smooth_bound (hμ : IsC μ) {d t : ℝ≥0} {E : Set SP} (hE : MeasurableSet[past μ d] E)
    {I : Set ℝ} (hI : MeasurableSet I) {c : ℝ≥0∞} (hc : ∀ y : ℝ, μ {w | y + w.val t ∈ I} ≤ c) :
    μ (E ∩ {w | w.val (d + t) ∈ I}) ≤ μ E * c := by
  have := hμ.prob
  let f : SP → Prop × ℝ := fun w => (w ∈ E, w.val d)
  have hf : Measurable[past μ d] f := by
    refine Measurable.prodMk ?_ (past_eval hμ le_rfl)
    exact measurable_to_prop (by simpa [preimage] using hE)
  have hf' : Measurable f := hf.mono ((past μ).le d) le_rfl
  have hi := indep_past_shift hμ hf (measurable_eval t)
  have hg : Measurable (fun w : SP => (shift d w).val t) := (measurable_eval t).comp (measurable_shift d)
  have hl := (indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg.aemeasurable).1 hi
  let T : Set ((Prop × ℝ) × ℝ) := {p | p.1.1 ∧ p.1.2 + p.2 ∈ I}
  have hT : MeasurableSet T := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_setOf.2 (measurable_fst.comp measurable_fst)
    · exact ((measurable_snd.comp measurable_fst).add measurable_snd) hI
  have e : E ∩ {w | w.val (d + t) ∈ I} = (fun w => (f w, (shift d w).val t)) ⁻¹' T := by
    ext w
    simp [T, f]
  have h2 : (μ.map fun w => (shift d w).val t) = μ.map fun w => w.val t := by
    rw [← (shift_preserving hμ d).map_eq, Measure.map_map (measurable_eval t) (measurable_shift d),
      (shift_preserving hμ d).map_eq]
    rfl
  rw [e, ← Measure.map_apply (hf'.prodMk hg) hT, hl, h2, Measure.prod_apply hT]
  calc _ ≤ ∫⁻ p, ({p : Prop × ℝ | p.1}).indicator (fun _ => c) p ∂(μ.map f) := by
        apply lintegral_mono
        rintro ⟨q, y⟩
        beta_reduce
        by_cases hq : q
        · rw [indicator_of_mem (show (q, y) ∈ {p : Prop × ℝ | p.1} from hq)]
          have : Prod.mk (q, y) ⁻¹' T = {z | y + z ∈ I} := by ext z; simp [T, hq]
          rw [this, Measure.map_apply (measurable_eval t)
            (show MeasurableSet {z | y + z ∈ I} from (measurable_const_add y) hI)]
          exact hc y
        · have : Prod.mk (q, y) ⁻¹' T = ∅ := by ext z; simp [T, hq]
          rw [this]; simp
    _ = c * μ E := by
        have hS : MeasurableSet {p : Prop × ℝ | p.1} :=
          measurableSet_setOf.2 measurable_fst
        rw [lintegral_indicator hS, setLIntegral_const, Measure.map_apply hf' hS]
        rfl
    _ = _ := mul_comm _ _

/-- The transition density is at most `1 / t`. -/
lemma window_bound (hμ : IsC μ) {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    μ {w | y + w.val t ∈ Ioo a b} ≤ ENNReal.ofReal ((b - a) / t) := by
  have h := (hμ.law t).measure_eq (measurableSet_Ioo (a := a - y) (b := b - y))
  have e : {w : SP | y + w.val t ∈ Ioo a b} = {w | w.val t ∈ Ioo (a - y) (b - y)} := by
    ext w
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e]
  refine (le_of_eq h).trans ?_
  have ht' : (0 : ℝ) < t := ht
  have h2 := SmallBall.interval_upper ht (a := a - y) (b := b - y) (c := 1 / t) (by positivity)
    (by linarith) fun u _ => by
      rw [cauchy_density, div_le_div_iff₀ (by positivity) ht']
      nlinarith [sq_nonneg u, Real.pi_gt_three, mul_pos ht' ht',
        mul_nonneg (mul_pos ht' ht').le (show 0 ≤ Real.pi ^ 2 - 9 by nlinarith [Real.pi_gt_three])]
  rwa [show b - y - (a - y) = b - a by ring, mul_one_div] at h2

end CriticalFK.P143
