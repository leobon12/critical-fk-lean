import CriticalFK.P1840Sides
import CriticalFK.P1840Loops

/-! P1840. Sums over loops with converging chances; the history of a loop is Borel in coins and pool; means over links. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1840
open ST3 P1830 I01 P704

/-! Abstract sums: finite families of chances which converge to a law on a countable set. -/

theorem sum_limit {O : Type} {I : ℕ → Type} [∀ j, Fintype (I j)] {c u : ∀ j, I j → ℝ} {q J : O → ℝ} (hc : ∀ j i, 0 ≤ c j i)
    (hc1 : ∀ j, ∑ i, c j i = 1) (hu : ∀ j i, 0 ≤ u j i ∧ u j i ≤ 1) (hq : ∀ o, 0 ≤ q o) (hq1 : HasSum q 1) (hJ : ∀ o, 0 ≤ J o ∧ J o ≤ 1)
    (e : ∀ j, O → I j) (he : ∀ F : Finset O, ∀ᶠ j in atTop, InjOn (e j) F)
    (h1 : ∀ o, Tendsto (fun j => c j (e j o)) atTop (𝓝 (q o)))
    (h2 : ∀ o, 0 < q o → Tendsto (fun j => u j (e j o)) atTop (𝓝 (J o))) :
    Tendsto (fun j => ∑ i, c j i * u j i) atTop (𝓝 (∑' o, q o * J o)) := by
  have h3 (o) : Tendsto (fun j => c j (e j o) * u j (e j o)) atTop (𝓝 (q o * J o)) := by
    rcases (hq o).eq_or_lt with h | h
    · rw [← h, zero_mul]
      have := h1 o; rw [← h] at this
      exact squeeze_zero (fun j => mul_nonneg (hc _ _) (hu _ _).1) (fun j => mul_le_of_le_one_right (hc _ _) (hu _ _).2) this
    · exact (h1 o).mul (h2 o h)
  have hs : Summable fun o => q o * J o :=
    Summable.of_nonneg_of_le (fun o => mul_nonneg (hq o) (hJ o).1) (fun o => mul_le_of_le_one_right (hq o) (hJ o).2) hq1.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := (hq1.eventually (lt_mem_nhds (show 1 - ε / 4 < 1 by linarith))).exists
  have a1 := tendsto_finsetSum F fun o _ => h1 o
  have a2 := tendsto_finsetSum F fun o _ => h3 o
  have b1 : ∑ o ∈ F, q o * J o ≤ ∑' o, q o * J o := hs.sum_le_tsum F fun o _ => mul_nonneg (hq o) (hJ o).1
  have b2 : ∑' o, q o * J o - ∑ o ∈ F, q o * J o ≤ 1 - ∑ o ∈ F, q o := by
    rw [← hq1.tsum_eq, ← hs.sum_add_tsum_subtype_compl F, ← hq1.summable.sum_add_tsum_subtype_compl F, add_sub_cancel_left, add_sub_cancel_left]
    exact (hs.subtype _).tsum_le_tsum (fun o => mul_le_of_le_one_right (hq _) (hJ _).2) (hq1.summable.subtype _)
  filter_upwards [he F, a1.eventually (lt_mem_nhds hF), a2.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by linarith))] with j e1 e2 e3
  have c1 (g : I j → ℝ) : ∑ o ∈ F, g (e j o) = ∑ i ∈ F.image (e j), g i := (Finset.sum_image e1).symm
  have c2 : ∑ i ∈ F.image (e j), c j i * u j i ≤ ∑ i, c j i * u j i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc _ _) (hu _ _).1
  have c3 : ∑ i, c j i * u j i - ∑ i ∈ F.image (e j), c j i * u j i ≤ 1 - ∑ i ∈ F.image (e j), c j i := by
    rw [← hc1 j, ← Finset.sum_add_sum_compl (F.image (e j)) (c j), ← Finset.sum_add_sum_compl (F.image (e j)) fun i => c j i * u j i,
      add_sub_cancel_left, add_sub_cancel_left]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hc _ _) (hu _ _).2
  rw [c1 (c j)] at e2
  rw [c1 (fun i => c j i * u j i), Real.dist_eq, abs_lt] at e3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [e3.1, e3.2]

/-! Chances of the loops of one bare map. -/

theorem chance_nonneg (P : ℝ) (b : Bare) (i : Loops b) : 0 ≤ chanceAt P b i := ENNReal.toReal_nonneg

theorem mass_top (P : ℝ) (b : Bare) : massAt P b ≠ ⊤ := ENNReal.sum_ne_top.2 fun t _ => weight_top P b t

theorem chance_sum {P : ℝ} {b : Bare} (h : massAt P b ≠ 0) : ∑ i : Loops b, chanceAt P b i = 1 := by
  have h1 (i : Loops b) : (∑ t with loopThrough b t = i, weightAt P b t) / massAt P b ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun t _ => weight_top P b t) h
  unfold chanceAt
  rw [← ENNReal.toReal_sum fun i _ => h1 i]
  have h2 : ∑ i : Loops b, ∑ t with loopThrough b t = i, weightAt P b t = massAt P b := by
    convert Finset.sum_fiberwise Finset.univ (loopThrough b) (weightAt P b)
    rfl
  simp only [ENNReal.div_eq_inv_mul]
  rw [← Finset.mul_sum, h2, ENNReal.inv_mul_cancel h (mass_top P b), ENNReal.toReal_one]

theorem loops_nonempty {P : ℝ} {b : Bare} (h : massAt P b ≠ 0) : Nonempty (Loops b) := by
  obtain ⟨t, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨loopThrough b t⟩

/-! The history of a loop. -/

theorem loopHistory_eq (P : ℝ) (b : Bare) (i : Loops b) (σ : ℕ → Bool) (p : Pool) : loopHistory P b i σ p =
    (((areaAt b,(areaAt b).toFiniteMeasure.restrict (blueAt b i)),(ringAt b i,(signedAt b σ true,signedAt b σ false))),
      (pairAreaUnit P * (2 * (b.1 + 1) : ℝ),p)) := by
  have h1 : areaOf (ST4.pushedArea (ST1.representative b.2.1).1 b.2.2) = areaAt b := P1861.areaOf_eq _ _
  have h2 : simpleLoop (finiteTrace ((b.2,fun _ => 0) : FiniteSample b.1) i) = some (ringLoopAt b i) := P1861.simpleLoop_ring _ _ b.2.2 i
  unfold loopHistory
  simp only [h1, h2, Option.elim_some, ringLoopAt_val]

theorem signed_measurable (b : Bare) (s : Bool) : Measurable fun σ : ℕ → Bool => signedAt b σ s := by
  have e : (fun σ : ℕ → Bool => signedAt b σ s) =
      (fun p => P1861.withSign (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 p.2 s p.1) ∘
        fun σ : ℕ → Bool => (b.2.2,fun i : Loops b => σ (keyAt b i)) := funext fun σ => signedAt_eq b σ s
  have g : Measurable fun σ : ℕ → Bool => fun i : Loops b => σ (keyAt b i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  rw [e]
  exact (P1861.withSign_measurable _ _ s).comp (measurable_const.prodMk g)

theorem loopHistory_measurable (P : ℝ) (b : Bare) (i : Loops b) (w : ST1.Sphere) :
    Measurable fun p : (ℕ → Bool) × Pool => ((loopHistory P b i p.1 p.2,w) : P1831.History) := by
  simp only [loopHistory_eq]
  have a (s : Bool) : Measurable fun p : (ℕ → Bool) × Pool => signedAt b p.1 s := (signed_measurable b s).comp measurable_fst
  exact ((measurable_const.prodMk (measurable_const.prodMk ((a true).prodMk (a false)))).prodMk
    (measurable_const.prodMk measurable_snd)).prodMk measurable_const

section Mean
variable {G : P1831.History → ℝ} (hG : P1831.IsTest G)
include hG

theorem test_measurable (P : ℝ) (b : Bare) (i : Loops b) (w : ST1.Sphere) :
    Measurable fun p : (ℕ → Bool) × Pool => G (loopHistory P b i p.1 p.2,w) :=
  hG.1.measurable.comp (loopHistory_measurable P b i w)

theorem test_integrable (P : ℝ) (b : Bare) (i : Loops b) (w : ST1.Sphere) :
    Integrable (fun p : (ℕ → Bool) × Pool => G (loopHistory P b i p.1 p.2,w)) (coins.prod poolLaw) := by
  have := coins_probability
  have : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance
  exact Integrable.of_bound (test_measurable hG P b i w).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hG.2 _).1]; exact (hG.2 _).2)

end Mean

theorem linkMean_bounds (b : Bare) (i : Loops b) {f : ST1.Sphere → ℝ} (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    0 ≤ linkMean b i f ∧ linkMean b i f ≤ 1 := by
  unfold linkMean
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (hf _).1), ?_⟩
  rw [inv_mul_eq_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact (Finset.sum_le_card_nsmul _ _ 1 fun t _ => (hf _).2).trans_eq (by simp)

theorem linkMean_near (b : Bare) (i : Loops b) {f g : ST1.Sphere → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ w, |f w - g w| ≤ δ) :
    |linkMean b i f - linkMean b i g| ≤ δ := by
  unfold linkMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((linksOf b i).card : ℝ)⁻¹), inv_mul_eq_div]
  refine div_le_of_le_mul₀ (by positivity) hδ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun t _ => h _).trans_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

theorem linkMean_measurable {X : Type} [MeasurableSpace X] (b : Bare) (i : Loops b) {f : X → ST1.Sphere → ℝ}
    (hf : ∀ w, Measurable fun x => f x w) : Measurable fun x => linkMean b i (f x) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => hf _)

/-- A mean over links converges, when test and links do. -/
theorem linkMean_tendsto {b : ℕ → Bare} {e : ∀ j, Loops (b j)} {G : P1831.History → ℝ} (hG : Continuous G) {h : ℕ → P704.History}
    {h₀ : P704.History} (hh : Tendsto h atTop (𝓝 h₀)) {a : ℝ} (ha : Tendsto (fun j => linkMean (b j) (e j) fun w => G (h₀,w)) atTop (𝓝 a)) :
    Tendsto (fun j => linkMean (b j) (e j) fun w => G (h j,w)) atTop (𝓝 a) := by
  let C : C(P704.History, C(ST1.Sphere, ℝ)) := ContinuousMap.curry ⟨G,hG⟩
  have h1 : Tendsto (fun j => dist (C (h j)) (C h₀)) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 ((C.continuous.tendsto h₀).comp hh)
  have h2 : Tendsto (fun j => (linkMean (b j) (e j) fun w => G (h j,w)) - linkMean (b j) (e j) fun w => G (h₀,w)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) h1
    exact linkMean_near _ _ dist_nonneg fun w => ContinuousMap.dist_apply_le_dist (f := C (h j)) (g := C h₀) w
  simpa using h2.add ha

end CriticalFK.P1840
