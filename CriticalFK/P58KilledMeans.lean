import CriticalFK.P58KilledKernel
import CriticalFK.P58Remainder

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

def fieldKilled (bad : Bool) (b a n γ T : ℝ) (q : ℝ → ℝ)
    {U : Window} (h : Fld U) (x : ℂ) : ℝ :=
  if aliveEvent b a T h x ∧ (bad = true → ¬goodEvent b n T h x) then
    exponential γ T h x * q (deficit b h x T) else 0

lemma fieldKilled_raw {U : Window} {b a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (γ : ℝ) (q : ℝ → ℝ) (h : Fld U) (x : ℂ)
    (hp : ∀ t : ℝ≥0, circlePath x a h t = circle h x (a + t) - circle h x a) :
    fieldKilled bad b a n γ T q h x =
      killedRaw bad b a n γ T q (circle h x a, circlePath x a h) := by
  have he (s : ℝ) (hs : a ≤ s) :
      brownRho 2 a (b + 2 * a - circle h x a) (circlePath x a h) s = deficit b h x s := by
    rw [brownRho, hp, Real.coe_toNNReal _ (sub_nonneg.mpr hs)]
    have ht : a + (s - a) = s := by ring
    rw [ht]
    unfold deficit
    ring
  have hE : circlePath x a h ∈ killedEvent bad 2 a n T (b + 2 * a - circle h x a) ↔
      aliveEvent b a T h x ∧ (bad = true → ¬goodEvent b n T h x) := by
    have hA : circlePath x a h ∈ brownAlive 2 a T (b + 2 * a - circle h x a) ↔
        aliveEvent b a T h x := forall₂_congr fun s hs => by rw [he s hs.1]
    cases bad
    · simpa [killedEvent] using hA
    · simp only [killedEvent, Bool.true_eq, ite_true, brownBad, mem_inter_iff,
        mem_setOf_eq, true_implies]
      refine and_congr hA ?_
      simp only [goodEvent, not_forall, not_le, exists_prop]
      exact exists_congr fun s => and_congr_right fun hs => by rw [he s (han.trans hs.1)]
  have ht : circle h x a + circlePath x a h (T - a).toNNReal = circle h x T := by
    rw [hp, Real.coe_toNNReal _ (sub_nonneg.mpr haT)]
    have h : a + (T - a) = T := by ring
    rw [h]
    ring
  simp only [fieldKilled, killedRaw, hE, ht, he T haT, exponential]

lemma fieldKilled_bounds {U : Window} {b a T δ L : ℝ}
    (hb : 0 ≤ b) (hT : 0 ≤ T) (haT : a ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) {q : ℝ → ℝ} (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    (bad : Bool) (n : ℝ) (h : Fld U) (x : ℂ) :
    0 ≤ fieldKilled bad b a n (2 - δ) T q h x ∧
      fieldKilled bad b a n (2 - δ) T q h x ≤ L * Real.exp (2 * b + 2 * T) := by
  unfold fieldKilled
  split_ifs with hh
  · have hR : 0 < deficit b h x T := hh.1 T ⟨haT, le_rfl⟩
    refine ⟨mul_nonneg (Real.exp_pos _).le (hq _ hR).1, ?_⟩
    have he := initial_factor_bound hb hT hδ hR.le
    calc
      _ ≤ exponential (2 - δ) T h x * (L * (1 + deficit b h x T)) :=
        mul_le_mul_of_nonneg_left (hq _ hR).2 (Real.exp_pos _).le
      _ = L * (exponential (2 - δ) T h x * (1 + deficit b h x T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hL
  · exact ⟨le_rfl, mul_nonneg hL (Real.exp_pos _).le⟩

lemma integrable_killedRaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {g : Ω → ℝ × MoT.HalfPath} (hg : AEMeasurable g P)
    {b a T δ L : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (haT : a ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) {q : ℝ → ℝ} (mq : Measurable q)
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R)) (bad : Bool) (n : ℝ) :
    Integrable (fun ω => killedRaw bad b a n (2 - δ) T q (g ω)) P := by
  apply (integrable_const (L * Real.exp (2 * b + 2 * T))).mono'
    ((measurable_killedRaw bad b a n (2 - δ) T mq).comp_aemeasurable hg).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (killedRaw_bounds hb hT haT hδ hL hq bad n _).1]
    exact (killedRaw_bounds hb hT haT hδ hL hq bad n _).2

lemma starting_future_law (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {x : ℂ} (hx : x ∈ K) :
    (S01.diskLaw z r).map (fun h => (circle h x a, circlePath x a h)) =
      ((S01.diskLaw z r).map (fun h => circle h x a)).prod brownLaw := by
  let := diskLaw_probability z r
  obtain ⟨hm, hl, hi, _⟩ := (hA z r K a ha a le_rfl).1 x hx
  have hi' : IndepFun (fun h : Fld (S01.diskWindow z r) => circle h x a)
      (circlePath x a) (S01.diskLaw z r) :=
    (hi.comp measurable_id (measurable_pi_apply (⟨a, le_rfl, le_rfl⟩ : Icc a a))).symm
  exact (hi'.map_prod_eq_prod_map_map (P57.measurable_circle x a).aemeasurable hm).trans
    (congrArg (fun ν => ((S01.diskLaw z r).map (fun h => circle h x a)).prod ν) hl)

lemma killedEvent_null {a T R : ℝ} (haT : a ≤ T) (hR : R ≤ 0)
    (bad : Bool) (δ n : ℝ) : brownLaw (killedEvent bad δ a n T R) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [MoT.S04L1.ae_wiener_zero] with w hw
  intro hh
  have h := killedEvent_alive bad δ a n T R hh a ⟨le_rfl, haT⟩
  simp only [brownRho, sub_self, mul_zero, add_zero, Real.toNNReal_zero, hw, sub_zero] at h
  exact (not_lt_of_ge hR) h

lemma killedRaw_mean_bound {b a n T δ A : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (haT : a ≤ T) (han : a ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A) (bad : Bool)
    {q : ℝ → ℝ} (mq : Measurable q)
    (hmean : ∀ R > 0, (∫ w in killedEvent bad δ a n T R,
      q (brownRho δ a R w T) ∂brownLaw) ≤ A * (1 + R)) (β : ℝ) :
    (∫ w, killedRaw bad b a n (2 - δ) T q (β, w) ∂brownLaw) ≤
      Real.exp (2 * b + 2 * a) * A := by
  rw [killedRaw_integral haT han bad b (2 - δ) β mq,
    show 2 - (2 - δ) = δ by ring]
  by_cases hR : 0 < b + 2 * a - β
  · calc
      _ ≤ Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) *
          (A * (1 + (b + 2 * a - β))) :=
        mul_le_mul_of_nonneg_left (hmean _ hR) (Real.exp_pos _).le
      _ = (Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) *
          (1 + (b + 2 * a - β))) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (initial_factor_bound hb ha hδ hR.le) hA
  · rw [Measure.restrict_eq_zero.mpr (killedEvent_null haT (le_of_not_gt hR) bad δ n),
      integral_zero_measure, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hA

lemma fieldKilled_mean_bound (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {b n T δ L A : ℝ} (hb : 0 ≤ b) (haT : a ≤ T) (han : a ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) (hA0 : 0 ≤ A)
    (bad : Bool) {q : ℝ → ℝ} (mq : Measurable q)
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    (hmean : ∀ R > 0, (∫ w in killedEvent bad δ a n T R,
      q (brownRho δ a R w T) ∂brownLaw) ≤ A * (1 + R))
    {x : ℂ} (hx : x ∈ K) :
    (∫ h, fieldKilled bad b a n (2 - δ) T q h x ∂S01.diskLaw z r) ≤
      Real.exp (2 * b + 2 * a) * A := by
  let := diskLaw_probability z r
  obtain ⟨hm, _, _, hp⟩ := (hA z r K a ha a le_rfl).1 x hx
  have mX : AEMeasurable (fun h : Fld (S01.diskWindow z r) => circle h x a) (S01.diskLaw z r) :=
    (P57.measurable_circle (U := S01.diskWindow z r) x a).aemeasurable
  have hT : 0 ≤ T := le_trans (by linarith [ha.2.2.2.1]) haT
  let P := ((S01.diskLaw z r).map (fun h => circle h x a)).prod brownLaw
  have hi : Integrable (killedRaw bad b a n (2 - δ) T q) P :=
    integrable_killedRaw P measurable_id.aemeasurable hb hT haT hδ hL mq hq bad n
  calc
    _ = ∫ h, killedRaw bad b a n (2 - δ) T q (circle h x a, circlePath x a h)
        ∂S01.diskLaw z r := integral_congr_ae (hp.mono fun h hh => fieldKilled_raw haT han bad _ q h x hh)
    _ = ∫ p, killedRaw bad b a n (2 - δ) T q p ∂P := by
      dsimp only [P]
      rw [← starting_future_law hA ha hx]
      exact (integral_map (mX.prodMk hm) (measurable_killedRaw bad b a n (2 - δ) T mq).aestronglyMeasurable).symm
    _ = ∫ β, (∫ w, killedRaw bad b a n (2 - δ) T q (β, w) ∂brownLaw)
        ∂(S01.diskLaw z r).map (fun h => circle h x a) := integral_prod _ hi
    _ ≤ ∫ _ : ℝ, Real.exp (2 * b + 2 * a) * A
        ∂(S01.diskLaw z r).map (fun h => circle h x a) :=
      integral_mono hi.integral_prod_left (integrable_const _) (fun β =>
        killedRaw_mean_bound hb (by linarith [ha.2.2.2.1]) haT han hδ hA0 bad mq hmean β)
    _ = _ := by simp

end CriticalFK.P58
