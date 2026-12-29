import CriticalFK.F04LevyTransfer
import CriticalFK.S22DefsShell
import MoT.S32L1BB

/-! Every Lévy process on `ℝ≥0` has a version with measurable coordinates, all
paths càdlàg and zero at zero. Suprema over `[0,t]` are suprema over a countable
set of times. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

/-- The dyadic time above `t`: `(⌊t 2^n⌋ + 1)/2^n`. -/
def up (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ + 1) / 2 ^ n

lemma lt_up (n : ℕ) (t : ℝ≥0) : t < up n t := by
  unfold up
  rw [lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma up_le (n : ℕ) (t : ℝ≥0) : up n t ≤ t + 1 / 2 ^ n := by
  unfold up
  rw [add_div]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

lemma tendsto_up (t : ℝ≥0) : Tendsto (fun n => up n t) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => t + 1 / 2 ^ n) ?_ (fun n => (lt_up n t).le) (fun n => up_le n t)
  have : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by
      rw [div_lt_one (by norm_num)]; norm_num)
  have h2 := this.const_add t
  simpa [div_pow] using h2

lemma tendsto_up_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    Tendsto (fun n => f (up n t)) atTop (𝓝 (f t)) := by
  have h : ContinuousWithinAt f (Ioi t) t := hf.isRightContinuous t
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_up t, Eventually.of_forall fun n => lt_up n t⟩)

/-- The dyadic times. -/
def dy : Set ℝ≥0 := ⋃ n : ℕ, range fun k : ℕ => (k : ℝ≥0) / 2 ^ n

lemma countable_dy : dy.Countable := countable_iUnion fun _ => countable_range _

lemma up_mem (n : ℕ) (t : ℝ≥0) : up n t ∈ dy :=
  mem_iUnion.2 ⟨n, ⌊t * 2 ^ n⌋₊ + 1, by simp [up]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem exists_regular {X : ℝ≥0 → Ω → ℝ} (hX : MoT.Lev.IsLevy X μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag fun t => Y t ω) ∧
      (∀ ω, Y 0 ω = 0) ∧ MoT.Lev.IsLevy Y μ ∧ ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  classical
  have hq : ∀ᵐ ω ∂μ, ∀ q ∈ dy, X q ω = (hX.meas q).mk (X q) ω :=
    (ae_ball_iff countable_dy).2 fun q _ => (hX.meas q).ae_eq_mk
  have hall := (hq.and hX.zero).and hX.cadlag
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hgood : ∀ ω ∉ N, ((∀ q ∈ dy, X q ω = (hX.meas q).mk (X q) ω) ∧ X 0 ω = 0) ∧
      IsCadlag (MoT.Lev.path X ω) := fun ω hω => by
    by_contra h; exact hω (hN h)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else X t ω
  have he : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [Y, hω]
  refine ⟨Y, fun t => ?_, fun ω => ?_, fun ω => ?_, F04.Transfer.levy_congr hX he, he⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ N then 0 else (hX.meas (up n t)).mk (X (up n t)) ω)
      (fun n => Measurable.ite hNm measurable_const (hX.meas _).measurable_mk) ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ N
    · simp [Y, hω]
    · simp only [Y, hω, if_false]
      refine (tendsto_up_right (hgood ω hω).2 t).congr fun n => ?_
      exact (hgood ω hω).1.1 _ (up_mem n t)
  · by_cases hω : ω ∈ N
    · simp only [Y, hω, if_true]; exact IsCadlag.const
    · simp only [Y, hω, if_false]; exact (hgood ω hω).2
  · by_cases hω : ω ∈ N
    · simp [Y, hω]
    · simp only [Y, hω, if_false]; exact (hgood ω hω).1.2

/-! ### Suprema along dyadic times -/

variable {x : ℝ≥0 → ℝ}

lemma bdd_above (hx : IsCadlag x) (t : ℝ≥0) : BddAbove (x '' Icc 0 t) := by
  have h : IsCadlag fun t => -x t := hx.continuous_comp continuous_neg
  obtain ⟨b, hb⟩ := MoT.S32L1B.bddBelow_cadlag h t
  refine ⟨-b, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have := hb ⟨s, hs, rfl⟩
  linarith

lemma le_sup (hx : IsCadlag x) {s t : ℝ≥0} (h : s ≤ t) : x s ≤ S22.pathSupremum x t :=
  le_csSup (bdd_above hx t) ⟨s, ⟨zero_le, h⟩, rfl⟩

lemma sup_le {t : ℝ≥0} {b : ℝ} (h : ∀ s ≤ t, x s ≤ b) : S22.pathSupremum x t ≤ b :=
  csSup_le ⟨x 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact h s hs.2)

lemma sup_mono (hx : IsCadlag x) {s t : ℝ≥0} (h : s ≤ t) :
    S22.pathSupremum x s ≤ S22.pathSupremum x t :=
  sup_le fun _ hr => le_sup hx (hr.trans h)

lemma sup_nonneg (hx : IsCadlag x) (h0 : x 0 = 0) (t : ℝ≥0) : 0 ≤ S22.pathSupremum x t :=
  h0 ▸ le_sup hx zero_le

/-- For a dyadic horizon the dyadic times suffice. -/
lemma sup_le_dyadic (hx : IsCadlag x) {q : ℝ≥0} (hq : q ∈ dy) {b : ℝ}
    (h : ∀ s ∈ dy, s ≤ q → x s ≤ b) : S22.pathSupremum x q ≤ b := by
  refine sup_le fun s hs => ?_
  rcases hs.eq_or_lt with rfl | hs
  · exact h _ hq le_rfl
  · refine le_of_tendsto (tendsto_up_right hx s) ?_
    filter_upwards [(tendsto_up s).eventually_lt_const hs] with n hn
    exact h _ (up_mem n s) hn.le

/-- The supremum is right continuous. -/
lemma tendsto_sup_up (hx : IsCadlag x) (t : ℝ≥0) :
    Tendsto (fun n => S22.pathSupremum x (up n t)) atTop (𝓝 (S22.pathSupremum x t)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 : ∀ᶠ s in 𝓝[>] t, x s < x t + ε / 2 :=
    (hx.isRightContinuous t).tendsto.eventually_lt_const (by linarith)
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_up t).eventually_lt_const hu)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := sup_mono hx (lt_up n t).le
  have h3 : S22.pathSupremum x (up n t) ≤ S22.pathSupremum x t + ε / 2 := by
    refine sup_le fun s hs => ?_
    rcases le_or_gt s t with h | h
    · linarith [le_sup hx h]
    · have := hu' ⟨h, hs.trans_lt (hN n hn.le)⟩
      have h4 : x s < x t + ε / 2 := this
      linarith [le_sup hx (le_refl t)]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

lemma measurable_sup {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Y t))
    (hc : ∀ ω, IsCadlag fun t => Y t ω) (t : ℝ≥0) :
    Measurable fun ω => S22.pathSupremum (fun s => Y s ω) t := by
  have hd (q : ℝ≥0) (hq : q ∈ dy) : Measurable fun ω => S22.pathSupremum (fun s => Y s ω) q := by
    refine measurable_of_Iic fun b => ?_
    have : (fun ω => S22.pathSupremum (fun s => Y s ω) q) ⁻¹' Iic b =
        ⋂ s ∈ dy, ⋂ (_ : s ≤ q), {ω | Y s ω ≤ b} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_iInter]
      exact ⟨fun h s _ hs => (le_sup (hc ω) hs).trans h, fun h => sup_le_dyadic (hc ω) hq h⟩
    rw [this]
    exact .biInter countable_dy fun s _ => .iInter fun _ =>
      measurableSet_le (hm s) measurable_const
  exact measurable_of_tendsto_metrizable (fun n => hd _ (up_mem n t))
    (tendsto_pi_nhds.2 fun ω => tendsto_sup_up (hc ω) t)

end CriticalFK.P34
