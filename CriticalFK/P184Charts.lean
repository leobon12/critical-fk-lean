import CriticalFK.P184Quantile
import CriticalFK.S07DefsConvergence

/-! P184, part 5. Physical labels: a chart applied to the quantile of the length. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S04 CriticalFK.P91 CriticalFK.S07

/-- The level of the length `q` on one of the two orientations. -/
def lev (i : Bool) (q m : ℝ) : ℝ := if i then q / m else 1 - q / m

theorem label_lev (ν : Measure ℂ) (x : ℂ) (i : Bool) (q m : ℝ) :
    boundaryLabel ν x ((if i then q else -q) / m) = boundaryLabel ν x (lev i q m) := by
  cases i
  · have : (1 : ℝ) - q / m = -q / m + 1 := by ring
    simp only [lev, Bool.false_eq_true, ite_false, this]
    unfold boundaryLabel; rw [Int.fract_add_one]
  · rfl

/-- The physical label. -/
def phys (f : ℂ → ℂ) (ν : FiniteMeasure ℂ) (x : ℂ) (i : Bool) (q : ℝ) : ℂ :=
  f (boundaryLabel ν x (lev i q (tot ν)))

theorem circle_sub : boundaryCircle ⊆ Metric.closedBall 0 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]; exact (show ‖z‖ = 1 from hz).le

theorem label_mem (ν : Measure ℂ) {x : ℂ} (hx : x ∈ boundaryCircle) (t : ℝ) :
    boundaryLabel ν x t ∈ boundaryCircle := circleFrom_mem hx _

/-- Convergence of charted circles with their lengths and base points. -/
structure ChartConv (fn : ℕ → ℂ → ℂ) (νn : ℕ → FiniteMeasure ℂ) (xn : ℕ → ℂ)
    (f : ℂ → ℂ) (ν : FiniteMeasure ℂ) (x : ℂ) : Prop where
  unif : UniformClosed fn f
  cont : ∀ n, ContinuousOn (fn n) (Metric.closedBall 0 1)
  len : Tendsto νn atTop (𝓝 ν)
  base : Tendsto xn atTop (𝓝 x)
  offn : ∀ n, (νn n : Measure ℂ) boundaryCircleᶜ = 0
  off : (ν : Measure ℂ) boundaryCircleᶜ = 0
  basen : ∀ n, xn n ∈ boundaryCircle
  pos : 0 < tot ν

variable {fn : ℕ → ℂ → ℂ} {νn : ℕ → FiniteMeasure ℂ} {xn : ℕ → ℂ} {f : ℂ → ℂ}
  {ν : FiniteMeasure ℂ} {x : ℂ}

theorem ChartConv.base_mem (H : ChartConv fn νn xn f ν x) : x ∈ boundaryCircle :=
  (isClosed_eq continuous_norm continuous_const).mem_of_tendsto H.base (Eventually.of_forall H.basen)

theorem ChartConv.chart_cont (H : ChartConv fn νn xn f ν x) : ContinuousOn f (Metric.closedBall 0 1) := by
  refine TendstoUniformlyOn.continuousOn (F := fn) (p := atTop) ?_ (Frequently.of_forall H.cont)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [H.unif ε hε] with n hn z hz
  rw [dist_comm]; exact hn z hz

/-- Moving points in the closed disk. -/
theorem ChartConv.apply (H : ChartConv fn νn xn f ν x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {z : ℕ → ℂ} {y : ℂ} (hz : ∀ n, z n ∈ boundaryCircle) (hy : y ∈ boundaryCircle)
    (h : Tendsto z atTop (𝓝 y)) : Tendsto (fun n => fn (φ n) (z n)) atTop (𝓝 (f y)) := by
  have h1 : Tendsto (fun n => f (z n)) atTop (𝓝 (f y)) :=
    (H.chart_cont y (circle_sub hy)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h, Eventually.of_forall fun n => circle_sub (hz n)⟩)
  refine h1.congr_dist (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually (H.unif ε hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  exact hN n hn _ (circle_sub (hz n))

theorem lev_tendsto (H : ChartConv fn νn xn f ν x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (i : Bool)
    {q : ℝ} {qn : ℕ → ℝ} (hq : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => lev i (qn n) (tot (νn (φ n)))) atTop (𝓝 (lev i q (tot ν))) := by
  have h := hq.div ((tot_tendsto H.len).comp hφ) H.pos.ne'
  cases i
  · exact tendsto_const_nhds.sub h
  · exact h

theorem lev_mem {i : Bool} {q m : ℝ} (hq : q ∈ Ioo 0 m) : lev i q m ∈ Ioo (0 : ℝ) 1 := by
  have hm : 0 < m := hq.1.trans hq.2
  have h1 : 0 < q / m := div_pos hq.1 hm
  have h2 : q / m < 1 := (div_lt_one hm).2 hq.2
  cases i
  · exact ⟨by simp [lev, h2], by simp [lev, h1]⟩
  · exact ⟨h1, h2⟩

/-- The lengths at which the limiting label has a gap. -/
def gaps (ν : FiniteMeasure ℂ) (x : ℂ) (i : Bool) : Set ℝ :=
  {q | ∃ r : ℚ, arcF ν x r = lev i q (tot ν) * tot ν}

theorem gaps_countable (hν : 0 < tot ν) (i : Bool) : (gaps ν x i).Countable := by
  refine (countable_range fun r : ℚ => if i then arcF ν x r else tot ν - arcF ν x r).mono ?_
  rintro q ⟨r, hr⟩
  refine ⟨r, ?_⟩
  cases i
  · simp only [Bool.false_eq_true, ite_false, hr, lev]; field_simp; ring
  · simp only [ite_true, hr, lev]; field_simp

theorem phys_tendsto (H : ChartConv fn νn xn f ν x) (hat : ∀ z, (ν : Measure ℂ) {z} = 0) (i : Bool)
    {q : ℝ} (hq : q ∈ Ioo 0 (tot ν)) (hg : q ∉ gaps ν x i) {qn : ℕ → ℝ} (h : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => phys (fn n) (νn n) (xn n) i (qn n)) atTop (𝓝 (phys f ν x i q)) :=
  H.apply tendsto_id (fun n => label_mem _ (H.basen n) _) (label_mem _ H.base_mem _)
    (label_tendsto H.len H.base H.offn H.basen H.off H.base_mem hat (lev_mem hq)
      (fun r hr => hg ⟨r, hr⟩) (lev_tendsto H tendsto_id i h))

theorem phys_atom (H : ChartConv fn νn xn f ν x) (hat : ∃ z, (ν : Measure ℂ) {z} ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ Ioo t₁ t₂ ⊆ Ioo 0 1 ∧
      ∀ i q, lev i q (tot ν) ∈ Ioo t₁ t₂ → ∀ qn : ℕ → ℝ, Tendsto qn atTop (𝓝 q) →
        Tendsto (fun k => phys (fn (φ k)) (νn (φ k)) (xn (φ k)) i (qn k)) atTop (𝓝 y) := by
  obtain ⟨φ, hφ, y, t₁, t₂, h12, hsub, h⟩ :=
    atom_catches H.len H.base H.offn H.basen H.off H.base_mem hat
  have hy : y ∈ boundaryCircle := by
    obtain ⟨t, ht⟩ := exists_between h12
    exact (isClosed_eq continuous_norm continuous_const).mem_of_tendsto (h t ht (fun _ => t) tendsto_const_nhds)
      (Eventually.of_forall fun n => label_mem _ (H.basen _) _)
  exact ⟨φ, hφ, f y, t₁, t₂, h12, hsub, fun i q hq qn hqn =>
    H.apply hφ.tendsto_atTop (fun n => label_mem _ (H.basen _) _) hy
      (h _ hq _ (lev_tendsto H hφ.tendsto_atTop i hqn))⟩

/-- Lengths with a prescribed window of levels. -/
theorem exists_window {m t₁ t₂ : ℝ} (hm : 0 < m) (h : t₁ < t₂) (i : Bool) :
    ∃ q₁ q₂ : ℝ, q₁ < q₂ ∧ ∀ q, q ∈ Ioo q₁ q₂ ↔ lev i q m ∈ Ioo t₁ t₂ := by
  cases i
  · refine ⟨(1 - t₂) * m, (1 - t₁) * m, by nlinarith, fun q => ?_⟩
    simp only [lev, Bool.false_eq_true, ite_false, mem_Ioo]
    rw [lt_sub_comm, sub_lt_comm, div_lt_iff₀ hm, lt_div_iff₀ hm]; tauto
  · refine ⟨t₁ * m, t₂ * m, by nlinarith, fun q => ?_⟩
    simp only [lev, ite_true, mem_Ioo]
    rw [div_lt_iff₀ hm, lt_div_iff₀ hm]

/-- A chart which separates the labels has a length without atoms. -/
theorem no_atom_of_injOn (hf : ContinuousOn f (Metric.closedBall 0 1)) (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0)
    (hx : x ∈ boundaryCircle) (hν : 0 < tot ν) (i : Bool) (hinj : InjOn (phys f ν x i) (Ico 0 (tot ν))) :
    ∀ z, (ν : Measure ℂ) {z} = 0 := by
  by_contra hat
  push Not at hat
  have H : ChartConv (fun _ => f) (fun _ => ν) (fun _ => x) f ν x :=
    ⟨fun ε hε => Eventually.of_forall fun _ z _ => by simpa using hε, fun _ => hf, tendsto_const_nhds,
      tendsto_const_nhds, fun _ => h0, h0, fun _ => hx, hν⟩
  obtain ⟨φ, -, y, t₁, t₂, h12, hsub, h⟩ := phys_atom H hat
  obtain ⟨q₁, q₂, hq12, hq⟩ := exists_window hν h12 i
  have hval : ∀ q ∈ Ioo q₁ q₂, phys f ν x i q = y ∧ q ∈ Ico 0 (tot ν) := fun q h1 => by
    have h2 := (hq q).1 h1
    refine ⟨tendsto_nhds_unique tendsto_const_nhds (h i q h2 (fun _ => q) tendsto_const_nhds), ?_⟩
    have h3 := hsub h2
    cases i
    · simp only [lev, Bool.false_eq_true, ite_false, mem_Ioo, sub_pos, sub_lt_self_iff] at h3
      exact ⟨by have := (div_pos_iff_of_pos_right hν).1 h3.2; exact this.le, (div_lt_one hν).1 h3.1⟩
    · simp only [lev, ite_true, mem_Ioo] at h3
      exact ⟨by have := (div_pos_iff_of_pos_right hν).1 h3.1; exact this.le, (div_lt_one hν).1 h3.2⟩
  obtain ⟨p, hp1, hp2⟩ := exists_between hq12
  obtain ⟨r, hr1, hr2⟩ := exists_between hp2
  have h1 := hval p ⟨hp1, hp2⟩
  have h2 := hval r ⟨hp1.trans hr1, hr2⟩
  exact hr1.ne (hinj h1.2 h2.2 (h1.1.trans h2.1.symm))

end CriticalFK.P184
