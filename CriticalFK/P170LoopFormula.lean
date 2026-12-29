import CriticalFK.P170TwoPoint

/-! P170: one-point and two-point formulas for functionals of closed paths. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170
open CriticalFK.ST3

/-- The weighted time `∫_0^t Λ(ω)`. -/
def ar (Λ : ℂ → ℝ≥0∞) (p : ℝ≥0 × PathC) : ℝ≥0∞ := ∫⁻ s in Ioo (0 : ℝ) p.1, Λ (p.2 s.toNNReal)

theorem measurable_ar {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) : Measurable (ar Λ) := by
  have e : ar Λ = fun p => ∫⁻ s : ℝ, {q : (ℝ≥0 × PathC) × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator
      (fun q => Λ (q.1.2 q.2.toNNReal)) (p, s) := by
    funext p
    rw [ar, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    simp [indicator]
  rw [e]
  refine Measurable.lintegral_prod_right' (f := {q : (ℝ≥0 × PathC) × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator
      (fun q => Λ (q.1.2 q.2.toNNReal))) ?_
  refine Measurable.indicator (hΛ.comp (measurable_eval2.comp (by fun_prop :
    Measurable fun q : (ℝ≥0 × PathC) × ℝ => (q.1.2, q.2.toNNReal)))) ?_
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))

theorem ar_ps (Λ : ℂ → ℝ≥0∞) {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) {ω₁ ω₂ : PathC} (h : ω₁ b = ω₂ 0) :
    ar Λ (b + c, ps b ω₁ ω₂) = ar Λ (b, ω₁) + ar Λ (c, ω₂) := by
  have hb' : (0 : ℝ) < b := hb
  have hc' : (0 : ℝ) < c := hc
  have hu : Ioo (0 : ℝ) ((b + c : ℝ≥0) : ℝ) = Ioo 0 (b : ℝ) ∪ Ico (b : ℝ) (b + c) := by
    push_cast; exact (Ioo_union_Ico_eq_Ioo hb' (by linarith)).symm
  have hd : Disjoint (Ioo (0 : ℝ) b) (Ico (b : ℝ) (b + c)) :=
    disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_lt.2 h2.1)
  rw [ar, hu, lintegral_union measurableSet_Ico hd]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have : s.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.2 hs.2.le
    simp only [ps_left this]
  · rw [ar, setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume)).symm, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_add_left_eq_self _ (b : ℝ)]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo (0 : ℝ) c
    · have h1 : (b : ℝ) + s ∈ Ioo (b : ℝ) (b + c) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [indicator_of_mem hs, indicator_of_mem h1]
      have e : ((b : ℝ) + s).toNNReal = b + s.toNNReal := by
        rw [Real.toNNReal_add b.coe_nonneg hs.1.le, Real.toNNReal_coe]
      rw [e, ps_right h]
    · have h1 : (b : ℝ) + s ∉ Ioo (b : ℝ) (b + c) := fun h1 => hs ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [indicator_of_notMem hs, indicator_of_notMem h1]

theorem rootless_ar (Λ : ℂ → ℝ≥0∞) : Rootless (ar Λ) := fun _ _ hb hc _ _ h1 h2 _ _ => by
  rw [ar_ps Λ hb hc h1, ar_ps Λ hc hb h2, add_comm]

theorem rootless_lp (F : Loop → ℝ≥0∞) : Rootless fun p => F (lp p) := fun _ _ hb hc _ _ h1 h2 _ _ =>
  congrArg F (lp_rotate hb hc h1 h2)

/-- The integral over loops which are rooted with respect to Lebesgue measure. -/
def rooted (Θ : ℝ≥0 × PathC → ℝ≥0∞) (t : ℝ≥0) (z : ℂ) : ℝ≥0∞ := gd t 0 * ∫⁻ w, Θ (t, br z z t w) ∂wienerC

variable {α : Type*} [MeasurableSpace α]

theorem measurable_rooted {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {t : α → ℝ≥0} {z : α → ℂ}
    (ht : Measurable t) (hz : Measurable z) : Measurable fun a => rooted Θ (t a) (z a) := by
  have t1 : Measurable fun q : α × PathC => t q.1 := ht.comp measurable_fst
  have z1 : Measurable fun q : α × PathC => z q.1 := hz.comp measurable_fst
  have m1 := hΘ.comp (t1.prodMk (measurable_br z1 z1 t1 measurable_snd))
  exact (measurable_gdf ht measurable_const).mul (m1.lintegral_prod_right' (ν := wienerC))

theorem measurable_point {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) (T : ℝ≥0)
    {z : α → ℂ} {w : α → PathC} {s : α → ℝ≥0} (hz : Measurable z) (hw : Measurable w) (hs : Measurable s) :
    Measurable fun a => Λ (br (z a) (z a) T (w a) (s a)) * Θ (T, br (z a) (z a) T (w a)) := by
  have mb := measurable_br hz hz (measurable_const (a := T)) hw
  exact (hΛ.comp (measurable_eval2.comp (mb.prodMk hs))).mul (hΘ.comp (measurable_const.prodMk mb))

theorem time_split {t b : ℝ} (hb : b ∈ Ioo 0 t) : b.toNNReal + (t - b).toNNReal = t.toNNReal := by
  rw [← Real.toNNReal_add hb.1.le (sub_nonneg.2 hb.2.le)]; congr 1; ring

theorem swap_const {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure β} {ν : Measure γ} [SFinite μ]
    [SFinite ν] {K : β × γ → ℝ≥0∞} (hK : Measurable K) (k : ℝ≥0∞) :
    k * ∫⁻ w, ∫⁻ b, K (b, w) ∂μ ∂ν = ∫⁻ b, k * ∫⁻ w, K (b, w) ∂ν ∂μ := by
  rw [lintegral_const_mul k (hK.lintegral_prod_right' (ν := ν))]
  congr 1
  exact (lintegral_lintegral_swap (f := fun b w => K (b, w)) hK.aemeasurable).symm

theorem ar_mul {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) {t : ℝ} (ht : 0 < t) (ω : PathC) (k : ℝ≥0∞) :
    ar Λ (t.toNNReal, ω) * k = ∫⁻ b in Ioo 0 t, Λ (ω b.toNNReal) * k := by
  have m2 : Measurable fun b : ℝ => Λ (ω b.toNNReal) :=
    hΛ.comp (ω.continuous.measurable.comp measurable_real_toNNReal)
  rw [lintegral_mul_const k m2, ar, Real.coe_toNNReal t ht.le]

/-- The rooted integral with the density at the time `b`. -/
def rootedAt (Λ : ℂ → ℝ≥0∞) (Θ : ℝ≥0 × PathC → ℝ≥0∞) (T b : ℝ≥0) (z : ℂ) : ℝ≥0∞ :=
  gd T 0 * ∫⁻ w, Λ (br z z T w b) * Θ (T, br z z T w) ∂wienerC

theorem measurable_rootedAt {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) (T : ℝ≥0) :
    Measurable fun q : ℂ × ℝ => rootedAt Λ Θ T q.2.toNNReal q.1 := by
  have p1 : Measurable fun q : (ℂ × ℝ) × PathC => q.1 := measurable_fst
  have m1 := measurable_point hΘ hΛ T (measurable_fst.comp p1) measurable_snd
    (measurable_real_toNNReal.comp (measurable_snd.comp p1))
  exact (m1.lintegral_prod_right' (ν := wienerC)).const_mul _

/-- The weighted time inside, written as an integral over the cut. -/
theorem rooted_ar {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) {t : ℝ}
    (ht : 0 < t) (z : ℂ) : rooted (fun p => ar Λ p * Θ p) t.toNNReal z =
      ∫⁻ b in Ioo 0 t, rootedAt Λ Θ t.toNNReal b.toNNReal z := by
  have m1 : Measurable fun q : ℝ × PathC => Λ (br z z t.toNNReal q.2 q.1.toNNReal) * Θ (t.toNNReal, br z z t.toNNReal q.2) :=
    measurable_point hΘ hΛ t.toNNReal measurable_const measurable_snd (measurable_real_toNNReal.comp measurable_fst)
  have h := swap_const (μ := volume.restrict (Ioo 0 t)) (ν := wienerC) m1 (gd t.toNNReal 0)
  refine Eq.trans ?_ h
  rw [rooted]
  congr 1
  exact lintegral_congr fun w => ar_mul hΛ ht (br z z t.toNNReal w) _

/-- **The one-point formula.** -/
theorem one_point {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) (hr : Rootless Θ) {Λ : ℂ → ℝ≥0∞}
    (hΛ : Measurable Λ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (1 / t) * ∫⁻ z, rooted (fun p => ar Λ p * Θ p) t.toNNReal z =
      ∫⁻ z, Λ z * rooted Θ t.toNNReal z := by
  have m0 := measurable_rootedAt hΘ hΛ t.toNNReal
  simp only [rooted_ar hΘ hΛ ht]
  rw [lintegral_lintegral_swap (f := fun z b => rootedAt Λ Θ t.toNNReal (Real.toNNReal b) z) m0.aemeasurable]
  have h1 (b : ℝ) (hb : b ∈ Ioo 0 t) : ∫⁻ z, rootedAt Λ Θ t.toNNReal b.toNNReal z = ∫⁻ z, Λ z * rooted Θ t.toNNReal z := by
    have h := root_move hΘ hr hΛ (Real.toNNReal_pos.2 hb.1) (Real.toNNReal_pos.2 (sub_pos.2 hb.2))
    rw [← NNReal.coe_add, time_split hb] at h
    exact h
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, sub_zero, mul_comm, mul_assoc, ← ENNReal.ofReal_mul ht.le,
    mul_one_div_cancel ht.ne', ENNReal.ofReal_one, mul_one]

/-- The integral over pairs of points. -/
def pairSum (Λ : ℂ → ℝ≥0∞) (Θ : ℝ≥0 × PathC → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, Λ z * ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), ∫⁻ u, Λ u * pairIntT Θ b.toNNReal c.toNNReal z u

theorem rootedAt_eq {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) {t b : ℝ}
    (hb : b ∈ Ioo 0 t) (z : ℂ) : rootedAt Λ Θ t.toNNReal b.toNNReal z =
      ∫⁻ u, Λ u * pairIntT Θ b.toNNReal (t - b).toNNReal z u := by
  have h := root_cut hΘ hΛ (Real.toNNReal_pos.2 hb.1) (Real.toNNReal_pos.2 (sub_pos.2 hb.2)) z
  rw [← NNReal.coe_add, time_split hb] at h
  exact h

/-- The integral over the time of the loop and over the time of the cut. -/
theorem time_cut {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) (z : ℂ) :
    ∫⁻ t in Ioi (0 : ℝ), rooted (fun p => ar Λ p * Θ p) t.toNNReal z =
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), ∫⁻ u, Λ u * pairIntT Θ b.toNNReal c.toNNReal z u := by
  have mp : Measurable fun q : (ℝ × ℝ) × ℂ => Λ q.2 * pairIntT Θ q.1.1.toNNReal q.1.2.toNNReal z q.2 :=
    (hΛ.comp measurable_snd).mul (measurable_pairIntT hΘ (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst))
      (measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)) measurable_const measurable_snd)
  rw [← lint_times (h := fun q => ∫⁻ u, Λ u * pairIntT Θ q.1.toNNReal q.2.toNNReal z u)
    (mp.lintegral_prod_right' (ν := volume))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact (rooted_ar hΘ hΛ ht z).trans (setLIntegral_congr_fun measurableSet_Ioo fun b hb => rootedAt_eq hΘ hΛ hb z)

/-- **The two-point formula.** -/
theorem two_point {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) (hr : Rootless Θ) {Λ : ℂ → ℝ≥0∞}
    (hΛ : Measurable Λ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / t) *
      ∫⁻ z, rooted (fun p => ar Λ p * (ar Λ p * Θ p)) t.toNNReal z = pairSum Λ Θ := by
  have hΘ' : Measurable fun p => ar Λ p * Θ p := (measurable_ar hΛ).mul hΘ
  have hr' : Rootless fun p => ar Λ p * Θ p := fun b c hb hc ω₁ ω₂ h1 h2 h3 h4 => by
    beta_reduce
    rw [hr b c hb hc ω₁ ω₂ h1 h2 h3 h4, rootless_ar Λ b c hb hc ω₁ ω₂ h1 h2 h3 h4]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => one_point hΘ' hr' hΛ ht]
  have m1 : Measurable fun q : ℝ × ℂ => Λ q.2 * rooted (fun p => ar Λ p * Θ p) q.1.toNNReal q.2 :=
    (hΛ.comp measurable_snd).mul (measurable_rooted hΘ' (measurable_real_toNNReal.comp measurable_fst) measurable_snd)
  rw [lintegral_lintegral_swap (f := fun t z => Λ z * rooted (fun p => ar Λ p * Θ p) (Real.toNNReal t) z) m1.aemeasurable]
  refine lintegral_congr fun z => ?_
  have m2 : Measurable fun t : ℝ => rooted (fun p => ar Λ p * Θ p) t.toNNReal z :=
    measurable_rooted hΘ' measurable_real_toNNReal measurable_const
  exact (lintegral_const_mul (Λ z) m2).trans (congrArg (Λ z * ·) (time_cut hΘ hΛ z))

end CriticalFK.P170
