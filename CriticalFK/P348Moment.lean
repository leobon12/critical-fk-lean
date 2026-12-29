import CriticalFK.P348Noise
import CriticalFK.P348Mark

/-! P348: the size of the noise of one scale, its exponential moments, and the tilted law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CirclePatch

theorem exp_four {t x₁ x₂ x₃ x₄ : ℝ} (ht : 0 ≤ t) : Real.exp (t * (x₁ + x₂ + x₃ + x₄)) ≤
    Real.exp (4 * t * x₁) + Real.exp (4 * t * x₂) + Real.exp (4 * t * x₃) + Real.exp (4 * t * x₄) := by
  have key : ∀ y, x₁ ≤ y → x₂ ≤ y → x₃ ≤ y → x₄ ≤ y → Real.exp (t * (x₁ + x₂ + x₃ + x₄)) ≤ Real.exp (4 * t * y) := fun y h1 h2 h3 h4 =>
    Real.exp_le_exp.2 (by nlinarith)
  have p1 := Real.exp_pos (4 * t * x₁); have p2 := Real.exp_pos (4 * t * x₂)
  have p3 := Real.exp_pos (4 * t * x₃); have p4 := Real.exp_pos (4 * t * x₄)
  rcases le_total x₁ x₂ with a | a <;> rcases le_total x₃ x₄ with b | b
  · rcases le_total x₂ x₄ with c | c
    · linarith [key x₄ (a.trans c) c b le_rfl]
    · linarith [key x₂ a le_rfl (b.trans c) c]
  · rcases le_total x₂ x₃ with c | c
    · linarith [key x₃ (a.trans c) c le_rfl b]
    · linarith [key x₂ a le_rfl c (b.trans c)]
  · rcases le_total x₁ x₄ with c | c
    · linarith [key x₄ c (a.trans c) b le_rfl]
    · linarith [key x₁ le_rfl a (b.trans c) c]
  · rcases le_total x₁ x₃ with c | c
    · linarith [key x₃ c (a.trans c) le_rfl b]
    · linarith [key x₁ le_rfl a c (b.trans c)]

theorem exp_finset {ι : Type*} (s : Finset ι) {n : ℕ} (hs : s.card ≤ n) {t : ℝ} (ht : 0 ≤ t) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Real.exp (t * ∑ i ∈ s, x i) ≤ 1 + ∑ i ∈ s, Real.exp (t * n * x i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨j, hj, hm⟩ := s.exists_max_image x hne
  have h1 : ∑ i ∈ s, x i ≤ n * x j := by
    refine (Finset.sum_le_card_nsmul s x (x j) hm).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hs) (hx j)
  have h2 : Real.exp (t * n * x j) ≤ ∑ i ∈ s, Real.exp (t * n * x i) :=
    Finset.single_le_sum (f := fun i => Real.exp (t * n * x i)) (fun i _ => (Real.exp_pos _).le) hj
  have h3 : Real.exp (t * ∑ i ∈ s, x i) ≤ Real.exp (t * n * x j) :=
    Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 ht)
  linarith

theorem int_of_lint {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : 0 ≤ M) (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ M := by
  have h1 : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h1, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h

theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {g : X → Y} (hg : Measurable g)
    {f : Y → ℝ≥0∞} (hf : Measurable f) : (μ.withDensity fun x => f (g x)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs, setLIntegral_map hs hf hg]

/-- The seeds of all labels at one scale. -/
abbrev Seeds := ℤ → ℕ → ℝ
abbrev seedLaw : Measure Seeds := Measure.infinitePi fun _ : ℤ => slotLaw

namespace Env
variable (e : Env)

/-- Allowed places. -/
def Off (Vs : Finset ℂ) : Prop := Vs.card ≤ e.n₀ ∧ ∀ v ∈ Vs, ‖v‖ ≤ e.B

/-- The size of the noise. -/
def Nf (Vs : Finset ℂ) (p : Fld e.D × Fld e.D) : ℝ :=
  |e.a p.1| + 2 * e.T + 2 * e.Y p.1 + 2 * e.Y p.2 + ∑ v ∈ Vs, |quantumCircle p.1 v e.Ro|

theorem measurable_Nf (Vs : Finset ℂ) : Measurable (e.Nf Vs) := by
  unfold Nf
  refine ((((e.measurable_a.comp measurable_fst).abs.add_const _).add ((e.patch.mY.comp measurable_fst).const_mul 2)).add
    ((e.patch.mY.comp measurable_snd).const_mul 2)).add (Finset.measurable_sum _ fun v _ => ?_)
  exact ((P40.measurable_circle _ _ _).comp measurable_fst).abs

theorem off_mem {v : ℂ} (hv : ‖v‖ ≤ e.B) : (v, e.Ro) ∈ circleDomain e.D := ⟨e.hRo, fun y hy => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  refine e.mem_D.2 ?_
  have h2 : ‖y‖ ≤ ‖y - v‖ + ‖v‖ := by simpa using norm_add_le (y - v) v
  linarith [e.hBϱ]⟩

/-- The circles around the places see only the coarse part. -/
theorem circle_w {v : ℂ} (hv : ‖v‖ ≤ e.B) :
    ∀ᵐ h ∂S01.diskLaw 0 e.ϱ, quantumCircle (e.w h) v e.Ro = quantumCircle h v e.Ro := by
  let W : Window := ⟨Metric.ball 0 e.ϱ \ Metric.closedBall 0 (e.ϱ / e.m), Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩
  have hW : W ≤ e.D := fun y hy => hy.1
  have hd : Disjoint (points W) (Metric.closedBall 0 (1 / e.m * e.ϱ)) := by
    rw [show 1 / e.m * e.ϱ = e.ϱ / e.m by ring]; exact disjoint_left.2 fun y hy => hy.2
  filter_upwards [e.patch.out] with h hh
  have h1 := e.hBϱ; have h2 := e.hBm
  refine circle_out hW (e.off_mem hv) (η := min ((e.ϱ - (e.B + e.Ro)) / 2) ((e.Ro - (e.B + e.ϱ / e.m)) / 2))
    (lt_min (by linarith) (by linarith)) (fun y hy => ?_) (hh W hW hd)
  have h3 := hy.trans (min_le_left _ _)
  have h4 := hy.trans (min_le_right _ _)
  rw [abs_le, dist_eq_norm] at h3 h4
  have h5 : ‖y‖ ≤ ‖y - v‖ + ‖v‖ := by simpa using norm_add_le (y - v) v
  have h6 : ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le _ _
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]; linarith [h3.2]
  · rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith [h4.1]

/-- **Exponential moments**, uniform in the places. -/
theorem moment : ∃ M' : ℝ → ℝ, (∀ t, 0 ≤ M' t) ∧ ∀ t, 0 ≤ t → ∀ Vs, e.Off Vs →
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * e.Nf Vs (e.w p.1, e.w p.2))) ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) ≤
      ENNReal.ofReal (M' t) := by
  have hP := P53.disk_probability 0 e.hϱ
  let vm : ℝ≥0 := (Real.log e.ϱ - Real.log e.Ro).toNNReal
  let A : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (t * (2 * e.T))) *
    (2 * ENNReal.ofReal (Real.exp (e.T * (4 * t) ^ 2 / 2)) + e.M (4 * t * 2) + e.M (4 * t * 2) +
      (1 + e.n₀ * (2 * ENNReal.ofReal (Real.exp (vm * (4 * t * e.n₀) ^ 2 / 2)))))
  have hA : ∀ t, A t ≠ ⊤ := fun t => by
    have := e.hM (4 * t * 2)
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, this⟩, this⟩, ?_⟩)
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)⟩
  refine ⟨fun t => (A t).toReal, fun t => ENNReal.toReal_nonneg, fun t ht Vs hV => ?_⟩
  rw [ENNReal.ofReal_toReal (hA t)]
  have mq : ∀ v : ℂ, Measurable fun h : Fld e.D => quantumCircle h v e.Ro := fun v => P40.measurable_circle _ _ _
  have hpt : ∀ p : Fld e.D × Fld e.D, ENNReal.ofReal (Real.exp (t * e.Nf Vs (e.w p.1, e.w p.2))) ≤
      ENNReal.ofReal (Real.exp (t * (2 * e.T))) * (ENNReal.ofReal (Real.exp (4 * t * |e.a (e.w p.1)|)) +
        ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.1))) + ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.2))) +
        (1 + ∑ v ∈ Vs, ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |quantumCircle (e.w p.1) v e.Ro|)))) := fun p => by
    have e1 : t * e.Nf Vs (e.w p.1, e.w p.2) = t * (2 * e.T) + t * (|e.a (e.w p.1)| + 2 * e.Y (e.w p.1) + 2 * e.Y (e.w p.2) +
        ∑ v ∈ Vs, |quantumCircle (e.w p.1) v e.Ro|) := by unfold Nf; ring
    have h1 := exp_four (x₁ := |e.a (e.w p.1)|) (x₂ := 2 * e.Y (e.w p.1)) (x₃ := 2 * e.Y (e.w p.2))
      (x₄ := ∑ v ∈ Vs, |quantumCircle (e.w p.1) v e.Ro|) ht
    have h2 := exp_finset Vs hV.1 (t := 4 * t) (by positivity) (x := fun v => |quantumCircle (e.w p.1) v e.Ro|) fun v => abs_nonneg _
    rw [e1, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => (Real.exp_pos _).le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun v _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [← mul_assoc (4 * t) 2, ← mul_assoc (4 * t) 2]
    linarith
  refine (lintegral_mono hpt).trans ?_
  have m1 : Measurable fun p : Fld e.D × Fld e.D => ENNReal.ofReal (Real.exp (4 * t * |e.a (e.w p.1)|)) :=
    (((e.measurable_a.comp (e.patch.mw.comp measurable_fst)).abs.const_mul (4 * t)).exp).ennreal_ofReal
  have m2 : Measurable fun p : Fld e.D × Fld e.D => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.1))) :=
    (((e.patch.mY.comp (e.patch.mw.comp measurable_fst)).const_mul (4 * t * 2)).exp).ennreal_ofReal
  have m3 : Measurable fun p : Fld e.D × Fld e.D => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.2))) :=
    (((e.patch.mY.comp (e.patch.mw.comp measurable_snd)).const_mul (4 * t * 2)).exp).ennreal_ofReal
  have m4 : ∀ v ∈ Vs, Measurable fun p : Fld e.D × Fld e.D => ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |quantumCircle (e.w p.1) v e.Ro|)) :=
    fun v _ => ((((mq v).comp (e.patch.mw.comp measurable_fst)).abs.const_mul (4 * t * e.n₀)).exp).ennreal_ofReal
  have m5 : Measurable fun p : Fld e.D × Fld e.D => ∑ v ∈ Vs, ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |quantumCircle (e.w p.1) v e.Ro|)) :=
    Finset.measurable_sum _ m4
  let f1 : Fld e.D × Fld e.D → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (4 * t * |e.a (e.w p.1)|))
  let f2 : Fld e.D × Fld e.D → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.1)))
  let f3 : Fld e.D × Fld e.D → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w p.2)))
  let f4 : ℂ → Fld e.D × Fld e.D → ℝ≥0∞ := fun v p => ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |quantumCircle (e.w p.1) v e.Ro|))
  have hadd : ∫⁻ p, (f1 p + f2 p + f3 p + (1 + ∑ v ∈ Vs, f4 v p)) ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) =
      ∫⁻ p, f1 p ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) + ∫⁻ p, f2 p ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) +
        ∫⁻ p, f3 p ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) +
        (1 + ∑ v ∈ Vs, ∫⁻ p, f4 v p ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)) := by
    rw [lintegral_add_left (f := fun p => f1 p + f2 p + f3 p) ((m1.add m2).add m3), lintegral_add_left (f := fun p => f1 p + f2 p) (m1.add m2),
      lintegral_add_left (f := f1) m1, lintegral_add_left (f := fun _ => 1) measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ m4]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hadd.le _).trans ?_
  refine mul_le_mul_right (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (add_le_add le_rfl ?_)) _
  · have h1 := measurePreserving_fst (μ := S01.diskLaw 0 e.ϱ) (ν := S01.diskLaw 0 e.ϱ)
    have mm : Measurable fun h => ENNReal.ofReal (Real.exp (4 * t * |e.a (e.w h)|)) :=
      (((e.measurable_a.comp e.patch.mw).abs.const_mul (4 * t)).exp).ennreal_ofReal
    rw [h1.lintegral_comp mm]
    have mx : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (4 * t * |x|)) := by fun_prop
    have h2 := lintegral_map (μ := S01.diskLaw 0 e.ϱ) mx (e.measurable_a.comp e.patch.mw)
    rw [show Measure.map (e.a ∘ e.w) (S01.diskLaw 0 e.ϱ) = _ from e.law_a] at h2
    exact h2.symm.le.trans (gauss_abs _ _)
  · have h1 := measurePreserving_fst (μ := S01.diskLaw 0 e.ϱ) (ν := S01.diskLaw 0 e.ϱ)
    have mm : Measurable fun h => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w h))) :=
      ((e.patch.mY.comp e.patch.mw).const_mul (4 * t * 2)).exp.ennreal_ofReal
    exact (h1.lintegral_comp mm).le.trans (e.patch.mom _ (by positivity))
  · have h1 := measurePreserving_snd (μ := S01.diskLaw 0 e.ϱ) (ν := S01.diskLaw 0 e.ϱ)
    have mm : Measurable fun h => ENNReal.ofReal (Real.exp (4 * t * 2 * e.Y (e.w h))) :=
      ((e.patch.mY.comp e.patch.mw).const_mul (4 * t * 2)).exp.ennreal_ofReal
    exact (h1.lintegral_comp mm).le.trans (e.patch.mom _ (by positivity))
  · have h1 := measurePreserving_fst (μ := S01.diskLaw 0 e.ϱ) (ν := S01.diskLaw 0 e.ϱ)
    refine (Finset.sum_le_card_nsmul Vs _ (2 * ENNReal.ofReal (Real.exp (vm * (4 * t * e.n₀) ^ 2 / 2))) fun v hv => ?_).trans ?_
    · have hvB := hV.2 v hv
      have mm : Measurable fun h => ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |quantumCircle (e.w h) v e.Ro|)) :=
        (((mq v).comp e.patch.mw).abs.const_mul (4 * t * e.n₀)).exp.ennreal_ofReal
      refine (h1.lintegral_comp mm).le.trans ?_
      rw [lintegral_congr_ae ((e.circle_w hvB).mono fun h hh => by rw [hh])]
      have mx : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (4 * t * e.n₀ * |x|)) := by fun_prop
      have h2 := lintegral_map (μ := S01.diskLaw 0 e.ϱ) mx (mq v)
      rw [(circle_law e.hϱ (e.off_mem hvB)).2] at h2
      refine h2.symm.le.trans ((gauss_abs _ _).trans ?_)
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      have h3 : (cV e.ϱ v e.Ro).toNNReal ≤ vm := Real.toNNReal_le_toNNReal (cV_le e.hϱ (by linarith [e.hBϱ, e.hRo]))
      have h4 : ((cV e.ϱ v e.Ro).toNNReal : ℝ) ≤ vm := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (4 * t * (e.n₀ : ℝ)))
      linarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.2 hV.1) _

end Env
end CriticalFK.P348
