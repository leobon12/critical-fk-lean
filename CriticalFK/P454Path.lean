import CriticalFK.P454Markov
import CriticalFK.P454Squeeze
import CriticalFK.S42Defs

/-! P454, step 16: the Cauchy path at the dyadic times of `[0,t]`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MoT
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 S42

lemma ev_meas (s : ℝ≥0) : Measurable fun w : SidePath => w.val s := (measurable_pi_apply s).comp measurable_subtype_coe

lemma psum_step {m : ℕ} (w : Fin m → ℝ) {j : ℕ} (hj : j < m) : psum w (j + 1) = psum w j + w ⟨j, hj⟩ := by
  unfold psum
  have : Finset.univ.filter (fun i : Fin m => i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin m => i.val < j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- The increments. -/
def inc (d : ℝ≥0) (m : ℕ) (w : SidePath) (i : Fin m) : ℝ := w.val ((i.val + 1 : ℕ) * d) - w.val ((i.val : ℕ) * d)

lemma psum_inc (d : ℝ≥0) (m : ℕ) (w : SidePath) {j : ℕ} (hj : j ≤ m) :
    psum (inc d m w) j = w.val ((j : ℕ) * d) - w.val 0 := by
  induction j with
  | zero => simp [psum]
  | succ j ih => rw [psum_step _ (by omega), ih (by omega), inc]; ring

variable {μ : Measure SidePath}

lemma inc_law (hμ : IsCauchySide μ) (d : ℝ≥0) (m : ℕ) :
    μ.map (inc d m) = Measure.pi fun _ : Fin m => stepd d := by
  have := hμ.prob
  have hi := hμ.levy.indep m (fun i => (i.val : ℝ≥0) * d) (fun i j hij => by
    have : (i.val : ℝ≥0) ≤ j.val := by exact_mod_cast hij
    dsimp only; gcongr)
  have e : (fun (i : Fin m) (w : SidePath) => w.val ((i.succ.val : ℝ≥0) * d) - w.val ((i.castSucc.val : ℝ≥0) * d)) =
      fun (i : Fin m) (w : SidePath) => inc d m w i := by
    funext i w; simp [inc]
  rw [e] at hi
  have hm (i : Fin m) : Measurable fun w : SidePath => inc d m w i := (ev_meas _).sub (ev_meas _)
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 hi
  change μ.map (fun w i => inc d m w i) = _
  rw [h1]
  congr 1
  funext i
  have h2 := (hμ.levy.stat ((i.val : ℝ≥0) * d) ((i.val + 1 : ℕ) * d) (by gcongr; simp)).map_eq
  have h3 : ((i.val + 1 : ℕ) : ℝ≥0) * d - (i.val : ℝ≥0) * d = d := by
    rw [← tsub_mul]; push_cast; rw [add_tsub_cancel_left, one_mul]
  rw [h3, (hμ.law d).map_eq, ← stepd_eq] at h2
  exact h2

/-- Dyadic times of `[0,t]`: the path stays at or above zero from the start `z`. -/
def ok (t : ℝ≥0) (k : ℕ) (w : SidePath) (z : ℝ) : Prop := ∀ j ≤ 2 ^ k, 0 ≤ z + w.val ((j : ℕ) * (t / 2 ^ k))
def okAll (t : ℝ≥0) (w : SidePath) (z : ℝ) : Prop := ∀ k, ok t k w z

lemma dy (t : ℝ≥0) (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0) * (t / 2 ^ k) = t := by push_cast; field_simp

lemma ok_anti {t : ℝ≥0} {k k' : ℕ} (h : k ≤ k') {w : SidePath} {z : ℝ} (ho : ok t k' w z) : ok t k w z := by
  intro j hj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := ho (j * 2 ^ r) (by rw [pow_add]; gcongr)
  have : ((j * 2 ^ r : ℕ) : ℝ≥0) * (t / 2 ^ (k + r)) = (j : ℝ≥0) * (t / 2 ^ k) := by push_cast; rw [pow_add]; field_simp
  rwa [this] at h1

lemma ok_meas (t : ℝ≥0) (k : ℕ) : MeasurableSet {p : ℝ × SidePath | ok t k p.2 p.1} := by
  have : {p : ℝ × SidePath | ok t k p.2 p.1} = ⋂ j, ⋂ (_ : j ≤ 2 ^ k), {p | 0 ≤ p.1 + p.2.val ((j : ℕ) * (t / 2 ^ k))} := by
    ext p; simp [ok]
  rw [this]
  exact .iInter fun j => .iInter fun _ => measurableSet_le measurable_const
    (measurable_fst.add ((ev_meas _).comp measurable_snd))

lemma okAll_meas (t : ℝ≥0) : MeasurableSet {p : ℝ × SidePath | okAll t p.2 p.1} := by
  have : {p : ℝ × SidePath | okAll t p.2 p.1} = ⋂ k, {p | ok t k p.2 p.1} := by ext p; simp [okAll]
  rw [this]; exact .iInter fun k => ok_meas t k

/-- What is used of `ok` and `okAll` (`w 0 = 0` is a property of almost every path, so it is kept apart). -/
structure Good (P : SidePath → ℝ → Prop) (μ : Measure SidePath) : Prop where
  meas : MeasurableSet {p : ℝ × SidePath | P p.2 p.1}
  mono : ∀ w z z', z ≤ z' → P w z → P w z'
  nonneg : ∀ᵐ w ∂μ, ∀ z, P w z → 0 ≤ z

lemma ok_good (hμ : IsCauchySide μ) (t : ℝ≥0) (k : ℕ) : Good (ok t k) μ where
  meas := ok_meas t k
  mono w z z' h ho j hj := (ho j hj).trans (by linarith)
  nonneg := hμ.levy.zero.mono fun w hw z ho => by
    have hw : w.val 0 = 0 := hw
    simpa [hw] using ho 0 (Nat.zero_le _)

lemma okAll_good (hμ : IsCauchySide μ) (t : ℝ≥0) : Good (okAll t) μ where
  meas := okAll_meas t
  mono w z z' h ho k := (ok_good hμ t k).mono w z z' h (ho k)
  nonneg := (ok_good hμ t 0).nonneg.mono fun _ h z ho => h z (ho 0)

open Classical in
/-- The integrand with the start `z = y - w t`. -/
def vint (P : SidePath → ℝ → Prop) (t : ℝ≥0) (c : ℝ) (y : ℝ) (w : SidePath) : ℝ :=
  if P w (y - w.val t) then Real.exp (-(c * (y - w.val t))) else 0

def vv (P : SidePath → ℝ → Prop) (μ : Measure SidePath) (t : ℝ≥0) (c : ℝ) (y : ℝ) : ℝ := ∫ w, vint P t c y w ∂μ

section
variable {P : SidePath → ℝ → Prop} (hP : Good P μ) (t : ℝ≥0)
include hP

lemma vint_meas (c : ℝ) : Measurable fun p : ℝ × SidePath => vint P t c p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × SidePath => p.1 - p.2.val t := measurable_fst.sub ((ev_meas t).comp measurable_snd)
  exact Measurable.ite ((h1.prodMk measurable_snd) hP.meas) (Real.measurable_exp.comp (h1.const_mul c).neg) measurable_const

lemma vint_bd {c : ℝ} (hc : 0 ≤ c) : ∀ᵐ w ∂μ, ∀ y, 0 ≤ vint P t c y w ∧ vint P t c y w ≤ 1 := by
  filter_upwards [hP.nonneg] with w hw y
  unfold vint
  split_ifs with h
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := mul_nonneg hc (hw _ h); linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

variable [IsProbabilityMeasure μ]

lemma vint_int {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : Integrable (vint P t c y) μ := by
  refine Integrable.of_bound (C := 1) ((vint_meas hP t c).comp measurable_prodMk_left).aestronglyMeasurable
    ((vint_bd hP t hc).mono fun w hw => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hw y).1]; exact (hw y).2

lemma vv_l {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : ENNReal.ofReal (vv P μ t c y) = ∫⁻ w, ENNReal.ofReal (vint P t c y w) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (vint_int hP t hc y) ((vint_bd hP t hc).mono fun w hw => (hw y).1)

lemma vv_mem {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ vv P μ t c y ∧ vv P μ t c y ≤ 1 := by
  refine ⟨integral_nonneg_of_ae ((vint_bd hP t hc).mono fun w hw => (hw y).1), ?_⟩
  refine (integral_mono_ae (vint_int hP t hc y) (integrable_const 1) ((vint_bd hP t hc).mono fun w hw => (hw y).2)).trans ?_
  simp

lemma vv_lim {c : ℝ} (hc : 0 < c) : Tendsto (vv P μ t c) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop) (F := fun y w => vint P t c y w)
    (f := fun _ => 0) (fun _ => 1) (.of_forall fun y => (vint_int hP t hc.le y).aestronglyMeasurable)
    (.of_forall fun y => (vint_bd hP t hc.le).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw y).1]; exact (hw y).2) (integrable_const _)
    ((vint_bd hP t hc.le).mono fun w hw => ?_)
  · rw [integral_zero] at h; exact h
  · refine squeeze_zero (fun y => (hw y).1) (g := fun y => Real.exp (-(c * (y - w.val t)))) (fun y => ?_) ?_
    · unfold vint; split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hc)

/-- The monotone factor. -/
lemma vv_mono {c : ℝ} (hc : 0 ≤ c) : Monotone fun y => Real.exp (c * y) * vv P μ t c y := by
  intro y y' hy
  simp only [vv, ← integral_const_mul]
  refine integral_mono_ae ((vint_int hP t hc y).const_mul _) ((vint_int hP t hc y').const_mul _) (ae_of_all _ fun w => ?_)
  have e (y : ℝ) : Real.exp (c * y) * Real.exp (-(c * (y - w.val t))) = Real.exp (c * w.val t) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold vint
  beta_reduce
  by_cases h : P w (y - w.val t)
  · rw [ite_eq_left h, ite_eq_left (hP.mono w _ _ (by linarith) h), e, e]
  · rw [ite_eq_right h, mul_zero]
    split_ifs
    · positivity
    · simp

end

/-- The walk seen from its end is the path. -/
lemma trans_eq (hμ : IsCauchySide μ) (t : ℝ≥0) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    trans (stepd ((t / 2 ^ k : ℝ≥0) : ℝ)) (2 ^ k) (fun x => ENNReal.ofReal (Real.exp (-(c * x)))) y =
      ENNReal.ofReal (vv (ok t k) μ t c y) := by
  classical
  have := hμ.prob
  have hm : Measurable fun w : Fin (2 ^ k) → ℝ => if okw y (2 ^ k) w then
      ENNReal.ofReal (Real.exp (-(c * (y - psum w (2 ^ k))))) else 0 :=
    (trans_int_meas (2 ^ k) (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(c * x))))).comp
      (measurable_prodMk_left (x := y))
  have hi : Measurable (inc (t / 2 ^ k) (2 ^ k)) := Measurable.of_eval fun i => (ev_meas _).sub (ev_meas _)
  rw [vv_l (ok_good hμ t k) t hc, trans, ← inc_law hμ, lintegral_map hm hi]
  refine lintegral_congr_ae (hμ.levy.zero.mono fun w hw => ?_)
  have hw : w.val 0 = 0 := hw
  have e (j : ℕ) (hj : j ≤ 2 ^ k) : psum (inc (t / 2 ^ k) (2 ^ k) w) j = w.val ((j : ℕ) * (t / 2 ^ k)) := by
    rw [psum_inc _ _ _ hj, hw, sub_zero]
  have e2 : psum (inc (t / 2 ^ k) (2 ^ k) w) (2 ^ k) = w.val t := by rw [e _ le_rfl, dy]
  have e3 : okw y (2 ^ k) (inc (t / 2 ^ k) (2 ^ k) w) ↔ ok t k w (y - w.val t) := by
    unfold okw ok
    rw [e2]
    exact forall₂_congr fun j hj => by rw [e j hj]
  simp only [e2, e3, vint]
  split_ifs <;> simp

end CriticalFK.P454
