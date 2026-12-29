import CriticalFK.P158Weight
import CriticalFK.P156Corner

/-! The weighted process along a grid, stopped when the perimeter is small. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open F04 P156

/-- Perimeter of a point. -/
abbrev pr (z : ℝ × ℝ) : ℝ := z.1 + z.2

section
variable (η η' r : ℝ) (δ : ℝ≥0)

/-- All grid points up to `k` are away from the axes, and the perimeter was large before `k`. -/
def okk (k : ℕ) (y : CoordinatePath) : Prop :=
  (∀ i ≤ k, η' ≤ (y (i * δ)).1 ∧ η' ≤ (y (i * δ)).2) ∧ ∀ i < k, η ≤ pr (y (i * δ))

/-- Weight of one increment. -/
def w1 (a b : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (wt r (b.1 - a.1) * wt r (b.2 - a.2))

/-- Product of the weights. -/
def Wk (k : ℕ) (y : CoordinatePath) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range k, w1 r (y (i * δ)) (y ((i + 1 : ℕ) * δ))

/-- Weight on the event that the walk goes on. -/
def go (k : ℕ) (y : CoordinatePath) : ℝ≥0∞ :=
  if okk η η' δ k y ∧ η ≤ pr (y (k * δ)) then Wk r δ k y else 0

/-- Weight on the event that the walk stops at `k`. -/
def stp (k : ℕ) (y : CoordinatePath) : ℝ≥0∞ :=
  if okk η η' δ k y ∧ pr (y (k * δ)) < η then Wk r δ k y else 0

variable {η η' r δ}

lemma w1_le (a b : ℝ × ℝ) : w1 r a b ≤ 1 := by
  rw [w1, ENNReal.ofReal_le_one]
  nlinarith [wt_le r (b.1 - a.1), wt_pos r (b.1 - a.1), wt_le r (b.2 - a.2), wt_pos r (b.2 - a.2)]

lemma w1_cont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => w1 r p.1 p.2 :=
  ENNReal.continuous_ofReal.comp (((wt_cont r).comp (by fun_prop)).mul ((wt_cont r).comp (by fun_prop)))

lemma Wk_le (k : ℕ) (y : CoordinatePath) : Wk r δ k y ≤ 1 := Finset.prod_le_one fun _ _ => w1_le _ _

lemma go_le (k : ℕ) (y : CoordinatePath) : go η η' r δ k y ≤ 1 := by
  unfold go; split_ifs
  · exact Wk_le k y
  · exact zero_le_one

lemma meas_ev (a : ℝ≥0) : Measurable fun y : CoordinatePath => y a := measurable_pi_apply a

lemma meas_wt (r : ℝ) : Measurable (wt r) := (wt_cont r).measurable

lemma meas_w1 (a b : ℝ≥0) : Measurable fun y : CoordinatePath => w1 r (y a) (y b) := by
  have h1 : Measurable fun y : CoordinatePath => wt r ((y b).1 - (y a).1) :=
    (meas_wt r).comp ((meas_ev b).fst.sub (meas_ev a).fst)
  have h2 : Measurable fun y : CoordinatePath => wt r ((y b).2 - (y a).2) :=
    (meas_wt r).comp ((meas_ev b).snd.sub (meas_ev a).snd)
  exact (h1.mul h2).ennreal_ofReal

lemma meas_Wk (k : ℕ) : Measurable (Wk r δ k) :=
  Finset.measurable_fun_prod (Finset.range k) fun i _ => meas_w1 (i * δ) ((i + 1 : ℕ) * δ)

lemma meas_okk (k : ℕ) : MeasurableSet {y | okk η η' δ k y} := by
  have a : MeasurableSet {y : CoordinatePath | ∀ i ≤ k, η' ≤ (y (i * δ)).1 ∧ η' ≤ (y (i * δ)).2} := by
    simp only [ofPred_forall]
    refine .iInter fun i => .iInter fun _ => ?_
    exact (measurableSet_le measurable_const (meas_ev _).fst).inter
      (measurableSet_le measurable_const (meas_ev _).snd)
  have b : MeasurableSet {y : CoordinatePath | ∀ i < k, η ≤ pr (y (i * δ))} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurableSet_le measurable_const
      ((meas_ev _).fst.add (meas_ev _).snd)
  exact a.inter b

lemma meas_pr (k : ℕ) : Measurable fun y : CoordinatePath => pr (y (k * δ)) :=
  (meas_ev _).fst.add (meas_ev _).snd

lemma meas_go (k : ℕ) : Measurable (go η η' r δ k) :=
  Measurable.ite ((meas_okk k).inter (measurableSet_le measurable_const (meas_pr k))) (meas_Wk k)
    measurable_const

lemma meas_stp (k : ℕ) : Measurable (stp η η' r δ k) :=
  Measurable.ite ((meas_okk k).inter (measurableSet_lt (meas_pr k) measurable_const)) (meas_Wk k)
    measurable_const

/-- The functionals only depend on the path up to `k δ`. -/
lemma okk_congr {k : ℕ} {y y' : CoordinatePath} (h : ∀ i ≤ k, y (i * δ) = y' (i * δ)) :
    okk η η' δ k y ↔ okk η η' δ k y' := by
  unfold okk
  refine and_congr (forall₂_congr fun i hi => by rw [h i hi]) (forall₂_congr fun i hi => by rw [h i hi.le])

lemma Wk_congr {k : ℕ} {y y' : CoordinatePath} (h : ∀ i ≤ k, y (i * δ) = y' (i * δ)) :
    Wk r δ k y = Wk r δ k y' :=
  Finset.prod_congr rfl fun i hi => by
    have := Finset.mem_range.1 hi
    rw [h i (by omega), h (i + 1) (by omega)]

lemma go_congr {k : ℕ} {y y' : CoordinatePath} (h : ∀ i ≤ k, y (i * δ) = y' (i * δ)) :
    go η η' r δ k y = go η η' r δ k y' := by
  simp only [go, okk_congr h, Wk_congr h, h k le_rfl]

lemma stp_congr {k : ℕ} {y y' : CoordinatePath} (h : ∀ i ≤ k, y (i * δ) = y' (i * δ)) :
    stp η η' r δ k y = stp η η' r δ k y' := by
  simp only [stp, okk_congr h, Wk_congr h, h k le_rfl]

lemma prefix_grid (k : ℕ) (y : CoordinatePath) :
    ∀ i ≤ k, stoppedPrefix (k * δ) y (i * δ) = y (i * δ) := fun i hi => by
  unfold stoppedPrefix
  rw [min_eq_left (mul_le_mul_left (Nat.cast_le.2 hi) δ)]

/-- Splitting at step `k`. -/
lemma go_add_stp (k : ℕ) (y : CoordinatePath) :
    go η η' r δ k y + stp η η' r δ k y = if okk η η' δ k y then Wk r δ k y else 0 := by
  unfold go stp
  by_cases h : okk η η' δ k y
  · rcases le_or_gt η (pr (y (k * δ))) with h1 | h1
    · simp [h, h1, h1.not_gt]
    · simp [h, h1, h1.not_ge]
  · simp [h]

lemma er_nonneg {t : ℝ} (ht : 0 < t) (hr : 0 ≤ r) : 0 ≤ er t η η' r δ := by
  have : 0 ≤ ∫ h, eD r (sc δ) h := integral_nonneg fun h => eD_nonneg hr h
  unfold er
  have h4 : 0 ≤ η ^ 4 := by positivity
  positivity

variable {P : Measure CadlagPath} {z : ℝ × ℝ}

/-- The weighted value at step `k`. -/
def Vk (P : Measure CadlagPath) (z : ℝ × ℝ) (η η' r : ℝ) (δ : ℝ≥0) (t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w, (if okk η η' δ k (translatedPath z w) then Wk r δ k (translatedPath z w) else 0) *
    ENNReal.ofReal (Gt t (pr (translatedPath z w (k * δ)))) ∂P

/-- The weighted value stopped at step `k`. -/
def Dk (P : Measure CadlagPath) (z : ℝ × ℝ) (η η' r : ℝ) (δ : ℝ≥0) (t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w, stp η η' r δ k (translatedPath z w) *
    ENNReal.ofReal (Gt t (pr (translatedPath z w (k * δ)))) ∂P

/-- Extension of a path given up to `s`, started from `z`. -/
def ext (z : ℝ × ℝ) (s : ℝ≥0) (x : Iic s → ℝ × ℝ) : CoordinatePath :=
  fun u => z + x ⟨min u s, mem_Iic.2 (min_le_right _ _)⟩

lemma ext_past (z : ℝ × ℝ) (s : ℝ≥0) (w : CadlagPath) :
    ext z s (past s w) = stoppedPrefix s (translatedPath z w) := rfl

lemma meas_ext (z : ℝ × ℝ) (s : ℝ≥0) : Measurable (ext z s) := by
  refine Measurable.of_eval fun u => ?_
  change Measurable fun c : Iic s → ℝ × ℝ => z + c ⟨min u s, mem_Iic.2 (min_le_right _ _)⟩
  have h : Measurable fun c : Iic s → ℝ × ℝ => c ⟨min u s, mem_Iic.2 (min_le_right _ _)⟩ :=
    measurable_pi_apply _
  exact h.const_add z

lemma step_val (hP : IsCauchyPairLaw P) (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) (hst : sc δ ≤ t)
    (hr : 0 ≤ r) (hη' : 0 < η') (hη : 0 < η) (k : ℕ) :
    Vk P z η η' r δ t (k + 1) + Dk P z η η' r δ t k ≤
      Vk P z η η' r δ t k + ENNReal.ofReal (δ * er t η η' r δ) := by
  have := hP.1
  set e := ENNReal.ofReal (δ * er t η η' r δ) with he
  have he0 := er_nonneg (η := η) (η' := η') (δ := δ) ht hr
  set s : ℝ≥0 := k * δ with hs
  have hk1 : ((k + 1 : ℕ) : ℝ≥0) * δ = s + δ := by rw [hs]; push_cast; ring
  -- the integrand as a function of the past and the increment
  set F : (Iic s → ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun x => go η η' r δ k (ext z s x.1) *
    (if 0 < (ext z s x.1 s).1 + x.2.1 ∧ 0 < (ext z s x.1 s).2 + x.2.2 then
      ENNReal.ofReal (wt r x.2.1 * wt r x.2.2 * Gt t (pr (ext z s x.1 s) + x.2.1 + x.2.2)) else 0) with hF
  have me : Measurable fun x : (Iic s → ℝ × ℝ) × (ℝ × ℝ) => ext z s x.1 := (meas_ext z s).comp measurable_fst
  have me1 : Measurable fun x : (Iic s → ℝ × ℝ) × (ℝ × ℝ) => ext z s x.1 s := (measurable_pi_apply s).comp me
  have hFm : Measurable F := by
    refine ((meas_go k).comp me).mul (Measurable.ite ?_ ?_ measurable_const)
    · exact (measurableSet_lt measurable_const (me1.fst.add measurable_snd.fst)).inter
        (measurableSet_lt measurable_const (me1.snd.add measurable_snd.snd))
    · exact ((((wt_cont r).measurable.comp measurable_snd.fst).mul
        ((wt_cont r).measurable.comp measurable_snd.snd)).mul ((Gt_cont ht).measurable.comp
          (((me1.fst.add me1.snd).add measurable_snd.fst).add measurable_snd.snd))).ennreal_ofReal
  have hval : ∀ w : CadlagPath, ext z s (past s w) s = translatedPath z w s := fun w => by
    rw [ext_past, stoppedPrefix, min_self]
  have hgo : ∀ w : CadlagPath, go η η' r δ k (ext z s (past s w)) = go η η' r δ k (translatedPath z w) :=
    fun w => by rw [ext_past]; exact go_congr (prefix_grid k _)
  -- pointwise bound of the next value
  have pt : ∀ w : CadlagPath,
      (if okk η η' δ (k + 1) (translatedPath z w) then Wk r δ (k + 1) (translatedPath z w) else 0) *
        ENNReal.ofReal (Gt t (pr (translatedPath z w ((k + 1 : ℕ) * δ)))) ≤
        F (past s w, w.val (s + δ) - w.val s) := by
    intro w
    simp only [hF, hval, hgo]
    split_ifs with h1 h2 h2
    · obtain ⟨a, b⟩ := h1
      have hg : go η η' r δ k (translatedPath z w) = Wk r δ k (translatedPath z w) :=
        ite_eq_left ⟨⟨fun i hi => a i (by omega), fun i hi => b i (by omega)⟩, b k (by omega)⟩
      rw [hg, Wk, Finset.prod_range_succ, mul_assoc]
      refine mul_le_mul_right (le_of_eq ?_) _
      rw [hk1, ← hs, w1, ← ENNReal.ofReal_mul (mul_nonneg (wt_pos _ _).le (wt_pos _ _).le)]
      simp only [translatedPath, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, pr]
      congr 2
      · congr 2 <;> ring
      · congr 1; ring
    · exfalso
      have := h1.1 (k + 1) le_rfl
      rw [hk1] at this
      simp only [translatedPath, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h2 this
      exact h2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp
    · simp
  have h1 : Vk P z η η' r δ t (k + 1) ≤ ∫⁻ w, (go η η' r δ k (translatedPath z w) *
      ENNReal.ofReal (Gt t (pr (translatedPath z w s))) + e) ∂P := by
    refine (lintegral_mono pt).trans ?_
    rw [step_lint hP s δ hFm]
    refine lintegral_mono fun w => ?_
    simp only [hF, hval, hgo]
    set y := translatedPath z w
    rw [lintegral_const_mul' _ _ ((go_le k y).trans_lt ENNReal.one_lt_top).ne]
    by_cases hg : okk η η' δ k y ∧ η ≤ pr (y s)
    · have h0 := one_step hδ (t := t) (η := η) (η' := η') (r := r) (x := (y s).1) (y := (y s).2) ht hst hr
        hη' (hg.1.1 k le_rfl).1 (hg.1.1 k le_rfl).2 hη hg.2
      rw [← lintegral_indicator (mqd _ _)] at h0
      have hc : (∫⁻ ξ : ℝ × ℝ, (if 0 < (y s).1 + ξ.1 ∧ 0 < (y s).2 + ξ.2 then
          ENNReal.ofReal (wt r ξ.1 * wt r ξ.2 * Gt t (pr (y s) + ξ.1 + ξ.2)) else 0) ∂mu2 δ) ≤
          ENNReal.ofReal (Gt t (pr (y s))) + e := by
        rw [he, ← ENNReal.ofReal_add (Gt_pos ht _).le (by positivity)]
        refine (lintegral_congr fun ξ => ?_).trans_le h0
        have : ξ ∈ qd (y s).1 (y s).2 ↔ 0 < (y s).1 + ξ.1 ∧ 0 < (y s).2 + ξ.2 := by
          simp only [qd, mem_inter_iff, mem_preimage, mem_Ioi, neg_lt_iff_pos_add']
        simp only [indicator, this]
      calc _ ≤ go η η' r δ k y * (ENNReal.ofReal (Gt t (pr (y s))) + e) := mul_le_mul_right hc _
        _ ≤ _ := by
          rw [mul_add]; gcongr
          exact mul_le_of_le_one_left zero_le (go_le k y)
    · have : go η η' r δ k y = 0 := ite_eq_right hg
      rw [this]; simp
  have hmT : Measurable fun w : CadlagPath => translatedPath z w := measurable_translatedPath z
  have mG : Measurable fun w : CadlagPath => ENNReal.ofReal (Gt t (pr (translatedPath z w s))) :=
    ((Gt_cont ht).measurable.comp ((meas_pr k).comp hmT)).ennreal_ofReal
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
  have h2 : (∫⁻ w, go η η' r δ k (translatedPath z w) *
      ENNReal.ofReal (Gt t (pr (translatedPath z w s))) ∂P) + Dk P z η η' r δ t k = Vk P z η η' r δ t k := by
    have mg : Measurable fun w : CadlagPath => go η η' r δ k (translatedPath z w) *
        ENNReal.ofReal (Gt t (pr (translatedPath z w s))) := ((meas_go k).comp hmT).mul mG
    rw [Dk, ← lintegral_add_left mg]
    refine lintegral_congr fun w => ?_
    rw [← add_mul, go_add_stp]
  calc _ ≤ _ + Dk P z η η' r δ t k := add_le_add_left h1 _
    _ = _ := by rw [add_right_comm, h2]

theorem sum_stop (hP : IsCauchyPairLaw P) (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) (hst : sc δ ≤ t)
    (hr : 0 ≤ r) (hη' : 0 < η') (hη : 0 < η) (N : ℕ) :
    ∑ k ∈ Finset.range N, Dk P z η η' r δ t k ≤ ENNReal.ofReal (Gt t (pr z) + N * (δ * er t η η' r δ)) := by
  have := hP.1
  have he0 := er_nonneg (η := η) (η' := η') (δ := δ) ht hr
  have key : ∀ N, (∑ k ∈ Finset.range N, Dk P z η η' r δ t k) + Vk P z η η' r δ t N ≤
      Vk P z η η' r δ t 0 + N * ENNReal.ofReal (δ * er t η η' r δ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      calc _ = (∑ k ∈ Finset.range N, Dk P z η η' r δ t k) +
            (Vk P z η η' r δ t (N + 1) + Dk P z η η' r δ t N) := by ring
        _ ≤ (∑ k ∈ Finset.range N, Dk P z η η' r δ t k) +
            (Vk P z η η' r δ t N + ENNReal.ofReal (δ * er t η η' r δ)) :=
              add_le_add_right (step_val hP hδ ht hst hr hη' hη N) _
        _ ≤ Vk P z η η' r δ t 0 + N * ENNReal.ofReal (δ * er t η η' r δ) +
            ENNReal.ofReal (δ * er t η η' r δ) := by
              rw [← add_assoc]; exact add_le_add_left ih _
        _ = _ := by push_cast; ring
  have hz : Vk P z η η' r δ t 0 ≤ ENNReal.ofReal (Gt t (pr z)) := by
    calc _ ≤ ∫⁻ w, ENNReal.ofReal (Gt t (pr z)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [start_zero hP] with w hw
          have : translatedPath z w ((0 : ℕ) * δ) = z := by simp [translatedPath, hw]
          rw [this]
          refine mul_le_of_le_one_left zero_le ?_
          split_ifs
          · exact Wk_le _ _
          · exact zero_le_one
      _ = _ := by simp
  rw [ENNReal.ofReal_add (Gt_pos ht _).le (by positivity), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ N),
    ENNReal.ofReal_natCast]
  exact (self_le_add_right _ _).trans ((key N).trans (add_le_add_left hz _))

end
end CriticalFK.P158
