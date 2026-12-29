import CriticalFK.P156Riemann

/-! Second moments of the number of large steps, and of the grid sums under the
killed transform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ} {a : Side} {ε C : ℝ}
  {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

/-- A step after time `t` is independent of a functional of the prefix. -/
lemma prefix_step (hP : IsCauchyPairLaw P) (t δ : ℝ≥0) {R : CoordinatePath → ℝ≥0∞}
    (hR : Measurable R) {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ w, R (stoppedPrefix t w.val) * K (w.val (t + δ) - w.val t) ∂P =
      (∫⁻ w, R (stoppedPrefix t w.val) ∂P) * ∫⁻ ξ, K ξ ∂mu2 δ := by
  have me : Measurable fun y : Iic t → ℝ × ℝ => (fun s => y ⟨min s t, mem_Iic.2 (min_le_right _ _)⟩ :
      CoordinatePath) := Measurable.of_eval fun s => measurable_pi_apply _
  have h := step_lint hP t δ (F := fun x => R (fun s => x.1 ⟨min s t, mem_Iic.2 (min_le_right _ _)⟩) * K x.2)
    ((hR.comp (me.comp measurable_fst)).mul (hK.comp measurable_snd))
  refine h.trans ?_
  simp only [lintegral_const_mul _ hK]
  exact lintegral_mul_const _ (hR.comp ((measurable_stoppedPrefix t).comp measurable_subtype_coe))

/-- Indicator of a large step on side `a`. -/
def big (a : Side) (ε : ℝ) (ξ : ℝ × ℝ) : ℝ≥0∞ := if |coordinate a ξ| < ε then 0 else 1

lemma continuous_coordinate (a : Side) : Continuous (coordinate a) := by
  cases a
  · exact continuous_fst
  · exact continuous_snd

lemma measurable_big (a : Side) (ε : ℝ) : Measurable (big a ε) :=
  Measurable.ite ((isOpen_lt (continuous_coordinate a).abs continuous_const).measurableSet)
    measurable_const measurable_const

/-- Probability of a large step. -/
lemma big_mean (hε : 0 < ε) (a : Side) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∫⁻ ξ, big a ε ξ ∂mu2 δ ≤ ENNReal.ofReal (δ * (Kc ε 1 * K0)) := by
  have hm : Measurable fun ξ => (if |coordinate a ξ| < ε then 0 else 1 : ℝ) :=
    Measurable.ite ((isOpen_lt (continuous_coordinate a).abs continuous_const).measurableSet)
      measurable_const measurable_const
  have h0 : ∀ ξ, (0 : ℝ) ≤ if |coordinate a ξ| < ε then 0 else 1 := fun ξ => by split_ifs <;> norm_num
  have h1 : ∀ ξ, (if |coordinate a ξ| < ε then 0 else 1 : ℝ) ≤ 1 := fun ξ => by split_ifs <;> norm_num
  have hi : Integrable (fun ξ => (if |coordinate a ξ| < ε then 0 else 1 : ℝ)) (mu2 δ) :=
    .of_bound hm.aestronglyMeasurable 1 (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (h0 ξ)]; exact h1 ξ)
  have e : ∀ ξ, big a ε ξ = ENNReal.ofReal (if |coordinate a ξ| < ε then 0 else 1) := fun ξ => by
    unfold big; split_ifs <;> simp
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0),
    ← sw_int a δ (fun ξ => (if |coordinate a ξ| < ε then 0 else 1 : ℝ))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [coordinate_sw]
  have h2 : ∫ ξ : ℝ × ℝ, (if |ξ.1| < ε then 0 else 1 : ℝ) ∂mu2 δ ≤
      ∫ ξ : ℝ × ℝ, Kc ε 1 * min 1 (ξ.1 ^ 2) ∂mu2 δ := by
    refine integral_mono_of_nonneg (.of_forall fun ξ => ?_) ((intble_quad δ).const_mul _)
      (.of_forall fun ξ => ?_)
    · change (0 : ℝ) ≤ if |ξ.1| < ε then 0 else 1; split_ifs <;> norm_num
    · refine (ind_le hε ξ.1).trans (le_of_eq ?_); unfold Kc; ring
  rw [integral_const_mul] at h2
  have := mul_le_mul_of_nonneg_left (int_quad hδ) (show 0 ≤ Kc ε 1 by unfold Kc; positivity)
  linarith

/-- Number of large steps among the first `l`. -/
def nb (a : Side) (ε : ℝ) (δ : ℝ≥0) (l : ℕ) (y : CoordinatePath) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range l, big a ε (y ((k + 1 : ℕ) * δ) - y (k * δ))

lemma measurable_nb (a : Side) (ε : ℝ) (δ : ℝ≥0) (l : ℕ) : Measurable (nb a ε δ l) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_big a ε).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

lemma nb_prefix (a : Side) (ε : ℝ) (δ : ℝ≥0) (l : ℕ) (y : CoordinatePath) :
    nb a ε δ l (stoppedPrefix (l * δ) y) = nb a ε δ l y := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have h1 : ((k + 1 : ℕ) : ℝ≥0) * δ ≤ l * δ := mul_le_mul_left (Nat.cast_le.2 hk) _
  have h2 : (k : ℝ≥0) * δ ≤ l * δ := mul_le_mul_left (Nat.cast_le.2 hk.le) _
  simp only [stoppedPrefix, min_eq_left h1, min_eq_left h2]

lemma nb_step (hP : IsCauchyPairLaw P) (hε : 0 < ε) (a : Side) {δ : ℝ≥0} (hδ : 0 < δ) (l : ℕ)
    {R : CoordinatePath → ℝ≥0∞} (hR : Measurable R) :
    ∫⁻ w, R (stoppedPrefix (l * δ) w.val) * big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) ∂P ≤
      (∫⁻ w, R (stoppedPrefix (l * δ) w.val) ∂P) * ENNReal.ofReal (δ * (Kc ε 1 * K0)) := by
  have hk : ((l + 1 : ℕ) : ℝ≥0) * δ = l * δ + δ := by push_cast; ring
  rw [hk, prefix_step hP _ _ hR (measurable_big a ε)]
  gcongr
  exact big_mean hε a hδ

lemma measurable_step (a : Side) (ε : ℝ) (s t : ℝ≥0) :
    Measurable fun w : CadlagPath => big a ε (w.val t - w.val s) :=
  (measurable_big a ε).comp ((measurable_val _).sub (measurable_val _))

lemma big_step (hP : IsCauchyPairLaw P) (hε : 0 < ε) (a : Side) {δ : ℝ≥0} (hδ : 0 < δ) (l : ℕ) :
    ∫⁻ w, big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) ∂P ≤
      ENNReal.ofReal (δ * (Kc ε 1 * K0)) := by
  have := hP.1
  have h := nb_step hP hε a hδ l (R := fun _ => 1) measurable_const
  simpa only [one_mul, lintegral_const, measure_univ, mul_one] using h

lemma nb_mean (hP : IsCauchyPairLaw P) (hε : 0 < ε) (a : Side) {δ : ℝ≥0} (hδ : 0 < δ) (l : ℕ) :
    ∫⁻ w, nb a ε δ l w.val ∂P ≤ l * ENNReal.ofReal (δ * (Kc ε 1 * K0)) := by
  have := hP.1
  unfold nb
  rw [lintegral_finsetSum _ fun (k : ℕ) _ =>
    measurable_step a ε ((k : ℝ≥0) * δ) (((k + 1 : ℕ) : ℝ≥0) * δ)]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (δ * (Kc ε 1 * K0))) fun k _ =>
    big_step hP hε a hδ k).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]

/-- Large steps with their predecessors. -/
lemma nb_pair (hP : IsCauchyPairLaw P) (hε : 0 < ε) (a : Side) {δ : ℝ≥0} (hδ : 0 < δ) (l : ℕ) :
    ∫⁻ w, nb a ε δ (l + 1) w.val * big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) ∂P ≤
      l * ENNReal.ofReal (δ * (Kc ε 1 * K0)) ^ 2 + ENNReal.ofReal (δ * (Kc ε 1 * K0)) := by
  have := hP.1
  set p := ENNReal.ofReal (δ * (Kc ε 1 * K0))
  have hbb : ∀ ξ, big a ε ξ * big a ε ξ = big a ε ξ := fun ξ => by unfold big; split_ifs <;> simp
  have e : ∀ w : CadlagPath, nb a ε δ (l + 1) w.val * big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) =
      nb a ε δ l (stoppedPrefix (l * δ) w.val) * big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) +
        big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) := fun w => by
    rw [nb_prefix, nb, Finset.sum_range_succ, add_mul, hbb]; rfl
  have mb : Measurable fun w : CadlagPath => big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ)) :=
    measurable_step a ε _ _
  simp only [e]
  rw [lintegral_add_right _ mb]
  refine add_le_add ((nb_step hP hε a hδ l (measurable_nb a ε δ l)).trans ?_) ?_
  · simp only [nb_prefix]
    refine (mul_le_mul_left (nb_mean hP hε a hδ l) _).trans (le_of_eq ?_)
    rw [sq, mul_assoc]
  · exact big_step hP hε a hδ l

lemma sq_sum_le (f : ℕ → ℝ≥0∞) (N : ℕ) : (∑ k ∈ Finset.range N, f k) ^ 2 ≤
    2 * ∑ l ∈ Finset.range N, (∑ k ∈ Finset.range (l + 1), f k) * f l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun l => (∑ k ∈ Finset.range (l + 1), f k) * f l), mul_add]
    refine le_trans ?_ (add_le_add_left ih _)
    rw [Finset.sum_range_succ]
    set S := ∑ k ∈ Finset.range N, f k
    calc (S + f N) ^ 2 = S ^ 2 + (2 * (S * f N) + f N * f N) := by ring
      _ ≤ S ^ 2 + (2 * (S * f N) + 2 * (f N * f N)) := 
          add_le_add le_rfl (add_le_add le_rfl (by rw [two_mul (f N * f N)]; exact le_self_add))
      _ = _ := by ring

/-! ### Under the killed transform -/

lemma Test.F_out (h : Test a ε C F G) {x y : ℝ × ℝ} (hy : y ∉ positiveQuadrant) : F (x, y) = 0 := by
  rw [h.eq, h.supp x y hy, zero_mul]

/-- One step of the grid sum under the transform. -/
lemma corner_step (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (h : Test a ε C F G) {s t : ℝ≥0} (hst : s ≤ t)
    {R : CoordinatePath → ℝ≥0∞} (hR : Measurable R) :
    ∫⁻ v, R (stoppedPrefix t v.2.val) * ENNReal.ofReal (F (v.2.val s, v.2.val t)) ∂Q =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ w, (if (w, t) ∈ Al z then
        R (stoppedPrefix t (translatedPath z w)) *
          ENNReal.ofReal (G (z + w.val s, z + w.val t)) else 0) ∂P := by
  have hf : Measurable fun y : CoordinatePath => R y * ENNReal.ofReal (F (y s, y t)) :=
    hR.mul (h.cF.measurable.comp ((measurable_pi_apply s).prodMk (measurable_pi_apply t))).ennreal_ofReal
  have hms : MeasurableSet {v : LifetimePath | (t : ℝ≥0∞) < v.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h1 := corner_prefix hP hz hQ t hf
  have e1 : ∀ y : CoordinatePath, stoppedPrefix t y s = y s := fun y => by
    simp [stoppedPrefix, min_eq_left hst]
  have e2 : ∀ y : CoordinatePath, stoppedPrefix t y t = y t := fun y => by simp [stoppedPrefix]
  simp only [e1, e2] at h1
  have h2 : ∫⁻ v, R (stoppedPrefix t v.2.val) * ENNReal.ofReal (F (v.2.val s, v.2.val t)) ∂Q =
      ∫⁻ v in {v | (t : ℝ≥0∞) < v.1},
        R (stoppedPrefix t v.2.val) * ENNReal.ofReal (F (v.2.val s, v.2.val t)) ∂Q := by
    rw [← lintegral_indicator hms]
    refine lintegral_congr_ae ?_
    filter_upwards [hQ.2.2.1] with v hv
    by_cases hv1 : (t : ℝ≥0∞) < v.1
    · rw [indicator_of_mem (show v ∈ {v : LifetimePath | (t : ℝ≥0∞) < v.1} from hv1)]
    · rw [indicator_of_notMem (show v ∉ {v : LifetimePath | (t : ℝ≥0∞) < v.1} from hv1),
        hv.2.2.2.2 t (not_lt.1 hv1), h.F_out (by simp [positiveQuadrant]), ENNReal.ofReal_zero, mul_zero]
  rw [h2, h1]
  congr 1
  refine lintegral_congr fun w => ?_
  split_ifs with hw
  · have hq := Al_quad hw
    have hS : 0 < (z + w.val t).1 + (z + w.val t).2 := add_pos hq.1 hq.2
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    change 1 / _ * F (z + w.val s, z + w.val t) = _
    rw [h.eq]; field_simp
  · exact zero_mul _

/-- Grid sum of a test function. -/
def gs (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (δ : ℝ≥0) (N : ℕ) (y : CoordinatePath) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, ENNReal.ofReal (F (y (k * δ), y ((k + 1 : ℕ) * δ)))

lemma Test.measurable_gs (h : Test a ε C F G) (δ : ℝ≥0) (N : ℕ) : Measurable (gs F δ N) :=
  Finset.measurable_fun_sum _ fun _ _ => (h.cF.measurable.comp
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).ennreal_ofReal

lemma gs_prefix (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (δ : ℝ≥0) (l : ℕ) (y : CoordinatePath) :
    gs F δ l (stoppedPrefix (l * δ) y) = gs F δ l y := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have h1 : ((k + 1 : ℕ) : ℝ≥0) * δ ≤ l * δ := mul_le_mul_left (Nat.cast_le.2 hk) _
  have h2 : (k : ℝ≥0) * δ ≤ l * δ := mul_le_mul_left (Nat.cast_le.2 hk.le) _
  simp only [stoppedPrefix, min_eq_left h1, min_eq_left h2]

lemma Test.G_big (h : Test a ε C F G) (x y : ℝ × ℝ) :
    ENNReal.ofReal (G (x, y)) ≤ ENNReal.ofReal C * big a ε (y - x) := by
  unfold big; split_ifs with hu
  · rw [h.near _ _ hu]; simp
  · rw [mul_one]; exact ENNReal.ofReal_le_ofReal (h.G0 _ _).2

lemma Test.F_big (h : Test a ε C F G) (x y : ℝ × ℝ) :
    ENNReal.ofReal (F (x, y)) ≤ ENNReal.ofReal C * big a ε (y - x) := by
  unfold big; split_ifs with hu
  · rw [h.eq, h.near _ _ hu]; simp
  · rw [mul_one]; exact ENNReal.ofReal_le_ofReal (h.F0 _ _).2

lemma Test.gs_nb (h : Test a ε C F G) (z : ℝ × ℝ) (w : CadlagPath) (δ : ℝ≥0) (N : ℕ) :
    gs F δ N (translatedPath z w) ≤ ENNReal.ofReal C * nb a ε δ N w.val := by
  unfold gs nb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (h.F_big _ _).trans (le_of_eq ?_)
  simp only [translatedPath, add_sub_add_left_eq_sub]

/-- The second moment of the grid sums is bounded uniformly in the mesh. -/
theorem second_moment (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (h : Test a ε C F G) {T : ℝ≥0} (hT : 0 < T) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ n, ∫⁻ v, gs F (mesh T n) (n + 1) v.2.val ^ 2 ∂Q ≤ D := by
  have := hP.1
  set B := ENNReal.ofReal (T * (Kc ε 1 * K0))
  refine ⟨2 * (ENNReal.ofReal ((z.1 + z.2) ^ 2) * (ENNReal.ofReal C * ENNReal.ofReal C * (B ^ 2 + B))), ?_,
    fun n => ?_⟩
  · refine ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  set δ := mesh T n
  have hδ : 0 < δ := mesh_pos hT n
  set p := ENNReal.ofReal (δ * (Kc ε 1 * K0))
  have hpB : ((n + 1 : ℕ) : ℝ≥0∞) * p = B := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc, mesh_mul]
  have mv : Measurable fun v : LifetimePath => v.2.val := measurable_subtype_coe.comp measurable_snd
  have mt : ∀ l : ℕ, Measurable fun v : LifetimePath => gs F δ (l + 1) v.2.val *
      ENNReal.ofReal (F (v.2.val (l * δ), v.2.val ((l + 1 : ℕ) * δ))) := fun l =>
    ((h.measurable_gs δ (l + 1)).comp mv).mul (h.cF.measurable.comp
      (((measurable_pi_apply _).comp mv).prodMk ((measurable_pi_apply _).comp mv))).ennreal_ofReal
  have one : ∀ l < n + 1, ∫⁻ v, gs F δ (l + 1) v.2.val *
      ENNReal.ofReal (F (v.2.val (l * δ), v.2.val ((l + 1 : ℕ) * δ))) ∂Q ≤
        ENNReal.ofReal ((z.1 + z.2) ^ 2) * (ENNReal.ofReal C * ENNReal.ofReal C *
          (((n + 1 : ℕ) : ℝ≥0∞) * p ^ 2 + p)) := by
    intro l hl
    have h1 := corner_step hP hz hQ h (s := l * δ) (t := (l + 1 : ℕ) * δ)
      (mul_le_mul_left (Nat.cast_le.2 l.le_succ) _) (h.measurable_gs δ (l + 1))
    simp only [gs_prefix] at h1
    rw [h1]
    gcongr
    calc _ ≤ ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal C * (nb a ε δ (l + 1) w.val *
          big a ε (w.val ((l + 1 : ℕ) * δ) - w.val (l * δ))) ∂P := by
          refine lintegral_mono fun w => ?_
          split_ifs
          · refine (mul_le_mul' (h.gs_nb z w δ (l + 1)) (h.G_big _ _)).trans (le_of_eq ?_)
            rw [add_sub_add_left_eq_sub]; ring
          · exact zero_le
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          gcongr
          refine (nb_pair hP h.pos a hδ l).trans ?_
          gcongr
  calc ∫⁻ v, gs F δ (n + 1) v.2.val ^ 2 ∂Q
      ≤ ∫⁻ v, 2 * ∑ l ∈ Finset.range (n + 1), gs F δ (l + 1) v.2.val *
          ENNReal.ofReal (F (v.2.val (l * δ), v.2.val ((l + 1 : ℕ) * δ))) ∂Q :=
        lintegral_mono fun v => sq_sum_le _ _
    _ = 2 * ∑ l ∈ Finset.range (n + 1), ∫⁻ v, gs F δ (l + 1) v.2.val *
          ENNReal.ofReal (F (v.2.val (l * δ), v.2.val ((l + 1 : ℕ) * δ))) ∂Q := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ fun l _ => mt l]
    _ ≤ 2 * ∑ l ∈ Finset.range (n + 1), ENNReal.ofReal ((z.1 + z.2) ^ 2) * (ENNReal.ofReal C *
          ENNReal.ofReal C * (((n + 1 : ℕ) : ℝ≥0∞) * p ^ 2 + p)) := by
        gcongr with l hl; exact one l (Finset.mem_range.1 hl)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hpB]; ring

end CriticalFK.P156
