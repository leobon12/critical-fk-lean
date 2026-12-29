import QuantumZipper.LQG.Local
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! P432: a vague limit on the line without 0 is a vague limit on the line, if the measures have little mass near 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P432
open QuantumZipper (IsVagueLimitOnR)

/-- A tent: 1 on `[-δ/2, δ/2]`, 0 off `[-3δ/4, 3δ/4]`. -/
def tent (δ x : ℝ) : ℝ := max 0 (min 1 (3 - 4 * (|x| / δ)))

theorem tent_cont (δ : ℝ) : Continuous (tent δ) := by unfold tent; fun_prop
theorem tent_nonneg (δ x : ℝ) : 0 ≤ tent δ x := le_max_left _ _
theorem tent_le (δ x : ℝ) : tent δ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem tent_one {δ x : ℝ} (hδ : 0 < δ) (h : |x| ≤ δ / 2) : tent δ x = 1 := by
  have : |x| / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem tent_zero {δ x : ℝ} (hδ : 0 < δ) (h : 3 / 4 * δ ≤ |x|) : tent δ x = 0 := by
  have : 3 / 4 ≤ |x| / δ := by rw [le_div_iff₀ hδ]; linarith
  unfold tent
  have h2 : min 1 (3 - 4 * (|x| / δ)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left h2

theorem closed_abs (a : ℝ) : IsClosed {x : ℝ | |x| ≤ a} := isClosed_le continuous_abs continuous_const

theorem tent_supp {δ : ℝ} (hδ : 0 < δ) : tsupport (tent δ) ⊆ {x | |x| ≤ 3 / 4 * δ} :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (tent_zero hδ (not_le.1 (show ¬ |x| ≤ 3 / 4 * δ from h)).le)) (closed_abs _)

theorem compact_abs (a : ℝ) : IsCompact {x : ℝ | |x| ≤ a} := by
  have : {x : ℝ | |x| ≤ a} = Icc (-a) a := by ext x; simp only [mem_setOf_eq, mem_Icc, abs_le]
  rw [this]; exact isCompact_Icc

theorem tent_comp {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (tent δ) :=
  (compact_abs _).of_isClosed_subset (isClosed_tsupport _) (tent_supp hδ)

theorem tent_mono {a δ : ℝ} (ha : 0 < a) (hδ : a ≤ δ) (x : ℝ) : tent a x ≤ tent δ x := by
  unfold tent
  have : |x| / δ ≤ |x| / a := div_le_div_of_nonneg_left (abs_nonneg _) ha hδ
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem int_comp {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport hc

section
variable {m m' : ℕ → Measure ℝ} {ν ν' : Measure ℝ}

theorem int_fin {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (h : μ (tsupport f) < ⊤) : Integrable f μ := by
  have : IsFiniteMeasure (μ.restrict (tsupport f)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 (int_comp hf hc)

/-- **A vague limit across 0.** -/
theorem vague_cross (lf : ∀ n, IsLocallyFiniteMeasure (m n)) {y : ℝ} (hy : y ≠ 0) (lf' : ∀ n K, IsCompact K → K ⊆ {y}ᶜ → m' n K < ⊤)
    (h1 : IsVagueLimitOnR {0}ᶜ m ν) (h2 : IsVagueLimitOnR {y}ᶜ m' ν')
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n in atTop, ∫ x, tent δ x ∂m n ≤ ε * ∫ x, tent δ x ∂m' n) : IsVagueLimitOnR univ m ν := by
  obtain ⟨n0, n1, n2⟩ := h1
  obtain ⟨-, -, k2⟩ := h2
  have ν0 : ν {0} = 0 := by simpa using n0
  have hr : 0 < |y| := abs_pos.2 hy
  set r := |y|
  have sr : tsupport (tent r) ⊆ {y}ᶜ := fun x hx h0 => by
    have h4 : |x| ≤ 3 / 4 * r := tent_supp hr hx
    rw [mem_singleton_iff.1 h0] at h4
    have : |y| = r := rfl
    linarith
  set B := ∫ x, tent r x ∂ν' + 1
  have hB : ∀ᶠ n in atTop, ∫ x, tent r x ∂m' n ≤ B :=
    ((k2 _ (tent_cont r) (tent_comp hr) sr).eventually (ge_mem_nhds (lt_add_one _)))
  have B0 : 0 ≤ B := add_nonneg (integral_nonneg fun x => tent_nonneg _ _) zero_le_one
  -- the mass near 0
  have small : ∀ η : ℝ, 0 < η → ∃ δ > 0, δ ≤ r ∧ (∀ᶠ n in atTop, ∫ x, tent δ x ∂m n ≤ η * B) ∧ ν {x | |x| ≤ δ / 2} ≤ ENNReal.ofReal (η * B) := by
    intro η hη
    obtain ⟨δ₀, hδ₀, hd⟩ := h3 η hη
    set δ := min δ₀ r
    have hδ : 0 < δ := lt_min hδ₀ hr
    have ev : ∀ᶠ n in atTop, ∫ x, tent δ x ∂m n ≤ η * B := by
      filter_upwards [hd δ hδ (min_le_left _ _), hB] with n a1 a2
      refine a1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ a2) hη.le)
      have sδ : tsupport (tent δ) ⊆ {y}ᶜ := fun x hx h0 => by
        have h4 : |x| ≤ 3 / 4 * δ := tent_supp hδ hx
        rw [mem_singleton_iff.1 h0] at h4
        have : |y| = r := rfl
        have : δ ≤ r := min_le_right _ _
        linarith
      exact integral_mono (int_fin (tent_cont _) (tent_comp hδ) (lf' n _ (tent_comp hδ) sδ))
        (int_fin (tent_cont _) (tent_comp hr) (lf' n _ (tent_comp hr) sr)) (tent_mono hδ (min_le_right _ _))
    refine ⟨δ, hδ, min_le_right _ _, ev, ?_⟩
    have ann : ∀ a : ℝ, 0 < a → a ≤ δ → ν {x | 3 / 4 * a ≤ |x| ∧ |x| ≤ δ / 2} ≤ ENNReal.ofReal (η * B) := fun a ha haδ => by
      set k : ℝ → ℝ := fun x => tent δ x - tent a x
      have kc : Continuous k := (tent_cont _).sub (tent_cont _)
      have ks : HasCompactSupport k := (tent_comp hδ).sub (tent_comp ha)
      have k0 : ∀ x, 0 ≤ k x := fun x => sub_nonneg.2 (tent_mono ha haδ x)
      have kt : tsupport k ⊆ {x | a / 2 ≤ |x|} := closure_minimal (fun x hx => by
        by_contra h
        have h : |x| ≤ a / 2 := (not_le.1 (show ¬ a / 2 ≤ |x| from h)).le
        refine hx ?_
        show tent δ x - tent a x = 0
        rw [tent_one ha h, tent_one hδ (h.trans (by linarith)), sub_self]) (isClosed_le continuous_const continuous_abs)
      have kI : tsupport k ⊆ {0}ᶜ := fun x hx h0 => by
        have := kt hx
        rw [mem_singleton_iff.1 h0] at this
        have h4 : a / 2 ≤ |(0 : ℝ)| := this
        rw [abs_zero] at h4; linarith
      have lim := n2 k kc ks kI
      have le : ∫ x, k x ∂ν ≤ η * B := by
        refine le_of_tendsto lim (ev.mono fun n hn => le_trans ?_ hn)
        exact integral_mono (int_comp kc ks) (int_comp (tent_cont _) (tent_comp hδ)) fun x => sub_le_self _ (tent_nonneg _ _)
      have ik : Integrable k ν := by
        have hf : ν (tsupport k) < ⊤ := n1 _ ks kI
        have : IsFiniteMeasure (ν.restrict (tsupport k)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
        have h5 : IntegrableOn k (tsupport k) ν := (int_comp kc ks)
        exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport k)).1 h5
      calc ν {x | 3 / 4 * a ≤ |x| ∧ |x| ≤ δ / 2} ≤ ν {x | 1 ≤ ENNReal.ofReal (k x)} := measure_mono fun x hx => by
            show 1 ≤ ENNReal.ofReal (tent δ x - tent a x)
            rw [tent_zero ha hx.1, tent_one hδ hx.2, sub_zero, ENNReal.ofReal_one]
        _ ≤ ∫⁻ x, ENNReal.ofReal (k x) ∂ν := by
            simpa using mul_meas_ge_le_lintegral₀ (μ := ν) (f := fun x => ENNReal.ofReal (k x)) kc.measurable.ennreal_ofReal.aemeasurable 1
        _ = ENNReal.ofReal (∫ x, k x ∂ν) := (ofReal_integral_eq_lintegral_ofReal ik (Eventually.of_forall k0)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal le
    set A : ℕ → Set ℝ := fun j => {x | 3 / 4 * (δ / (j + 1)) ≤ |x| ∧ |x| ≤ δ / 2}
    have mA : Monotone A := fun i j hij x hx => ⟨le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ.le (by positivity)
      (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
          linarith)) (by norm_num)) hx.1, hx.2⟩
    have sA : {x | |x| ≤ δ / 2} ⊆ {0} ∪ ⋃ j, A j := fun x hx => by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · right
        have hx0 := abs_pos.2 h0
        obtain ⟨j, hj⟩ := exists_nat_gt (δ / |x|)
        refine mem_iUnion.2 ⟨j, ?_, hx⟩
        have j0 : (0 : ℝ) < j + 1 := by positivity
        have : δ / (j + 1) ≤ |x| := by
          rw [div_le_iff₀ j0]
          rw [div_lt_iff₀ hx0] at hj
          nlinarith
        linarith [div_pos hδ j0]
    refine (measure_mono sA).trans ((measure_union_le _ _).trans ?_)
    rw [ν0, zero_add, mA.measure_iUnion]
    refine iSup_le fun j => ann _ (by positivity) (div_le_self hδ.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
  refine ⟨by simp, fun K hK _ => ?_, fun f fc fs _ => ?_⟩
  · obtain ⟨δ, hδ, -, -, h5⟩ := small 1 one_pos
    have cK : IsCompact (K ∩ {x | δ / 2 ≤ |x|}) := hK.inter_right (isClosed_le continuous_const continuous_abs)
    have h6 := n1 _ cK fun x hx h0 => by
      have h4 : δ / 2 ≤ |x| := hx.2
      rw [mem_singleton_iff.1 h0, abs_zero] at h4; linarith
    refine (measure_mono (t := {x | |x| ≤ δ / 2} ∪ (K ∩ {x | δ / 2 ≤ |x|})) fun x hx => ?_).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h5.trans_lt ENNReal.ofReal_lt_top, h6⟩))
    rcases le_total (|x|) (δ / 2) with h | h
    exacts [Or.inl h, Or.inr ⟨hx, h⟩]
  · obtain ⟨C, hC⟩ := fc.bounded_above_of_compact_support fs
    have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [Metric.tendsto_nhds]
    intro e he
    set η := e / (4 * (C * B + 1))
    have cb : 0 < C * B + 1 := by positivity
    have hη : 0 < η := by positivity
    have hηe : C * (η * B) ≤ e / 4 := by
      have : η * (C * B + 1) = e / 4 := by show e / (4 * (C * B + 1)) * (C * B + 1) = e / 4; field_simp
      nlinarith
    obtain ⟨δ, hδ, -, s1, s2⟩ := small η hη
    set g := tent (δ / 2)
    have hδ2 : 0 < δ / 2 := by positivity
    have p1c : Continuous fun x => f x * (1 - g x) := fc.mul (continuous_const.sub (tent_cont _))
    have p1s : HasCompactSupport fun x => f x * (1 - g x) := fs.mul_right
    have p2c : Continuous fun x => f x * g x := fc.mul (tent_cont _)
    have p2s : HasCompactSupport fun x => f x * g x := fs.mul_right
    have t1 := n2 _ p1c p1s fun x hx h0 => by
      have : tsupport (fun x => f x * (1 - g x)) ⊆ {x | δ / 4 ≤ |x|} := closure_minimal (fun y hy => by
        by_contra h
        refine hy ?_
        show f y * (1 - tent (δ / 2) y) = 0
        rw [tent_one hδ2 (by linarith [(not_le.1 (show ¬ δ / 4 ≤ |y| from h) : |y| < δ / 4)]), sub_self, mul_zero]) (isClosed_le continuous_const continuous_abs)
      have h4 : δ / 4 ≤ |x| := this hx
      rw [mem_singleton_iff.1 h0, abs_zero] at h4; linarith
    have fg : ∀ x, ‖f x * g x‖ ≤ C * g x := fun x => by
      rw [norm_mul, Real.norm_of_nonneg (tent_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hC x) (tent_nonneg _ _)
    have iν : ∀ {k : ℝ → ℝ}, Continuous k → HasCompactSupport k → Integrable k ν := fun {k} kc ks => by
      have hf : ν (tsupport k) < ⊤ := by
        have cK : IsCompact (tsupport k ∩ {x | δ / 2 ≤ |x|}) := IsCompact.inter_right ks (isClosed_le continuous_const continuous_abs)
        have h6 := n1 _ cK fun x hx h0 => by
          have h4 : δ / 2 ≤ |x| := hx.2
          rw [mem_singleton_iff.1 h0, abs_zero] at h4; linarith
        refine (measure_mono (t := {x | |x| ≤ δ / 2} ∪ (tsupport k ∩ {x | δ / 2 ≤ |x|})) fun x hx => ?_).trans_lt
          ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨s2.trans_lt ENNReal.ofReal_lt_top, h6⟩))
        rcases le_total (|x|) (δ / 2) with h | h
        exacts [Or.inl h, Or.inr ⟨hx, h⟩]
      have : IsFiniteMeasure (ν.restrict (tsupport k)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport k)).1 (int_comp kc ks)
    have b2 : ‖∫ x, f x * g x ∂ν‖ ≤ e / 4 := by
      refine (norm_integral_le_of_norm_le ((iν (tent_cont _) (tent_comp hδ2)).const_mul C) (Eventually.of_forall fg)).trans ?_
      rw [integral_const_mul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ C0) hηe
      have : ∫ x, g x ∂ν = ∫ x in {x | |x| ≤ δ / 2}, g x ∂ν := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        exact tent_zero hδ2 (by linarith [(not_le.1 (show ¬ |x| ≤ δ / 2 from hx) : δ / 2 < |x|)])
      rw [this]
      have fin : IsFiniteMeasure (ν.restrict {x | |x| ≤ δ / 2}) := ⟨by rw [Measure.restrict_apply_univ]; exact s2.trans_lt ENNReal.ofReal_lt_top⟩
      refine (integral_mono (int_comp (tent_cont _) (tent_comp hδ2)) (integrable_const 1) fun x => tent_le _ _).trans ?_
      rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) s2
    filter_upwards [s1, (Metric.tendsto_nhds.1 t1) (e / 4) (by positivity)] with n a1 a2
    have b1 : ‖∫ x, f x * g x ∂m n‖ ≤ e / 4 := by
      refine (norm_integral_le_of_norm_le ((int_comp (tent_cont _) (tent_comp hδ2)).const_mul C) (Eventually.of_forall fg)).trans ?_
      rw [integral_const_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a1) C0) hηe
      exact integral_mono (int_comp (tent_cont _) (tent_comp hδ2)) (int_comp (tent_cont _) (tent_comp hδ)) (tent_mono hδ2 (by linarith))
    have sp : ∀ (μ : Measure ℝ), Integrable (fun x => f x * (1 - g x)) μ → Integrable (fun x => f x * g x) μ →
        ∫ x, f x ∂μ = (∫ x, f x * (1 - g x) ∂μ) + ∫ x, f x * g x ∂μ := fun μ i1 i2 => by
      rw [← integral_add i1 i2]; exact integral_congr_ae (Eventually.of_forall fun x => by show f x = f x * (1 - g x) + f x * g x; ring)
    rw [sp (m n) (int_comp p1c p1s) (int_comp p2c p2s), sp ν (iν p1c p1s) (iν p2c p2s), Real.dist_eq]
    rw [Real.dist_eq] at a2
    rw [Real.norm_eq_abs] at b1 b2
    have := abs_lt.1 a2; have := abs_le.1 b1; have := abs_le.1 b2
    rw [abs_lt]; constructor <;> linarith

end

end CriticalFK.P432
