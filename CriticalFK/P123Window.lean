import CriticalFK.P123Osc
import MoT.S03S2G

/-! P123: the window oscillation of the two-sided radial deficit: exponential moments, uniformly in
the window and for bounded drifts, and measurability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P123
open CriticalFK.S04 CriticalFK.S06

/-- The half of the sample which carries the time `t`. -/
def side (w : TwoSided) (t : ℝ) : Fin 3 → HalfPath := if 0 ≤ t then w.2.2 else w.2.1

theorem deficit_eq (a : ℝ) (w : TwoSided) (t : ℝ) :
    radialDeficit a w t = condPos 2 a (side w t) (Real.nnabs t) := by
  unfold radialDeficit hat side
  split_ifs with h
  · rw [neg_neg, Real.nnabs_of_nonneg h]
  · rw [neg_neg, ← Real.nnabs_of_nonneg (by linarith : 0 ≤ -t)]
    congr 1
    ext; simp

theorem mp_plus : MeasurePreserving (fun w : TwoSided => w.2.2) twoSided W3 :=
  (measurePreserving_snd (μ := W3) (ν := W3)).comp
    (measurePreserving_snd (μ := wiener) (ν := W3.prod W3))

theorem mp_minus : MeasurePreserving (fun w : TwoSided => w.2.1) twoSided W3 :=
  (measurePreserving_fst (μ := W3) (ν := W3)).comp
    (measurePreserving_snd (μ := wiener) (ν := W3.prod W3))

theorem mp_side (t : ℝ) : MeasurePreserving (fun w : TwoSided => side w t) twoSided W3 := by
  unfold side
  split_ifs
  · exact mp_plus
  · exact mp_minus

/-- The first time of the enlarged window. -/
def startOf (R : ℝ) (k : ℤ) : ℕ := k.natAbs - ⌈R⌉₊

theorem cast_natAbs' (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem start_window {R t : ℝ} {k : ℤ} (ht : |t - k| ≤ R) :
    ((startOf R k : ℕ) : ℝ≥0) ≤ Real.nnabs t ∧ Real.nnabs t ≤ (startOf R k : ℕ) + (2 * ⌈R⌉₊ : ℕ) := by
  have hN : R ≤ ⌈R⌉₊ := Nat.le_ceil R
  have h1 : (startOf R k : ℝ) = max (|(k : ℝ)| - ⌈R⌉₊) 0 := by
    unfold startOf
    rw [← cast_natAbs']
    rcases le_total ⌈R⌉₊ k.natAbs with h | h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.2 (by exact_mod_cast h))]; simp
  have h2 := abs_sub_abs_le_abs_sub t k
  have h3 := abs_sub_abs_le_abs_sub (k : ℝ) t
  rw [abs_sub_comm] at h3
  constructor
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_natCast, Real.coe_nnabs]
    rw [h1]
    exact max_le (by linarith) (abs_nonneg t)
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_natCast, Real.coe_nnabs]
    rw [h1]
    push_cast
    linarith [le_max_left (|(k : ℝ)| - (⌈R⌉₊ : ℝ)) 0]

theorem two_exp (x y : ℝ) : Real.exp (x + y) ≤ Real.exp (2 * x) + Real.exp (2 * y) := by
  rcases le_total x y with h | h
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- The bound of the exponential of the oscillation. -/
def oscBound (a₀ q R : ℝ) (k : ℤ) (w : TwoSided) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal (Real.exp (2 * q * (a₀ * ((2 * ⌈R⌉₊ : ℕ) : ℝ≥0)))) *
    (halfSup ((2 * ⌈R⌉₊ : ℕ) : ℝ≥0) (2 * q * √2) (startOf R k) w.2.2 +
      halfSup ((2 * ⌈R⌉₊ : ℕ) : ℝ≥0) (2 * q * √2) (startOf R k) w.2.1))

theorem exp_diff_le {a₀ q R a : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (ha : a ∈ Icc 0 a₀) {w : TwoSided}
    (h0 : (∀ i, w.2.1 i 0 = 0) ∧ ∀ i, w.2.2 i 0 = 0) (k : ℤ) {t : ℝ} (ht : |t - k| ≤ R) :
    ENNReal.ofReal (Real.exp (q * |radialDeficit a w t - radialDeficit a w k|)) ≤ oscBound a₀ q R k w := by
  set J := startOf R k
  set T : ℝ≥0 := ((2 * ⌈R⌉₊ : ℕ) : ℝ≥0)
  have hk := start_window (R := R) (k := k) (t := k) (by simpa using hR.le)
  have hkt := start_window ht
  have hb : ∀ s : ℝ, (J : ℝ≥0) ≤ Real.nnabs s → Real.nnabs s ≤ J + T →
      ENNReal.ofReal (Real.exp (2 * (q * gapSum a (side w s) J (Real.nnabs s)))) ≤
        ENNReal.ofReal (Real.exp (2 * q * (a₀ * T))) *
          (halfSup T (2 * q * √2) J w.2.2 + halfSup T (2 * q * √2) J w.2.1) := fun s h1 h2 => by
    rw [← mul_assoc]
    refine (exp_gapSum_le (q := 2 * q) (by positivity) ha T (side w s) J h1 h2).trans ?_
    gcongr
    unfold side
    split_ifs
    · exact le_self_add
    · exact le_add_self
  have hd : |radialDeficit a w t - radialDeficit a w k| ≤
      gapSum a (side w t) J (Real.nnabs t) + gapSum a (side w k) J (Real.nnabs k) := by
    rw [deficit_eq, deficit_eq]
    have h1 := abs_condPos_le a (side w t) J (Real.nnabs t)
    have h2 := abs_condPos_le a (side w k) J (Real.nnabs k)
    have hsame : condPos 2 a (side w t) J = condPos 2 a (side w k) J := by
      by_cases hs : side w t = side w k
      · rw [hs]
      · have hJ : J = 0 := by
          have hopp : |(k : ℝ)| ≤ R := by
            by_contra hc
            push Not at hc
            apply hs
            unfold side
            rcases lt_or_ge (k : ℝ) 0 with hk0 | hk0
            · rw [abs_of_neg hk0] at hc
              have := (abs_le.1 ht).2
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
            · rw [abs_of_nonneg hk0] at hc
              have := (abs_le.1 ht).1
              rw [ite_eq_left (by linarith), ite_eq_left hk0]
          have : (k.natAbs : ℝ) ≤ ⌈R⌉₊ := by rw [cast_natAbs']; exact hopp.trans (Nat.le_ceil R)
          exact Nat.sub_eq_zero_of_le (by exact_mod_cast this)
        have hz : ∀ s, condPos 2 a (side w s) ((0 : ℕ) : ℝ≥0) = 0 := fun s => by
          unfold side
          split_ifs
          · simpa using S03S2.condPos_zero h0.2 2 a
          · simpa using S03S2.condPos_zero h0.1 2 a
        rw [hJ, hz, hz]
    rw [hsame] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hd' : q * |radialDeficit a w t - radialDeficit a w k| ≤
      q * gapSum a (side w t) J (Real.nnabs t) + q * gapSum a (side w k) J (Real.nnabs k) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hd hq
  refine (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 hd').trans (two_exp _ _))).trans ?_
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, oscBound, two_mul (ENNReal.ofReal _ * _)]
  have e1 := hb t hkt.1 hkt.2
  have e2 := hb k hk.1 hk.2
  exact add_le_add e1 e2

theorem window_mem {R t : ℝ} {k : ℤ} : t ∈ Icc ((k : ℝ) - R) (k + R) ↔ |t - k| ≤ R := by
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The oscillation** under the exponential. -/
theorem exp_osc_le {a₀ q R a : ℝ} (hq : 0 < q) (hR : 0 < R) (ha : a ∈ Icc 0 a₀) {w : TwoSided}
    (h0 : (∀ i, w.2.1 i 0 = 0) ∧ ∀ i, w.2.2 i 0 = 0) (k : ℤ) :
    ENNReal.ofReal (Real.exp (q * radialOscillation a R w k)) ≤ oscBound a₀ q R k w := by
  rcases eq_or_ne (oscBound a₀ q R k w) ⊤ with hY | hY
  · rw [hY]; exact le_top
  have hY0 : 0 < (oscBound a₀ q R k w).toReal := by
    refine ENNReal.toReal_pos (fun h => ?_) hY
    have := exp_diff_le hq.le hR ha h0 k (t := k) (by simpa using hR.le)
    rw [h] at this
    exact absurd (le_zero_iff.1 this) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hos : radialOscillation a R w k ≤ Real.log (oscBound a₀ q R k w).toReal / q := by
    refine csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h := exp_diff_le hq.le hR ha h0 k (window_mem.1 ht)
    rw [le_div_iff₀ hq, mul_comm, Real.le_log_iff_exp_le hY0]
    exact (ENNReal.ofReal_le_iff_le_toReal hY).1 h
  rw [ENNReal.ofReal_le_iff_le_toReal hY, ← Real.le_log_iff_exp_le hY0, mul_comm]
  exact (le_div_iff₀ hq).1 hos

theorem ae_start : ∀ᵐ w ∂twoSided, (∀ i, w.2.1 i 0 = 0) ∧ ∀ i, w.2.2 i 0 = 0 := by
  filter_upwards [S06O2.ae_goodTwo] with w hw
  exact ⟨fun i => (hw.2.1 i).1, fun i => (hw.2.2 i).1⟩

theorem measurable_oscBound (a₀ q R : ℝ) (k : ℤ) : Measurable (oscBound a₀ q R k) :=
  ((((measurable_halfSup _ _ _).comp mp_plus.measurable).add
    ((measurable_halfSup _ _ _).comp mp_minus.measurable)).const_mul _).const_mul _

/-- **Exponential moments of the window oscillation**, uniformly in the window. -/
theorem osc_moment (a₀ : ℝ) {q R : ℝ} (hq : 0 < q) (hR : 0 < R) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ a ∈ Icc 0 a₀, ∀ k : ℤ,
      ∫⁻ w, ENNReal.ofReal (Real.exp (q * radialOscillation a R w k)) ∂twoSided ≤ M := by
  set T : ℝ≥0 := ((2 * ⌈R⌉₊ : ℕ) : ℝ≥0) with hT
  set L : ℝ≥0∞ := (∫⁻ w, supExp T (2 * q * √2) w ∂wiener) ^ 3 with hL
  have hLt : L ≠ ⊤ := ENNReal.pow_ne_top (lintegral_supExp_ne_top _ _)
  refine ⟨2 * (ENNReal.ofReal (Real.exp (2 * q * (a₀ * T))) * (L + L)), by finiteness, fun a ha k => ?_⟩
  refine (lintegral_mono_ae (ae_start.mono fun w hw => exp_osc_le hq hR ha hw k)).trans (le_of_eq ?_)
  have m1 : Measurable fun w : TwoSided => halfSup T (2 * q * √2) (startOf R k) w.2.2 :=
    (measurable_halfSup _ _ _).comp mp_plus.measurable
  have m2 : Measurable fun w : TwoSided => halfSup T (2 * q * √2) (startOf R k) w.2.1 :=
    (measurable_halfSup _ _ _).comp mp_minus.measurable
  have m3 : Measurable fun w : TwoSided => halfSup T (2 * q * √2) (startOf R k) w.2.2 +
      halfSup T (2 * q * √2) (startOf R k) w.2.1 := m1.add m2
  unfold oscBound
  rw [← hT, lintegral_const_mul _ (m3.const_mul _), lintegral_const_mul _ m3,
    lintegral_add_left m1, mp_plus.lintegral_comp (measurable_halfSup _ _ _),
    mp_minus.lintegral_comp (measurable_halfSup _ _ _), lintegral_halfSup]

/-! ## Measurability -/

theorem measurable_deficit (a t : ℝ) : Measurable fun w : TwoSided => radialDeficit a w t :=
  ((measurable_hat 2 a).comp measurable_prodMk_right).neg

theorem aemeasurable_osc (a : ℝ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    AEMeasurable (fun w => radialOscillation a R w k) twoSided := by
  have hne : Nonempty (Icc ((k : ℝ) - R) (k + R)) := (nonempty_Icc.2 (by linarith)).to_subtype
  let u : ℕ → Icc ((k : ℝ) - R) (k + R) := TopologicalSpace.denseSeq _
  refine ⟨fun w => ⨆ n, |radialDeficit a w (u n) - radialDeficit a w k|,
    Measurable.iSup fun n => ((measurable_deficit a _).sub (measurable_deficit a _)).abs, ?_⟩
  filter_upwards [S06O2.ae_goodTwo] with w hw
  have hc : Continuous fun t : ℝ => |radialDeficit a w t - radialDeficit a w k| :=
    ((S06O2.hat_good a hw).1.neg.sub continuous_const).abs
  have hbdd : BddAbove ((fun t => |radialDeficit a w t - radialDeficit a w k|) '' Icc ((k : ℝ) - R) (k + R)) :=
    (isCompact_Icc.image hc).bddAbove
  have hbdd' : BddAbove (range fun n => |radialDeficit a w (u n) - radialDeficit a w k|) := by
    refine hbdd.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨u n, (u n).2, rfl⟩
  refine le_antisymm (csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_)
    (ciSup_le fun n => le_csSup hbdd ⟨u n, (u n).2, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  have hcl : IsClosed {s : Icc ((k : ℝ) - R) (k + R) | |radialDeficit a w s - radialDeficit a w k| ≤
      ⨆ n, |radialDeficit a w (u n) - radialDeficit a w k|} :=
    isClosed_le (hc.comp continuous_subtype_val) continuous_const
  refine hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq _) ⟨t, ht⟩)
  rintro _ ⟨n, rfl⟩
  exact le_ciSup hbdd' n

/-- The deficit factor and the oscillation factor. -/
def defFactor (a d : ℝ) (k : ℤ) (w : TwoSided) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-d * radialDeficit a w k))
def oscFactor (a C R : ℝ) (k : ℤ) (w : TwoSided) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (C * radialOscillation a R w k))

theorem radialFactor_eq (a d C R : ℝ) (w : TwoSided) (k : ℤ) :
    radialFactor a d C R w k = defFactor a d k w * oscFactor a C R k w := by
  unfold radialFactor defFactor oscFactor
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem measurable_defFactor (a d : ℝ) (k : ℤ) : Measurable (defFactor a d k) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_deficit a k).const_mul _))

theorem aemeasurable_oscFactor (a C : ℝ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    AEMeasurable (oscFactor a C R k) twoSided :=
  ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
    ((aemeasurable_osc a hR k).const_mul _))

theorem aemeasurable_radialFactor (a d C : ℝ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    AEMeasurable (fun w => radialFactor a d C R w k) twoSided := by
  simp only [radialFactor_eq]
  exact (measurable_defFactor a d k).aemeasurable.mul (aemeasurable_oscFactor a C hR k)

end CriticalFK.P123
