import CriticalFK.P1644Fine

/-! P1676: one Cauchy path has no accidental relation between the two values at a jump. No Poisson process is used: a fixed
number is hit with probability 0 for almost every number (Fubini), and all positive numbers are alike by the change of scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1676
open F04 MoT.Lev P143 P1644

variable {μ : Measure SP}

/-- Preimages of sets which are null-measurable for every measure. -/
theorem null_pre {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {φ : X → Y} (hφ : Measurable φ) {E : Set Y}
    (hE : ∀ (ν : Measure Y) [SFinite ν], NullMeasurableSet E ν) (ν : Measure X) [SFinite ν] : NullMeasurableSet (φ ⁻¹' E) ν :=
  (hE (ν.map φ)).preimage ⟨hφ, Measure.AbsolutelyContinuous.rfl⟩

/-- The number `g` is `a` times the value before plus `b` times the value after a jump. -/
def Hit (a b g : ℝ) (w : SP) : Prop := ∃ t, J w.val t ∧ a * Function.leftLim w.val t + b * w.val t = g

theorem hit_countable (a b : ℝ) (w : SP) : {g | Hit a b g w}.Countable := by
  refine ((MoT.S32L4.countable_jumps w.property).image fun t => a * Function.leftLim w.val t + b * w.val t).mono ?_
  rintro g ⟨t, h1, h2⟩
  exact ⟨t, h1, h2⟩

theorem hit_null (a b : ℝ) (ν : Measure (SP × ℝ)) [SFinite ν] : NullMeasurableSet {p : SP × ℝ | Hit a b p.2 p.1} ν := by
  apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν
    (E := {q : (SP × ℝ) × ℝ≥0 | J q.1.1.val q.2 ∧ a * Function.leftLim q.1.1.val q.2 + b * q.1.1.val q.2 = q.1.2})
  exact (meas_J measurable_fst.fst measurable_snd).inter (measurableSet_eq_fun
    (((meas_left measurable_fst.fst measurable_snd).const_mul a).add ((meas_val measurable_fst.fst measurable_snd).const_mul b)) measurable_fst.snd)

/-- One positive number which is not hit. -/
theorem hit_some (hμ : IsC μ) (a b : ℝ) : ∃ g > 0, ∀ᵐ w ∂μ, ¬ Hit a b g w := by
  have := hμ.prob
  have h1 : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), p ∉ {p : SP × ℝ | Hit a b p.2 p.1} :=
    ae_swap (hit_null a b _) (.of_forall fun w => (hit_countable a b w).ae_notMem volume)
  rw [← Measure.prod_swap] at h1
  have h2 : ∀ᵐ g : ℝ, ∀ᵐ w ∂μ, ¬ Hit a b g w := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h1)
  have h3 : ∃ᵐ g : ℝ, 0 < g := by
    rw [frequently_ae_iff]
    change volume (Ioi (0:ℝ)) ≠ 0
    simp
  obtain ⟨g, h4, h5⟩ := (h3.and_eventually h2).exists
  exact ⟨g, h4, h5⟩

theorem dil_scale (c : ℝ≥0) (hc : 0 < c) (w : SP) : Dil (c : ℝ)⁻¹ c w.val (scale c hc w).val :=
  ⟨inv_pos.2 (by exact_mod_cast hc), hc, fun _ => rfl, w.property⟩

theorem hit_pos (hμ : IsC μ) (a b : ℝ) {g : ℝ} (hg : 0 < g) : ∀ᵐ w ∂μ, ¬ Hit a b g w := by
  obtain ⟨g', h1, h2⟩ := hit_some hμ a b
  have hc : 0 < (⟨g / g', (div_pos hg h1).le⟩ : ℝ≥0) := div_pos hg h1
  filter_upwards [(scale_preserving hμ _ hc).quasiMeasurePreserving.ae h2] with w hw
  rintro ⟨t, h3, h4⟩
  have D := dil_scale _ hc w
  set c : ℝ≥0 := ⟨g / g', (div_pos hg h1).le⟩ with hcd
  have hc' : (c : ℝ) = g / g' := rfl
  have e : c * (t / c) = t := mul_div_cancel₀ _ hc.ne'
  refine hw ⟨t / c, ?_, ?_⟩
  · intro h
    rw [D.left, D.eq, e] at h
    exact h3 (mul_left_cancel₀ D.pos.ne' h)
  · rw [D.left, D.eq, e, hc', ← h4]
    have : a * Function.leftLim w.val t + b * w.val t ≠ 0 := by rw [h4]; exact hg.ne'
    field_simp

theorem hit_ne (hμ : IsC μ) (a b : ℝ) {g : ℝ} (hg : g ≠ 0) : ∀ᵐ w ∂μ, ¬ Hit a b g w := by
  rcases lt_or_gt_of_ne hg with h | h
  · filter_upwards [hit_pos hμ (-a) (-b) (neg_pos.2 h)] with w hw
    rintro ⟨t, h1, h2⟩
    exact hw ⟨t, h1, by linarith⟩
  · exact hit_pos hμ a b h

theorem shift_left {q t : ℝ≥0} (h : q < t) (w : SP) : Function.leftLim (shift q w).val (t - q) = Function.leftLim w.val t - w.val q := by
  have h0 := shift_Val h w (.inr rfl)
  have := leftNeBot (tsub_pos_of_lt h)
  refine tendsto_nhds_unique ((shift q w).property.tendsto_nhdsLT_leftLim (t - q)) ?_
  have hqt : q + (t - q) = t := add_tsub_cancel_of_le h.le
  have h5 : Tendsto (fun u => q + u) (𝓝[<] (t - q)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h8 := (show Continuous fun u : ℝ≥0 => q + u by fun_prop).tendsto (t - q)
      rw [hqt] at h8
      exact h8.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact lt_tsub_iff_left.1 (show u < t - q from hu)
  exact ((w.property.tendsto_nhdsLT_leftLim t).comp h5).sub_const (w.val q)

theorem shift_at {q t : ℝ≥0} (h : q < t) (w : SP) : (shift q w).val (t - q) = w.val t - w.val q := by
  rw [shift_val, add_tsub_cancel_of_le h.le]

theorem jump_pos {w : SP} {t : ℝ≥0} (h : J w.val t) : 0 < t := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | h0
  · exact absurd (leftLim_zero _) h
  · exact h0

theorem hit_after (hμ : IsC μ) {a b : ℝ} (hs : a + b ≠ 0) {q : ℝ≥0} (hq : 0 < q) :
    ∀ᵐ w ∂μ, ∀ t, q < t → J w.val t → a * Function.leftLim w.val t + b * w.val t ≠ 0 := by
  let φ : SP × SP → SP × ℝ := fun x => (x.2, -((a + b) * x.1.val q))
  have hφ : Measurable φ := measurable_snd.prodMk (((measurable_eval _).comp measurable_fst).const_mul _).neg
  have h1 : ∀ᵐ w ∂μ, (stopS q w, shift q w) ∉ φ ⁻¹' {p : SP × ℝ | Hit a b p.2 p.1} := by
    refine split_ae hμ q (fun ν _ => null_pre hφ (fun ν _ => hit_null a b ν) ν) ?_
    · filter_upwards [value_ne hμ hq 0] with w hw
      have h2 : (stopS q w).val q ≠ 0 := by rw [stopS_val, min_self]; exact hw
      exact hit_ne hμ a b (neg_ne_zero.2 (mul_ne_zero hs h2))
  filter_upwards [h1] with w hw t ht h2 h3
  refine hw ⟨t - q, fun h => h2 ?_, ?_⟩
  · rw [shift_left ht, shift_at ht] at h
    linarith
  · change _ = -((a + b) * w.val (min q q))
    rw [shift_left ht, shift_at ht, min_self]
    linarith

/-- **The two values at a jump satisfy no fixed relation.** -/
theorem hit_none (hμ : IsC μ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (g : ℝ) : ∀ᵐ w ∂μ, ¬ Hit a b g w := by
  by_cases hg : g = 0
  swap
  · exact hit_ne hμ a b hg
  subst hg
  by_cases hs : a + b = 0
  · refine .of_forall fun w => ?_
    rintro ⟨t, h1, h2⟩
    have hb : b = -a := by linarith
    subst hb
    have ha : a ≠ 0 := hab.elim id fun h => neg_ne_zero.1 h
    exact h1 (mul_left_cancel₀ ha (by linarith))
  have h1 : ∀ᵐ w ∂μ, ∀ n : ℕ, ∀ t, 1 / ((n : ℝ≥0) + 1) < t → J w.val t → a * Function.leftLim w.val t + b * w.val t ≠ 0 :=
    ae_all_iff.2 fun n => hit_after hμ hs (by positivity)
  filter_upwards [h1] with w hw
  rintro ⟨t, h2, h3⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ≥0) (jump_pos h2)
  exact hw n t hn h2 h3

/-- A relation at any positive time forces the coefficients to cancel at a time without jump. -/
theorem rel_none (hμ : IsC μ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (g : ℝ) :
    ∀ᵐ w ∂μ, ∀ t, 0 < t → a * Function.leftLim w.val t + b * w.val t = g → a + b = 0 ∧ ¬ J w.val t := by
  have h2 : ∀ᵐ w ∂μ, a + b ≠ 0 → ∀ t, 0 < t → w.val t ≠ g / (a + b) := by
    by_cases hg : g / (a + b) = 0
    · filter_upwards [no_return hμ] with w hw _ t ht h
      exact hw t ht (.inl (h.trans hg))
    · filter_upwards [avoid_level hμ hg] with w hw _ t _ h
      exact hw t (.inl h)
  filter_upwards [hit_none hμ hab g, h2] with w h3 h4 t ht h
  have hj : ¬ J w.val t := fun hj => h3 ⟨t, hj, h⟩
  refine ⟨?_, hj⟩
  by_contra hs
  refine h4 hs t ht ?_
  rw [show Function.leftLim w.val t = w.val t from not_not.1 hj] at h
  rw [eq_div_iff hs]; linarith

/-- A two-sided local minimum. -/
def LMin (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  (BackAt f t (f t) ∧ FwdAt f t (f t)) ∨ (BackAt f t (Function.leftLim f t) ∧ FwdAt f t (Function.leftLim f t))

/-- The special times of one path. -/
def Sp (F : Set ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := t ∈ F ∨ J f t ∨ LMin f t

theorem lmin_countable (hμ : IsC μ) : ∀ᵐ w ∂μ, {t | LMin w.val t}.Countable := by
  filter_upwards [no_revisit hμ] with w hw
  have h1 : (⋃ h ∈ {h | ∃ s, Spec w.val s h}, {t | Spec w.val t h}).Countable :=
    (spec_countable w).biUnion fun h _ => Set.Subsingleton.countable fun s hs t ht => by
      rcases lt_trichotomy s t with h1 | h1 | h1
      · exact absurd ht.1 (hw s t h h1 hs)
      · exact h1
      · exact absurd hs.1 (hw t s h h1 ht)
  refine h1.mono fun t ht => ?_
  obtain ⟨h, hs⟩ : ∃ h, Spec w.val t h := ht.elim (fun h => ⟨_, .inl rfl, .inr (.inr h)⟩) fun h => ⟨_, .inr rfl, .inr (.inr h)⟩
  exact mem_iUnion₂.2 ⟨h, ⟨t, hs⟩, hs⟩

theorem sp_countable (hμ : IsC μ) {F : Set ℝ≥0} (hF : F.Countable) : ∀ᵐ w ∂μ, {t | Sp F w.val t}.Countable := by
  filter_upwards [lmin_countable hμ] with w hw
  exact hF.union ((MoT.S32L4.countable_jumps w.property).union hw)

theorem meas_Sp {X : Type*} [MeasurableSpace X] {F : Set ℝ≥0} (hF : F.Countable) {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0}
    (ht : Measurable t) : MeasurableSet {x | Sp F (w x).val (t x)} :=
  (ht hF.measurableSet).union ((meas_J hw ht).union
    (((meas_back hw ht (meas_val hw ht)).inter (meas_fwd hw ht (meas_val hw ht))).union
      ((meas_back hw ht (meas_left hw ht)).inter (meas_fwd hw ht (meas_left hw ht)))))

end CriticalFK.P1676
#print axioms CriticalFK.P1676.rel_none
#print axioms CriticalFK.P1676.sp_countable
