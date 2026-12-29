import CriticalFK.P33Tail
import CriticalFK.P33Power
import MoT.Pf.S27_F1b

/-! Maximal inequality of the unconditioned walk for short times. -/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

/-- The word is a prefix of an infinite independent sequence. -/
lemma word_restrict (h : LogTail w) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => moveLaw w)).map (fun ω (i : Fin n) => ω i) = wordLaw w n := by
  have := h.isProbabilityMeasure_move
  have e := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => moveLaw w)
    (f := fun i : Fin n => (i : ℕ)) Fin.val_injective
  rw [e, Measure.infinitePi_eq_pi]; rfl

lemma integral_seq (h : LogTail w) (i : ℕ) (g : S08.RawMove → ℝ) :
    ∫ ω, g (ω i) ∂Measure.infinitePi (fun _ : ℕ => moveLaw w) = ∫ a, g a ∂moveLaw w := by
  have := h.isProbabilityMeasure_move
  have e := Measure.infinitePi_map_eval (fun _ : ℕ => moveLaw w) i
  conv_rhs => rw [← e]
  rw [integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

lemma centred_sq (h : LogTail w) {P : ℝ} (hP : 0 < P) (s : F14.Side) :
    ∫ a, (trunc P s a - ∫ a, trunc P s a ∂moveLaw w) ^ 2 ∂moveLaw w ≤
      P ^ 2 * ∫ a, cap P a ∂moveLaw w := by
  have := h.isProbabilityMeasure_move
  have hm : ∀ f : S08.RawMove → ℝ, AEStronglyMeasurable f (moveLaw w) :=
    fun f => (measurable_of_countable f).aestronglyMeasurable
  have h1 : Integrable (trunc P s) (moveLaw w) :=
    Integrable.of_bound (C := P) (hm _) (Eventually.of_forall fun a => trunc_abs hP s a)
  have h2 : Integrable (fun a => trunc P s a ^ 2) (moveLaw w) :=
    ((integrable_cap h P).const_mul (P ^ 2)).mono' (hm _) (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact trunc_sq hP s a)
  set b := ∫ a, trunc P s a ∂moveLaw w with hb
  have e : ∫ a, (trunc P s a - b) ^ 2 ∂moveLaw w = ∫ a, trunc P s a ^ 2 ∂moveLaw w - b ^ 2 := by
    have : ∀ a, (trunc P s a - b) ^ 2 = trunc P s a ^ 2 - (2 * b * trunc P s a - b ^ 2) :=
      fun a => by ring
    simp only [this]
    have h3 : Integrable (fun a => 2 * b * trunc P s a) (moveLaw w) := h1.const_mul _
    have h4 : Integrable (fun _ : S08.RawMove => b ^ 2) (moveLaw w) := integrable_const _
    have h5 : Integrable (fun a => 2 * b * trunc P s a - b ^ 2) (moveLaw w) := h3.sub h4
    rw [integral_sub h2 h5, integral_sub h3 h4, integral_const_mul, ← hb]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [e, ← integral_const_mul]
  have := integral_mono h2 ((integrable_cap h P).const_mul (P ^ 2)) (fun a => trunc_sq hP s a)
  linarith [sq_nonneg b]

/-- Kolmogorov's inequality for one truncated coordinate. -/
lemma trunc_max (h : LogTail w) {P : ℝ} (hP : 0 < P) (s : F14.Side) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : n * |∫ a, trunc P s a ∂moveLaw w| ≤ a) :
    wordLaw w n {v | ∃ j ≤ n, 2 * a ≤ |∑ i : Fin n, if i.val < j then trunc P s (v i) else 0|} ≤
      ENNReal.ofReal (n * (P ^ 2 * ∫ a, cap P a ∂moveLaw w) / a ^ 2) := by
  have := h.isProbabilityMeasure_move
  set b := ∫ a, trunc P s a ∂moveLaw w with hbdef
  let Y : ℕ → (ℕ → S08.RawMove) → ℝ := fun i ω => trunc P s (ω i) - b
  have hg : Measurable (fun a : S08.RawMove => trunc P s a - b) := measurable_of_countable _
  have hY : ∀ i, Measurable (Y i) := fun i => hg.comp (measurable_pi_apply i)
  have hbb : ∀ i ω, ‖Y i ω‖ ≤ P + |b| := fun i ω =>
    (abs_sub _ _).trans (add_le_add_left (trunc_abs hP s _) _)
  have hi : iIndepFun Y (Measure.infinitePi (fun _ : ℕ => moveLaw w)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => moveLaw w) (X := fun _ a => trunc P s a - b)
      (fun _ => hg)
  have h2 : ∀ i, MemLp (Y i) 2 (Measure.infinitePi (fun _ : ℕ => moveLaw w)) := fun i =>
    MemLp.of_bound (hY i).aestronglyMeasurable (P + |b|) (Eventually.of_forall (hbb i))
  have h0 : ∀ i, ∫ ω, Y i ω ∂Measure.infinitePi (fun _ : ℕ => moveLaw w) = 0 := fun i => by
    rw [integral_seq h i (fun a => trunc P s a - b), integral_sub
      (Integrable.of_bound (C := P) (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun a => trunc_abs hP s a)) (integrable_const _), ← hbdef]
    simp
  have hK := MoT.Pf.S27_F1.kolmogorov hY hi h2 h0 ha n
  rw [← word_restrict h, Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet]
  refine (measure_mono ?_).trans (hK.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨j, hj, hv⟩
    refine ⟨j, hj, ?_⟩
    have e : ∑ i : Fin n, (if i.val < j then trunc P s (ω i) else 0) =
        ∑ i ∈ Finset.range j, trunc P s (ω i) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then trunc P s (ω i) else 0) n,
        ← Finset.sum_filter]
      congr 1
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hv' : 2 * a ≤ |∑ i ∈ Finset.range j, trunc P s (ω i)| := by rw [← e]; exact hv
    have e2 : ∑ i ∈ Finset.range j, Y i ω = ∑ i ∈ Finset.range j, trunc P s (ω i) - j * b := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e2]
    have h3 : |(j : ℝ) * b| ≤ a := by
      rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg b)).trans hb
    have := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range j, trunc P s (ω i)) (j * b)
    linarith
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
    calc _ ≤ ∑ i ∈ Finset.range n, P ^ 2 * ∫ a, cap P a ∂moveLaw w :=
          Finset.sum_le_sum fun i _ => by
            rw [integral_seq h i (fun a => (trunc P s a - b) ^ 2)]
            exact centred_sq h hP s
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma big_jump (h : LogTail w) {P : ℝ} (hP : 0 < P) (n : ℕ) :
    wordLaw w n {v | ∃ i, P < |((v i).2 : ℝ)|} ≤ ENNReal.ofReal (n * ∫ a, cap P a ∂moveLaw w) := by
  have := h.isProbabilityMeasure_move
  have h1 : moveLaw w {a | P < |(a.2 : ℝ)|} ≤ ENNReal.ofReal (∫ a, cap P a ∂moveLaw w) := by
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := moveLaw w) (f := cap P)
      (Eventually.of_forall (cap_nonneg P)) (integrable_cap h P) 1
    rw [one_mul] at h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (moveLaw w) {a | P < |(a.2 : ℝ)|})]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2)
    exact measureReal_mono (fun a ha => (cap_large hP ha).ge)
  have e : {v : Fin n → S08.RawMove | ∃ i, P < |((v i).2 : ℝ)|} =
      ⋃ i, Function.eval i ⁻¹' {a | P < |(a.2 : ℝ)|} := by ext v; simp
  rw [e]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have h3 : ∀ i : Fin n, wordLaw w n (Function.eval i ⁻¹' {a | P < |(a.2 : ℝ)|}) ≤
      ENNReal.ofReal (∫ a, cap P a ∂moveLaw w) := fun i => by
    unfold wordLaw
    rw [(measurePreserving_eval (fun _ : Fin n => moveLaw w) i).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact h1
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma wordVector_trunc {P : ℝ} {n : ℕ} {v : Fin n → S08.RawMove}
    (hv : ∀ i, |((v i).2 : ℝ)| ≤ P) (j : ℕ) :
    S08.wordVector v j = (∑ i : Fin n, if i.val < j then trunc P .left (v i) else 0,
      ∑ i : Fin n, if i.val < j then trunc P .right (v i) else 0) := by
  unfold S08.wordVector
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hv i
    split_ifs
    · rcases hvi : v i with ⟨s, d⟩
      rw [hvi] at this
      cases s <;> simp_all [S08.rawVector, trunc]
    · rfl
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hv i
    split_ifs
    · rcases hvi : v i with ⟨s, d⟩
      rw [hvi] at this
      cases s <;> simp_all [S08.rawVector, trunc]
    · rfl

theorem walk_short_oscillation (h : LogTail w) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ≤ δ →
      wordLaw w n {v | ∃ j ≤ n, ε * P < ‖S08.wordVector v j‖} < ENNReal.ofReal η := by
  obtain ⟨P₁, H1⟩ := h.integral_cap_le
  obtain ⟨C, hC, H2⟩ := h.trunc_mean
  have hpi := Real.pi_pos
  set δ : ℝ := η / (80 * Real.pi ^ 2 * (1 + 8 / ε ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, max P₁ (Real.exp (C * δ * Real.pi ^ 2 / ε)), hδ0, fun P hP h1 n hn => ?_⟩
  have hP0 : 0 < P := by linarith
  have hL := Real.log_pos h1
  have hL2 : C * δ * Real.pi ^ 2 / ε ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).2 ((le_max_right _ _).trans hP)
  set q := ∫ a, cap P a ∂moveLaw w with hq
  have hq0 : 0 ≤ q := integral_nonneg (cap_nonneg P)
  have hq1 : q ≤ 80 * (Real.log P / P) := H1 P ((le_max_left _ _).trans hP) h1
  have hn1 : (n : ℝ) ≤ δ * (Real.pi ^ 2 / 2 * P / Real.log P) := by
    unfold duration at hn
    rwa [div_le_iff₀ (peelingTime_pos h1)] at hn
  have hnq : n * q ≤ 40 * Real.pi ^ 2 * δ := by
    calc n * q ≤ (δ * (Real.pi ^ 2 / 2 * P / Real.log P)) * (80 * (Real.log P / P)) := by gcongr
      _ = _ := by field_simp; ring
  set a := ε * P / 2 with ha
  have ha0 : 0 < a := by positivity
  have hb : ∀ s, n * |∫ a, trunc P s a ∂moveLaw w| ≤ a := fun s => by
    calc _ ≤ (δ * (Real.pi ^ 2 / 2 * P / Real.log P)) * C := by gcongr; exact H2 P hP0 s
      _ = (C * δ * Real.pi ^ 2) * P / 2 / Real.log P := by ring
      _ ≤ (Real.log P * ε) * P / 2 / Real.log P := by
          rw [div_le_iff₀ hε] at hL2
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hL2 hP0.le) two_pos.le) hL.le
      _ = a := by rw [ha]; field_simp
  let E : F14.Side → Set (Fin n → S08.RawMove) := fun s =>
    {v | ∃ j ≤ n, 2 * a ≤ |∑ i : Fin n, if i.val < j then trunc P s (v i) else 0|}
  have hsub : {v : Fin n → S08.RawMove | ∃ j ≤ n, ε * P < ‖S08.wordVector v j‖} ⊆
      {v | ∃ i, P < |((v i).2 : ℝ)|} ∪ (E .left ∪ E .right) := by
    rintro v ⟨j, hj, hv⟩
    by_cases hbig : ∃ i, P < |((v i).2 : ℝ)|
    · exact Or.inl hbig
    · push Not at hbig
      refine Or.inr ?_
      rw [wordVector_trunc hbig, Prod.norm_def, lt_max_iff] at hv
      have h2a : 2 * a = ε * P := by rw [ha]; ring
      rcases hv with hv | hv
      · exact Or.inl ⟨j, hj, by rw [h2a]; exact hv.le⟩
      · exact Or.inr ⟨j, hj, by rw [h2a]; exact hv.le⟩
  have hx0 : 0 ≤ n * (P ^ 2 * q) / a ^ 2 := by positivity
  refine (measure_mono hsub).trans_lt (((measure_union_le _ _).trans (add_le_add (big_jump h hP0 n)
    ((measure_union_le _ _).trans (add_le_add (trunc_max h hP0 .left n ha0 (hb _))
      (trunc_max h hP0 .right n ha0 (hb _)))))).trans_lt ?_)
  rw [← hq, ← ENNReal.ofReal_add hx0 hx0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
  have e : n * q + (n * (P ^ 2 * q) / a ^ 2 + n * (P ^ 2 * q) / a ^ 2) = n * q * (1 + 8 / ε ^ 2) := by
    rw [ha]; field_simp; ring
  rw [e]
  calc _ ≤ 40 * Real.pi ^ 2 * δ * (1 + 8 / ε ^ 2) := by gcongr
    _ = η / 2 := by rw [hδ]; field_simp; ring
    _ < η := half_lt_self hη

end CriticalFK.P33
