import CriticalFK.P143Dips
import CriticalFK.P34Maximal

/-! # P143, part 18. The path does not stay above its value after a jump -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

/-- The path stays above `-θ` on the grid of mesh `σ`, up to step `m`. -/
def nearStay (σ : ℝ≥0) (m : ℕ) (θ : ℝ) : Set SP := {w | ∀ j ≤ m, -θ ≤ w.val (pt σ j)}

lemma measurable_nearStay (σ : ℝ≥0) (m : ℕ) (θ : ℝ) : MeasurableSet (nearStay σ m θ) := by
  have : nearStay σ m θ = ⋂ j : ℕ, ⋂ _ : j ≤ m, {w : SP | -θ ≤ w.val (pt σ j)} := by
    ext w; simp [nearStay]
  rw [this]
  exact .iInter fun j => .iInter fun _ => measurableSet_le measurable_const (measurable_eval _)

/-- Some step of the grid is larger than `η`, and afterwards the path stays above the new value. -/
def bigStep (τ σ : ℝ≥0) (m K : ℕ) (η θ : ℝ) : Set SP := ⋃ k ∈ Finset.range K,
  {w | η < |w.val (pt τ (k + 1)) - w.val (pt τ k)|} ∩ shift (pt τ (k + 1)) ⁻¹' nearStay σ m θ

lemma step_tail (hμ : IsC μ) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    μ {w | η < |w.val (pt τ (k + 1)) - w.val (pt τ k)|} ≤ ENNReal.ofReal (8 * τ / η) := by
  have hl := incr_law hμ (pt_mono τ (Nat.le_succ k))
  rw [pt_sub τ (Nat.le_succ k), show k.succ - k = 1 by omega, show pt τ 1 = τ by simp [pt]] at hl
  have hm : MeasurableSet {x : ℝ | η < |x|} := measurableSet_lt measurable_const measurable_id.abs
  refine (hl.measure_eq hm).le.trans ?_
  have := hμ.prob
  have h := P34.cauchy_tail (cauchyTimeScale τ) hη
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ?_
  have e : ((cauchyTimeScale τ : ℝ≥0) : ℝ) = Real.pi / 2 * τ := rfl
  rw [e]
  gcongr ?_ / _
  nlinarith [Real.pi_lt_four, τ.coe_nonneg]

lemma bigStep_le (hμ : IsC μ) {σ : ℝ≥0} {m K : ℕ} {η θ : ℝ} (hη : 0 < η) :
    μ (bigStep τ σ m K η θ) ≤ ENNReal.ofReal (K * (8 * τ / η)) * μ (nearStay σ m θ) := by
  calc _ ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal (8 * τ / η) * μ (nearStay σ m θ) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [past_future hμ (d := pt τ (k + 1)) ?_ (measurable_nearStay σ m θ)]
        · exact mul_le_mul_left (step_tail hμ hη k) _
        · have hf : Measurable[past μ (pt τ (k + 1))]
              (fun w : SP => w.val (pt τ (k + 1)) - w.val (pt τ k)) :=
            (past_eval hμ le_rfl).sub (past_eval hμ (pt_mono τ (Nat.le_succ k)))
          exact hf (measurableSet_lt measurable_const measurable_id.abs : MeasurableSet {x : ℝ | η < |x|})
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- After a jump of size more than `η` before time `M` the path stays above its value for `d`. -/
def badJump (M : ℕ) (η : ℝ) (d : ℝ≥0) : Set SP := {w | ∃ t : ℝ≥0, 0 < t ∧ t < M ∧
  η < |w.val t - Function.leftLim w.val t| ∧ ∀ r, t ≤ r → r < t + d → w.val t ≤ w.val r}

lemma badJump_step {M : ℕ} {η θ : ℝ} {d σ : ℝ≥0} {m : ℕ} (hθ : 0 < θ) (hσ : pt σ m < d)
    {w : SP} (hw : w ∈ badJump M η d) : ∀ᶠ N : ℕ in atTop,
      w ∈ bigStep (1 / ((N : ℝ≥0) + 1)) σ m (M * (N + 1)) η θ := by
  obtain ⟨t, ht0, htM, hj, hr⟩ := hw
  have hτ : ∀ N : ℕ, 0 < 1 / ((N : ℝ≥0) + 1) := fun N => by positivity
  have htz : Tendsto (fun N : ℕ => 1 / ((N : ℝ≥0) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  -- the cell `(k/(N+1), (k+1)/(N+1)]` which contains `t`
  have hk : ∀ N : ℕ, ∃ k, pt (1 / ((N : ℝ≥0) + 1)) k < t ∧ t ≤ pt (1 / ((N : ℝ≥0) + 1)) (k + 1) := by
    intro N
    have h1 : 0 < ⌈t / (1 / ((N : ℝ≥0) + 1))⌉₊ := Nat.ceil_pos.2 (div_pos ht0 (hτ N))
    refine ⟨⌈t / (1 / ((N : ℝ≥0) + 1))⌉₊ - 1, ?_, ?_⟩
    · exact (lt_div_iff₀ (hτ N)).1 (Nat.lt_ceil.1 (by omega))
    · rw [Nat.sub_add_cancel h1]
      exact (div_le_iff₀ (hτ N)).1 (Nat.le_ceil _)
  choose k hk1 hk2 using hk
  have hstep : ∀ N : ℕ, pt (1 / ((N : ℝ≥0) + 1)) (k N + 1) =
      pt (1 / ((N : ℝ≥0) + 1)) (k N) + 1 / ((N : ℝ≥0) + 1) := fun N => by
    rw [pt_add]; congr 1; rw [pt]; simp
  have lim2 : Tendsto (fun N : ℕ => pt (1 / ((N : ℝ≥0) + 1)) (k N + 1)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun N : ℕ => t + 1 / ((N : ℝ≥0) + 1)) ?_ hk2 fun N => ?_
    · simpa using htz.const_add t
    · change pt _ (k N + 1) ≤ _
      rw [hstep]; exact add_le_add (hk1 N).le le_rfl
  have lim1 : Tendsto (fun N : ℕ => pt (1 / ((N : ℝ≥0) + 1)) (k N)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => t - 1 / ((N : ℝ≥0) + 1)) ?_ tendsto_const_nhds (fun N => ?_)
      fun N => (hk1 N).le
    · simpa using (tendsto_const_nhds (x := t)).sub htz
    · change _ ≤ pt _ (k N)
      rw [tsub_le_iff_right, ← hstep]; exact hk2 N
  have v1 : Tendsto (fun N : ℕ => w.val (pt (1 / ((N : ℝ≥0) + 1)) (k N))) atTop
      (𝓝 (Function.leftLim w.val t)) :=
    (w.property.tendsto_nhdsLT_leftLim t).comp (tendsto_nhdsWithin_iff.2 ⟨lim1, .of_forall hk1⟩)
  have v2 : Tendsto (fun N : ℕ => w.val (pt (1 / ((N : ℝ≥0) + 1)) (k N + 1))) atTop (𝓝 (w.val t)) := by
    have h1 : Tendsto w.val (𝓝[≥] t) (𝓝 (w.val t)) :=
      (continuousWithinAt_Ioi_iff_Ici.1 (w.property.isRightContinuous t)).tendsto
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨lim2, .of_forall hk2⟩)
  have hu : t < t + (d - pt σ m) := lt_add_of_pos_right _ (tsub_pos_of_lt hσ)
  filter_upwards [((v2.sub v1).abs).eventually_const_lt hj,
    v2.eventually_lt_const (lt_add_of_pos_right (w.val t) hθ),
    lim2.eventually_lt_const hu] with N e1 e2 e3
  refine mem_iUnion₂.2 ⟨k N, Finset.mem_range.2 ?_, e1, fun j hj' => ?_⟩
  · have h1 : pt (1 / ((N : ℝ≥0) + 1)) (k N) < pt (1 / ((N : ℝ≥0) + 1)) (M * (N + 1)) := by
      refine (hk1 N).trans (htM.trans_eq ?_)
      rw [pt]; push_cast
      field_simp
    exact (pt_strictMono (hτ N)).lt_iff_lt.1 h1
  · rw [shift_val]
    have h1 := hr (pt (1 / ((N : ℝ≥0) + 1)) (k N + 1) + pt σ j) ((hk2 N).trans le_self_add) (by
      calc _ ≤ pt (1 / ((N : ℝ≥0) + 1)) (k N + 1) + pt σ m := add_le_add le_rfl (pt_mono σ hj')
        _ < t + (d - pt σ m) + pt σ m := add_lt_add_left e3 _
        _ = _ := by rw [add_assoc, tsub_add_cancel_of_le hσ.le])
    linarith

lemma badJump_null (hμ : IsC μ) (M : ℕ) {η : ℝ} (hη : 0 < η) {d : ℝ≥0} (hd : 0 < d) :
    μ (badJump M η d) = 0 := by
  have := hμ.prob
  set C := ENNReal.ofReal (M * (8 / η)) with hC
  have hb : ∀ (m : ℕ) (σ : ℝ≥0), pt σ m < d → ∀ θ : ℝ, 0 < θ →
      μ (badJump M η d) ≤ C * μ (nearStay σ m θ) := by
    intro m σ hσ θ hθ
    let Z : ℕ → Set SP := fun N₀ => ⋂ N ≥ N₀, bigStep (1 / ((N : ℝ≥0) + 1)) σ m (M * (N + 1)) η θ
    have h1 : badJump M η d ⊆ ⋃ N₀, Z N₀ := by
      intro w hw
      obtain ⟨N₀, h⟩ := eventually_atTop.1 (badJump_step hθ hσ hw)
      exact mem_iUnion.2 ⟨N₀, mem_iInter₂.2 h⟩
    have h2 : Monotone Z := fun a b hab =>
      biInter_subset_biInter_left fun N (hN : b ≤ N) => hab.trans hN
    refine (measure_mono h1).trans ?_
    rw [h2.measure_iUnion]
    refine iSup_le fun N₀ => (measure_mono (iInter₂_subset N₀ le_rfl)).trans
      ((bigStep_le hμ hη).trans (le_of_eq ?_))
    rw [hC]
    congr 2
    push_cast
    field_simp
  have hb2 : ∀ (m : ℕ) (σ : ℝ≥0), 0 < σ → pt σ m < d → μ (badJump M η d) ≤ C * stayP μ m := by
    intro m σ hσ0 hσ
    rw [← stay_scale hμ hσ0]
    have h1 : Tendsto (fun i : ℕ => μ (nearStay σ m (1 / ((i : ℝ) + 1)))) atTop
        (𝓝 (μ (⋂ i : ℕ, nearStay σ m (1 / ((i : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop
        (fun i => (measurable_nearStay σ m _).nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩
      intro a b hab w hw j hj
      refine le_trans (neg_le_neg ?_) (hw j hj)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    have h2 : ⋂ i : ℕ, nearStay σ m (1 / ((i : ℝ) + 1)) ⊆ stay σ m := by
      intro w hw j hj
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
      have := mem_iInter.1 hw i j hj
      linarith
    refine (ge_of_tendsto (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top))
      (.of_forall fun i => hb m σ hσ _ (by positivity))).trans ?_
    exact mul_le_mul_right (measure_mono h2) _
  have hC0 : C ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases eq_or_ne C 0 with h0 | h0
  · have := hb2 0 d hd (by rw [pt_zero]; exact hd)
    rw [h0, zero_mul] at this
    exact nonpos_iff_eq_zero.1 this
  · have h3 : C⁻¹ * μ (badJump M η d) = 0 := by
      apply stayP_small hμ
      intro m
      have hσ : pt (d / ((m : ℝ≥0) + 1)) m < d := by
        rw [pt, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self m) hd
      have h := hb2 m (d / ((m : ℝ≥0) + 1)) (by positivity) hσ
      calc _ ≤ C⁻¹ * (C * stayP μ m) := mul_le_mul_right h _
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hC0, one_mul]
    exact (mul_eq_zero.1 h3).resolve_left (ENNReal.inv_ne_zero.2 hC0)

/-- **No record to the right with the value after a jump.** -/
theorem jump_fwd (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ t, Function.leftLim w.val t ≠ w.val t →
    ¬ FwdAt w.val t (w.val t) := by
  have h1 : ∀ᵐ w ∂μ, ∀ M i j : ℕ, w ∉ badJump M (1 / ((i : ℝ) + 1)) (1 / ((j : ℝ≥0) + 1)) := by
    simp only [ae_all_iff]
    exact fun M i j => measure_eq_zero_iff_ae_notMem.1 (badJump_null hμ M (by positivity) (by positivity))
  filter_upwards [h1] with w hw t hj hf
  have ht : 0 < t := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
    · subst h; exact absurd (leftLim_zero _) hj
    · exact h
  obtain ⟨s, hs, hr⟩ := hf
  obtain ⟨M, hM⟩ := exists_nat_gt t
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hj.symm))
  obtain ⟨j, hj'⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hs)
  refine hw M i j ⟨t, ht, hM, hi, fun r h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]
  · exact hr r ⟨h, h2.trans (lt_tsub_iff_left.1 hj')⟩

/-- **No record to the left with the value before a jump.** -/
theorem jump_back (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ t, Function.leftLim w.val t ≠ w.val t →
    ¬ BackAt w.val t (Function.leftLim w.val t) := by
  have h1 : ∀ᵐ w ∂μ, ∀ M : ℕ, ∀ t, Function.leftLim (back M w).val t ≠ (back M w).val t →
      ¬ FwdAt (back M w).val t ((back M w).val t) :=
    ae_all_iff.2 fun M => (back_preserving hμ M).quasiMeasurePreserving.ae (jump_fwd hμ)
  filter_upwards [h1] with w hw t hj hf
  have ht : 0 < t := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
    · subst h; exact absurd (leftLim_zero _) hj
    · exact h
  obtain ⟨s, hs, hr⟩ := hf
  obtain ⟨M, hM⟩ := exists_nat_gt t
  have h2 : (M : ℝ≥0) - t < M := tsub_lt_self (ht.trans hM) ht
  have e1 : (back M w).val (M - t) = Function.leftLim w.val t - w.val M := by
    rw [back_val h2, back_sub hM.le]
  have e2 : Function.leftLim (back M w).val (M - t) = w.val t - w.val M := by
    rw [back_leftLim (tsub_pos_of_lt hM) tsub_le_self, back_sub hM.le]
  refine hw M (M - t) (by rw [e1, e2]; intro h; apply hj; linarith) ?_
  refine ⟨M - s, tsub_lt_tsub_left_of_le hM.le hs, ?_⟩
  rw [e1]
  exact back_ge hM.le w hr

end CriticalFK.P143
