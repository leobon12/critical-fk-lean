import CriticalFK.P456Res

/-! # P456. Almost all pieces are good: the beads have different durations -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP}

/-- The duration has no atoms. -/
lemma no_atom (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (s : ℝ) : ∀ᵐ e ∂BB μ, e.1.2 ≠ s := by
  have mS : MeasurableSet {p : ℝ × ℝ | p.2 = s} := measurableSet_eq_fun measurable_snd measurable_const
  have h3 := len_law h1 h2 hμ hm (G := {p : ℝ × ℝ | p.2 = s}.indicator 1) (measurable_one.indicator mS)
  have h4 : ∀ᵐ p : ℝ × ℝ ∂volume.restrict S41.quadrant, p.2 ≠ s := by
    refine ae_restrict_of_ae ?_
    have h5 : ∀ᵐ x : ℝ, x ≠ s := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae h5
  have h6 : ∫⁻ p in S41.quadrant, n1 p.1 p.2 * {p : ℝ × ℝ | p.2 = s}.indicator 1 p = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (h4.mono fun p hp => ?_)
    dsimp only
    rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 = s} from hp), mul_zero]; rfl
  rw [h6, mul_zero] at h3
  have m1 : Measurable fun e : E => {p : ℝ × ℝ | p.2 = s}.indicator (1 : ℝ × ℝ → ℝ≥0∞) e.1 := (measurable_one.indicator mS).comp measurable_fst
  filter_upwards [(lintegral_eq_zero_iff m1).1 h3] with e he hs
  rw [indicator_of_mem (show e.1 ∈ {p : ℝ × ℝ | p.2 = s} from hs)] at he
  exact one_ne_zero he

/-- The beads of the first piece have another duration than the second one. -/
def Sd : Set (E × (ℝ × E) × E) := ⋂ n, {p | (en p.1.2 n).elim True fun d => (exc d p.1.2).2.1.2 ≠ p.2.1.2.1.2}

lemma measSet_Sd : MeasurableSet Sd := by
  refine .iInter fun n => ?_
  have m1 : Measurable fun q : (E × (ℝ × E) × E) × ℝ≥0 => (exc q.2 q.1.1.2).2.1.2 := by
    have := meas_exc (X := (E × (ℝ × E) × E) × ℝ≥0) (t := fun q => q.2) (x := fun q => q.1.1.2) measurable_snd (by fun_prop)
    exact measurable_snd.comp (measurable_fst.comp (measurable_snd.comp this))
  have h1 : Measurable fun p : E × (ℝ × E) × E => (en p.1.2 n).elim (1 : ℝ≥0∞) fun d => if (exc d p.1.2).2.1.2 = p.2.1.2.1.2 then 0 else 1 :=
    measurable_elim ((measurable_pi_iff.1 meas_en n).comp (by fun_prop)) measurable_const
      (f := fun (p : E × (ℝ × E) × E) d => if (exc d p.1.2).2.1.2 = p.2.1.2.1.2 then (0 : ℝ≥0∞) else 1)
      (.ite (measurableSet_eq_fun m1 (by fun_prop)) measurable_const measurable_const)
  have e : {p : E × (ℝ × E) × E | (en p.1.2 n).elim True fun d => (exc d p.1.2).2.1.2 ≠ p.2.1.2.1.2} =
      (fun p : E × (ℝ × E) × E => (en p.1.2 n).elim (1 : ℝ≥0∞) fun d => if (exc d p.1.2).2.1.2 = p.2.1.2.1.2 then 0 else 1) ⁻¹' {1} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    cases en p.1.2 n with
    | none => change True ↔ (1 : ℝ≥0∞) = 1; simp
    | some d =>
      change (exc d p.1.2).2.1.2 ≠ p.2.1.2.1.2 ↔ (if (exc d p.1.2).2.1.2 = p.2.1.2.1.2 then (0 : ℝ≥0∞) else 1) = 1
      by_cases h : (exc d p.1.2).2.1.2 = p.2.1.2.1.2 <;> simp [h]
  rw [e]; exact h1 (measurableSet_singleton _)

lemma ae_Dis (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) : ∀ᵐ e ∂BB μ, Dis e := by
  have h3 := ae_parts hμ measSet_Sd (.of_forall fun e1 => by
    have h4 : ∀ᵐ y ∂BB μ, ∀ n, (en e1.2 n).elim True fun d => (exc d e1.2).2.1.2 ≠ y.1.2 := by
      refine ae_all_iff.2 fun n => ?_
      cases en e1.2 n with
      | none => exact .of_forall fun _ => trivial
      | some d => exact (no_atom h1 h2 hμ hm (exc d e1.2).2.1.2).mono fun y hy h => hy h.symm
    exact h4.mono fun y hy => .of_forall fun l => .of_forall fun e2 => mem_iInter.2 hy)
  filter_upwards [h3, ae_GE hμ, ae_parts_GE hμ] with e he hG hP
  have key : ∀ d ∈ D e.2, ∀ d' ∈ D e.2, d' < d → (exc d' e.2).2.1.2 ≠ (exc d e.2).2.1.2 := by
    intro d hd d' hd' hlt
    have h5 : d' ∈ D (bef d e).2 := (hG.at hd).D_pre.2 ⟨hd', hlt⟩
    obtain ⟨n, hn⟩ := en_ex (hP d hd).1.ad h5
    have h6 := mem_iInter.1 (he d hd) n
    change (en (bef d e).2 n).elim True _ at h6
    rw [hn] at h6
    have h7 : bd (bef d e).2 d' = bd e.2 d' := hG.bd_bef hd h5
    have h8 : exc d' (bef d e).2 = exc d' e.2 := congrArg Prod.snd h7
    have h6 : (exc d' (bef d e).2).2.1.2 ≠ (exc d e.2).2.1.2 := h6
    rwa [h8] at h6
  intro d hd d' hd' hs
  rcases lt_trichotomy d d' with hl | hl | hl
  · exact absurd hs (key d' hd' d hd hl)
  · exact hl
  · exact absurd hs.symm (key d hd d' hd' hl)

/-- **Almost all bridges are good.** -/
theorem ae_GP (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M) :
    ∀ᵐ e ∂bridgeLaw n1 M, GP e := by
  refine ae_br h1 h2 hμ hm hb ?_
  filter_upwards [ae_GE hμ, ae_Dis h1 h2 hμ hm, ae_parts_GE hμ] with e a b c using ⟨a, b, c⟩

/-- A property which almost all bridges have, holds almost surely for the insides of all beads. -/
lemma ae_child (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
    {S : Set E} (hS : MeasurableSet S) (h : ∀ᵐ e ∂bridgeLaw n1 M, e ∈ S) : ∀ᵐ e ∂bridgeLaw n1 M, ∀ d ∈ D e.2, (exc d e.2).2 ∈ S := by
  have h' : ∀ᵐ e ∂BB μ, e ∈ S := by
    rw [BB_eq h1 h2 hμ hm hb]; exact Measure.ae_smul_measure h _
  exact ae_br h1 h2 hμ hm hb (ae_parts hμ (S := {p | p.2.1.2 ∈ S}) (hS.preimage (by fun_prop)) (.of_forall fun e1 => h'.mono fun y hy =>
    .of_forall fun l => .of_forall fun e2 => hy))

/-- The two lengths of all beads avoid a null set. -/
lemma ae_sizes (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (h : ∀ᵐ p ∂rh n3, p ∈ S) : ∀ᵐ e ∂bridgeLaw n1 M, ∀ d ∈ D e.2, sy (exc d e.2) ∈ S := by
  have mI : Measurable (Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hS.compl
  have mF : Measurable fun q : E × (ℝ × E) × E => Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy q.2.1) := mI.comp (meas_sy.comp (by fun_prop))
  have h3 := palmB h1 h2 hμ hm hb (F := fun _ y _ => Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy y)) mF
  have h4 : ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (l, y.1.2)) ∂bridgeLaw n1 M = 0 := by
    rw [lint_rh hm hb mI, lintegral_indicator_one hS.compl]; exact mem_ae_iff.1 h
  have sB := sf_bridge h1 h2 hμ hm hb
  have h5 : ∫⁻ e, sD (fun _ y _ => Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy y)) e ∂bridgeLaw n1 M = 0 := by
    rw [h3]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun e1 => ?_)
    have m2 : Measurable fun q : E × ℝ => jc c q.2 q.1.1.1 * Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.2, q.1.1.2) :=
      ((meas_jc c).comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1.1.1))).mul (mI.comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1.1.2)))
    have h6 := (lintegral_eq_zero_iff m2.lintegral_prod_right').1 h4
    refine lintegral_eq_zero_of_ae_eq_zero (h6.mono fun y hy => ?_)
    have h7 := (lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 hy
    refine lintegral_eq_zero_of_ae_eq_zero (h7.mono fun l hl => ?_)
    have hl : jc c l y.1.1 * Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (l, y.1.2) = 0 := hl
    dsimp only
    rcases mul_eq_zero.1 hl with h8 | h8
    · change jc c l y.1.1 * _ = 0; rw [h8, zero_mul]
    · have : ∀ e2 : E, Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy (l, y)) = 0 := fun _ => h8
      exact mul_eq_zero.2 (Or.inr ((lintegral_congr this).trans lintegral_zero))
  have h9 := (lintegral_eq_zero_iff (meas_sD mF)).1 h5
  filter_upwards [h9, ae_GE' h1 h2 hμ hm hb] with e he hG d hd
  have h10 : ∑' d : D e.2, Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy (exc d e.2)) = 0 :=
    (sum_en hG.ad fun d => Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sy (exc d e.2))).symm.trans he
  have h11 := ENNReal.tsum_eq_zero.1 h10 ⟨d, hd⟩
  by_contra hn
  rw [indicator_of_mem (show sy (exc d e.2) ∈ Sᶜ from hn)] at h11
  exact one_ne_zero h11

end CriticalFK.P456
