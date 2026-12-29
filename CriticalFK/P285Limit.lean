import CriticalFK.P285Model

/-! P285, 9: the limit of the integrals over the driving process. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285

variable {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_lam {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂lam P, 0 < z.1 ∧ p z.2 := by
  have h1 : ∀ᵐ z ∂lam P, 0 < z.1 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0 : ℝ))) (ν := P)).ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => hx))
  have h2 : ∀ᵐ z ∂lam P, p z.2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))) (ν := P)).ae h
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

theorem ae_drv {p : ℝ × Ω → Prop} (h : ∀ᵐ z ∂lam P, p z) :
    ∀ᵐ r ∂poissonSeq (drv P), ∀ m q, r m = some q → p q.2 :=
  S04J0.ae_points (drv P) ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))) (ν := lam P)).ae h)

/-- Facts about the bead at a point. -/
theorem bd_fine {k M b cut v : ℝ} {ξ : Ω → Pt} {s : Side} {ω : Ω} (hM : 0 < M) (hb : 0 < b) (hv : 0 < v)
    (h : Fine cut s (ξ ω)) : pr s (bd k M b ξ (v, ω)).2 = size M b v ∧ (∀ e, 0 < pr e (bd k M b ξ (v, ω)).2) ∧
      Van cut (bd k M b ξ (v, ω)) := by
  have h0 := size_pos hM hb hv
  have h1 : pr s (bd k M b ξ (v, ω)).2 = size M b v := by unfold bd; rw [pr_act, h.1, mul_one]
  refine ⟨h1, fun e => ?_, h.2.2.act k h0⟩
  rcases two_sides s e with rfl | rfl
  · rw [h1]; exact h0
  · unfold bd; rw [pr_act]; exact mul_pos h0 h.2.1

/-- The cut off lengths of the bank `s`. -/
theorem mass_s {k M b cut : ℝ} {ξ : Ω → Pt} {s : Side} (hM : 0 < M) (hb : 0 < b) (hb1 : b < 1)
    (h : ∀ᵐ ω ∂P, Fine cut s (ξ ω)) : ∫⁻ z, ENNReal.ofReal (hh s (bd k M b ξ) z) ∂lam P =
      ENNReal.ofReal M * (ENNReal.ofReal (1 / (1 - b)) + ENNReal.ofReal (1 / b)) := by
  have h1 : ∫⁻ z, ENNReal.ofReal (hh s (bd k M b ξ) z) ∂lam P = ∫⁻ z, ENNReal.ofReal (min (size M b z.1) 1) ∂lam P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lam h] with z hz
    unfold hh
    rw [(bd_fine hM hb hz.1 hz.2).1]
  have hm : Measurable fun z : ℝ × Ω => ENNReal.ofReal (min (size M b z.1) 1) :=
    (((measurable_size M b).comp measurable_fst).min measurable_const).ennreal_ofReal
  rw [h1, lam, lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_size hM hb fun l => ENNReal.ofReal (min l 1), cut_mass hb hb1]

/-- An upper bound for the weight. -/
theorem weight_le {k M b cut K : ℝ} {ξ : Ω → Pt} {s : Side} (hM : 0 < M) (hb : 0 < b) (hK : b / M ≤ K) (hK0 : 0 < K)
    {r : ℕ → Option (ℝ × (ℝ × Ω))} (hr : ∀ m q, r m = some q → 0 < q.2.1 ∧ Fine cut s (ξ q.2.2)) :
    tot (fun m => ln s (cut1 (bd k M b ξ) r m)) ^ (-b) ≤ ENNReal.ofReal K * low r := by
  unfold low
  rw [ENNReal.mul_iInf_of_ne (by simpa using hK0) ENNReal.ofReal_ne_top]
  refine le_iInf fun m => ?_
  cases hq : r m with
  | none => simp [ENNReal.mul_top, hK0]
  | some q =>
    by_cases h1 : q.1 ≤ 1
    · obtain ⟨hv, hF⟩ := hr m q hq
      simp only [Option.elim_some, h1, ite_true]
      have h2 := (bd_fine (k := k) hM hb hv hF).1
      have h3 : ENNReal.ofReal (size M b q.2.1) ≤ tot (fun m => ln s (cut1 (bd k M b ξ) r m)) := by
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (ln s (cut1 (bd k M b ξ) r m))) m)
        unfold cut1 im
        simp only [ln_cut1, hq, Option.elim_some, h1, ite_true]
        exact congrArg _ h2.symm
      have h4 := size_pos hM hb hv
      have h5 : tot (fun m => ln s (cut1 (bd k M b ξ) r m)) ^ (-b) ≤ ENNReal.ofReal (size M b q.2.1) ^ (-b) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h3 hb.le)
      calc _ ≤ ENNReal.ofReal (size M b q.2.1) ^ (-b) := h5
        _ = ENNReal.ofReal (b * q.2.1 / M) := by rw [ENNReal.ofReal_rpow_of_pos h4, size_neg hM hb hv]
        _ ≤ ENNReal.ofReal (K * q.2.1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc b * q.2.1 / M = b / M * q.2.1 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hK hv.le
        _ = _ := ENNReal.ofReal_mul hK0.le
    · simp [h1, ENNReal.mul_top, hK0]

theorem Ph_le {f : ℝ → ℝ} {Cf : ℝ} (hC : ∀ x, |f x| ≤ Cf) (T k b : ℝ) (s t : Side) (r : ℕ → Option (ℝ × Pt)) :
    ‖Ph f T k b s t r‖ ≤ (tot (fun m => ln s (r m)) ^ (-b)).toReal * Cf := by
  unfold Ph Val
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (ENNReal.toReal_nonneg (a := enr k (T / (tot fun m => ln s (r m)).toReal)
    (fun m => lb (r m)) (fun m => ln t (r m)) fun m => te (r m))))
  calc _ ≤ Cf * 1 := mul_le_mul (hC _) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hC 0))
    _ = Cf := mul_one _

/-- One sample. -/
theorem Ph_tendsto {f : ℝ → ℝ} (hf : Continuous f) {s t : Side} {cut : ℝ} (hcut : 0 < cut) {T k b : ℕ → ℝ} {T₀ k₀ b₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀)) (hk : Tendsto k atTop (𝓝 k₀)) (hb : Tendsto b atTop (𝓝 b₀)) (hT₀ : 0 < T₀)
    {θ : ℕ → ℝ × Ω → Pt} {θ₀ : ℝ × Ω → Pt} {r : ℕ → Option (ℝ × (ℝ × Ω))}
    (hp : ∀ m q, r m = some q → Tendsto (fun n => θ n q.2) atTop (𝓝 (θ₀ q.2)) ∧ (∀ n, Van cut (θ n q.2)) ∧
      Van cut (θ₀ q.2) ∧ ∀ e, 0 < pr e (θ₀ q.2).2)
    (hd : ∀ e, Tendsto (fun i => dst (fun m => min (ln e (cut1 (θ i) r m)) 1) fun m => min (ln e (cut1 θ₀ r m)) 1) atTop (𝓝 0) ∧
      tot (fun m => min (ln e (cut1 θ₀ r m)) 1) ≠ ⊤)
    (hne : ∃ m q, r m = some q ∧ q.1 ≤ 1) :
    Tendsto (fun n => Ph f (T n) (k n) (b n) s t (cut1 (θ n) r)) atTop (𝓝 (Ph f T₀ k₀ b₀ s t (cut1 θ₀ r))) := by
  have hl : ∀ e m, Tendsto (fun n => ln e (cut1 (θ n) r m)) atTop (𝓝 (ln e (cut1 θ₀ r m))) := by
    intro e m
    unfold cut1 im
    simp only [ln_cut1]
    cases hq : r m with
    | none => exact tendsto_const_nhds
    | some q =>
      by_cases h1 : q.1 ≤ 1
      · simp only [Option.elim_some, h1, ite_true]
        exact (((continuous_pr e).comp continuous_snd).tendsto _).comp (hp m q hq).1
      · simp only [Option.elim_some, h1, ite_false]; exact tendsto_const_nhds
  have hD := fun e => cut_dst (hl e) (hd e).1 (hd e).2
  have hnn : ∀ e m, 0 ≤ ln e (cut1 θ₀ r m) := by
    intro e m
    unfold cut1 im
    rw [ln_cut1]
    cases hq : r m with
    | none => exact le_rfl
    | some q =>
      by_cases h1 : q.1 ≤ 1
      · simp only [Option.elim_some, h1, ite_true]; exact ((hp m q hq).2.2.2 e).le
      · simp only [Option.elim_some, h1, ite_false]; exact le_rfl
  have hv : ∀ θ' : ℝ × Ω → Pt, (∀ m q, r m = some q → Van cut (θ' q.2)) → ∀ m p σ R, 0 < R →
      (ln s (cut1 θ' r m) + ln s.opp (cut1 θ' r m)) * R ≤ cut / 2 → te (cut1 θ' r m) (p, (σ, R)) = 0 := by
    intro θ' hθ m p σ R hR hle
    unfold cut1 im at hle ⊢
    rw [ln_cut1, ln_cut1] at hle
    rw [te_cut1]
    cases hq : r m with
    | none => rfl
    | some q =>
      by_cases h1 : q.1 ≤ 1
      · simp only [hq, Option.elim_some, h1, ite_true] at hle ⊢
        rw [pr_add] at hle
        exact hθ m q hq p σ R hR (by linarith)
      · simp only [Option.elim_some, h1, ite_false]; rfl
  unfold Ph
  have hu : ∀ θ' : ℝ × Ω → Pt, (fun m => lb (cut1 θ' r m)) = fun m => (r m).elim 0 Prod.fst := fun θ' => by
    funext m; exact lb_cut1 θ' (r m)
  simp only [hu]
  refine val_tendsto hf (half_pos hcut) hT hk hb hT₀ (fun m => ?_) (hD s).1 (hD s).2 ?_ (hD s.opp).1 (hD s.opp).2
    (hD t).1 (hD t).2 (hnn s) (hnn s.opp) (fun n => hv (θ n) fun m q hq => (hp m q hq).2.1 n)
    (hv θ₀ fun m q hq => (hp m q hq).2.2.1)
  · unfold cut1 im
    simp only [te_cut1]
    cases hq : r m with
    | none => exact tendsto_const_nhds
    | some q =>
      by_cases h1 : q.1 ≤ 1
      · simp only [Option.elim_some, h1, ite_true]
        exact (continuous_fst.tendsto _).comp (hp m q hq).1
      · simp only [Option.elim_some, h1, ite_false]; exact tendsto_const_nhds
  · obtain ⟨m, q, hq, h1⟩ := hne
    have h2 : 0 < ln s (cut1 θ₀ r m) := by
      unfold cut1 im
      rw [ln_cut1, hq]
      simp only [Option.elim_some, h1, ite_true]; exact (hp m q hq).2.2.2 s
    exact ((ENNReal.ofReal_pos.2 h2).trans_le (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (ln s (cut1 θ₀ r m))) m)).ne'

theorem lam_univ : lam P univ = ⊤ := by
  rw [lam, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioi, measure_univ, mul_one]

theorem ae_active : ∀ᵐ r ∂poissonSeq (drv P), ∃ m q, r m = some q ∧ q.1 ≤ 1 := active_gen (lam P) lam_univ

theorem limit {f : ℝ → ℝ} (hf : Continuous f) {Cf : ℝ} (hC : ∀ x, |f x| ≤ Cf) {s t : Side} {cut : ℝ} (hcut : 0 < cut)
    {T k M b : ℕ → ℝ} {T₀ k₀ M₀ b₀ : ℝ} (hT : Tendsto T atTop (𝓝 T₀)) (hk : Tendsto k atTop (𝓝 k₀))
    (hM : Tendsto M atTop (𝓝 M₀)) (hb : Tendsto b atTop (𝓝 b₀)) (hT₀ : 0 < T₀) (hM₀ : 0 < M₀) (hb₀ : 0 < b₀ ∧ b₀ < 1)
    (pM : ∀ n, 0 < M n) (pb : ∀ n, 0 < b n ∧ b n < 1) {ξ : ℕ → Ω → Pt} {ξ₀ : Ω → Pt} (mξ : ∀ n, Measurable (ξ n))
    (mξ₀ : Measurable ξ₀) (hξ : ∀ ω, Tendsto (fun n => ξ n ω) atTop (𝓝 (ξ₀ ω)))
    (hF : ∀ n, ∀ᵐ ω ∂P, Fine cut s (ξ n ω)) (hF₀ : ∀ᵐ ω ∂P, Fine cut s (ξ₀ ω))
    (ho : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (hh s.opp (bd (k n) (M n) (b n) (ξ n)) z) ∂lam P) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (hh s.opp (bd k₀ M₀ b₀ ξ₀) z) ∂lam P)))
    (ho₀ : ∫⁻ z, ENNReal.ofReal (hh s.opp (bd k₀ M₀ b₀ ξ₀) z) ∂lam P ≠ ⊤) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun i => ∫ r, Ph f (T (ns i)) (k (ns i)) (b (ns i)) s t
      (cut1 (bd (k (ns i)) (M (ns i)) (b (ns i)) (ξ (ns i))) r) ∂poissonSeq (drv P)) atTop
      (𝓝 (∫ r, Ph f T₀ k₀ b₀ s t (cut1 (bd k₀ M₀ b₀ ξ₀) r) ∂poissonSeq (drv P))) := by
  set θ : ℕ → ℝ × Ω → Pt := fun n => bd (k n) (M n) (b n) (ξ n) with hθ
  set θ₀ : ℝ × Ω → Pt := bd k₀ M₀ b₀ ξ₀ with hθ₀
  have mθ : ∀ n, Measurable (θ n) := fun n => measurable_bd _ _ _ (mξ n)
  have mθ₀ : Measurable θ₀ := measurable_bd _ _ _ mξ₀
  have hpt : ∀ z : ℝ × Ω, 0 < z.1 → Tendsto (fun n => θ n z) atTop (𝓝 (θ₀ z)) := by
    intro z hz
    have h1 := size_tendsto hM hb hM₀ hb₀.1 hz
    exact (continuous_act'.tendsto ((k₀ * Real.log (size M₀ b₀ z.1), size M₀ b₀ z.1), ξ₀ z.2)).comp
      (((hk.mul (h1.log (size_pos hM₀ hb₀.1 hz).ne')).prodMk_nhds h1).prodMk_nhds (hξ z.2))
  have fb : ∀ᵐ z ∂lam P, ∀ n, 0 < z.1 ∧ Fine cut s (ξ n z.2) := ae_all_iff.2 fun n => ae_lam (hF n)
  have fb₀ := ae_lam (P := P) hF₀
  have hmass : ∀ e, Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (hh e (θ n) z) ∂lam P) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (hh e θ₀ z) ∂lam P)) ∧ ∫⁻ z, ENNReal.ofReal (hh e θ₀ z) ∂lam P ≠ ⊤ := by
    intro e
    rcases two_sides s e with rfl | rfl
    · have h1 : ∀ n, ∫⁻ z, ENNReal.ofReal (hh e (θ n) z) ∂lam P =
          ENNReal.ofReal (M n) * (ENNReal.ofReal (1 / (1 - b n)) + ENNReal.ofReal (1 / b n)) := fun n =>
        mass_s (pM n) (pb n).1 (pb n).2 (hF n)
      have h2 := mass_s (k := k₀) hM₀ hb₀.1 hb₀.2 hF₀
      simp only [h1]
      rw [hθ₀, h2]
      refine ⟨ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hM) (Or.inr (by simp)) ((ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div (hb.const_sub 1) (by linarith [hb₀.2]))).add (ENNReal.tendsto_ofReal
          (tendsto_const_nhds.div hb hb₀.1.ne'))) (Or.inr ENNReal.ofReal_ne_top), ?_⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    · exact ⟨ho, ho₀⟩
  obtain ⟨ns, hns, h1⟩ := subseq_lengths mθ mθ₀ (fb₀.mono fun z hz => hpt z hz.1)
    (fun n e => fb.mono fun z hz => ((bd_fine (pM n) (pb n).1 (hz n).1 (hz n).2).2.1 e).le)
    (fun e => fb₀.mono fun z hz => ((bd_fine hM₀ hb₀.1 hz.1 hz.2).2.1 e).le) (fun e => (hmass e).1) (fun e => (hmass e).2)
  have hsub := hns.tendsto_atTop
  refine ⟨ns, hns, ?_⟩
  set K := b₀ / M₀ + 1
  have K0 : 0 < K := by have := div_pos hb₀.1 hM₀; positivity
  have hK : ∀ᶠ i in atTop, b (ns i) / M (ns i) ≤ K :=
    hsub.eventually (((hb.div hM hM₀.ne').eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn => hn.le)
  have mPh : ∀ T k b θ', Measurable θ' → Measurable fun r : ℕ → Option (ℝ × (ℝ × Ω)) => Ph f T k b s t (cut1 θ' r) :=
    fun T k b θ' h' => (measurable_Ph hf T k b s t).comp (measurable_im (measurable_id.prodMap h'))
  have pts := ae_drv (P := P) fb
  have pts₀ := ae_drv (P := P) fb₀
  have hlow := low_int P
  refine tendsto_integral_filter_of_dominated_convergence (fun r => K * Cf * (low r).toReal)
    (Eventually.of_forall fun i => (mPh _ _ _ _ (mθ _)).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [hK] with i hi
    filter_upwards [pts, ae_lt_top measurable_low hlow] with r hr hr'
    refine (Ph_le hC _ _ _ s t _).trans ?_
    have h2 := weight_le (k := k (ns i)) (pM (ns i)) (pb (ns i)).1 hi K0 fun m q hq => hr m q hq (ns i)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr'.ne) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal K0.le] at h3
    calc _ ≤ K * (low r).toReal * Cf := mul_le_mul_of_nonneg_right h3 ((abs_nonneg _).trans (hC 0))
      _ = _ := by ring
  · exact (integrable_toReal_of_lintegral_ne_top measurable_low.aemeasurable hlow).const_mul _
  · filter_upwards [pts, pts₀, h1, ae_active] with r a1 a2 a3 a4
    refine Ph_tendsto hf hcut (hT.comp hsub) (hk.comp hsub) (hb.comp hsub) hT₀ (fun m q hq => ?_) a3 a4
    have b1 := a1 m q hq
    have b2 := a2 m q hq
    have b3 := bd_fine (k := k₀) hM₀ hb₀.1 b2.1 b2.2
    exact ⟨(hpt q.2 b2.1).comp hsub, fun n => (bd_fine (pM _) (pb _).1 (b1 (ns n)).1 (b1 (ns n)).2).2.2, b3.2.2, b3.2.1⟩

end CriticalFK.P285
