import CriticalFK.P291Shift
import CriticalFK.P291Inv
import CriticalFK.P432Vague
import MoT.S26TR11M
import MoT.S10Se
import MoT.S03A4G

/-! P432: a field which lies below a good field near 0, by an amount which tends to infinity, has a length across 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P432
open MoT.S10 MoT.Sk03 P291

/-- `h ≤ h₀ - K` near 0, for every `K`. -/
def Below (h h₀ : HField) : Prop := ∀ K : ℝ, ∃ δ > 0, ∀ ψ : HTest, (∀ w, 0 ≤ ψ w) → (∀ w, δ ≤ ‖w‖ → ψ w = 0) →
  h ψ ≤ h₀ ψ - K * ∫ w, ψ w

variable {h h₀ : HField} {γ : ℝ}

/-- The densities. -/
theorem dens_le (hb : Below h h₀) (K : ℝ) : ∃ δ > 0, ∃ s₀ : ℝ, ∀ γ : ℝ, 0 < γ → ∀ s ≥ s₀, ∀ x : ℝ, |x| < δ →
    lenDens γ h s x ≤ Real.exp (-(γ / 2 * K)) * lenDens γ h₀ s x := by
  obtain ⟨δ, hδ, h1⟩ := hb K
  refine ⟨δ / 2, by positivity, -Real.log (δ / 2), fun γ hγ s hs x hx => ?_⟩
  have e : Real.exp (-s) ≤ δ / 2 := by
    rw [← Real.exp_log (show 0 < δ / 2 by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := h1 (edT s x) (edT_nonneg s x) fun w hw => by
    rw [edT_coe]
    refine S03A4.IsAvg.off S03A4.isAvg_edge ?_
    have h3 := norm_sub_norm_le w (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  rw [edT_integral, mul_one] at h2
  unfold lenDens
  rw [mul_left_comm (Real.exp (-(γ / 2 * K))), ← Real.exp_add (-(γ / 2 * K))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  have h4 : h (asTest hWin (atScale edgeBump (x : ℂ) s)) ≤ h₀ (asTest hWin (atScale edgeBump (x : ℂ) s)) - K := h2
  have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ γ / 2 by positivity)
  linarith

theorem dens_nonneg (γ : ℝ) (h : HField) (s x : ℝ) : 0 ≤ lenDens γ h s x := by unfold lenDens; positivity

theorem seq_eq (γ : ℝ) (h : HField) (j : ℕ) : edgeSeq γ h j = volume.withDensity fun x => ENNReal.ofReal (lD γ h (2 ^ j) x) := by
  unfold edgeSeq edgeApp lD
  simp only [edgeDens_half]

theorem seq_int (γ : ℝ) (h : HField) (j : ℕ) (f : ℝ → ℝ) : ∫ x, f x ∂edgeSeq γ h j = ∫ x, lD γ h (2 ^ j) x * f x := by
  have h0 : ∀ x, 0 ≤ lD γ h (2 ^ j) x := fun x => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (intervalIntegral.integral_nonneg (by have : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
                                          linarith) fun s _ => dens_nonneg _ _ _ _)
  rw [seq_eq, integral_withDensity_eq_integral_toReal_smul (lD_cont γ h _).measurable.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (ENNReal.ofReal _).toReal • f x = _
  rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]

theorem lD_le {c δ s₀ : ℝ} (h1 : ∀ s ≥ s₀, ∀ x : ℝ, |x| < δ → lenDens γ h s x ≤ c * lenDens γ h₀ s x) {n : ℕ} (hn : s₀ ≤ n) {x : ℝ}
    (hx : |x| < δ) : lD γ h n x ≤ c * lD γ h₀ n x := by
  have c1 : ∀ g : HField, IntervalIntegrable (fun s => lenDens γ g s x) volume (n : ℝ) (2 * n : ℝ) := fun g =>
    ((continuous_lenDens γ g).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hle : (n : ℝ) ≤ 2 * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold lD
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hle (c1 h) ((c1 h₀).const_mul c) fun s hs => h1 s (hn.trans hs.1) x hx

theorem seq_le {c δ s₀ : ℝ} (h1 : ∀ s ≥ s₀, ∀ x : ℝ, |x| < δ → lenDens γ h s x ≤ c * lenDens γ h₀ s x) {δ' : ℝ} (h0 : 0 < δ')
    (h2 : δ' ≤ δ) : ∀ᶠ j in atTop, ∫ x, tent δ' x ∂edgeSeq γ h j ≤ c * ∫ x, tent δ' x ∂edgeSeq γ h₀ j := by
  have t : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [t.eventually_ge_atTop s₀] with j hj
  have i1 : ∀ g : HField, Integrable fun x => lD γ g (2 ^ j) x * tent δ' x := fun g =>
    int_comp ((lD_cont γ g _).mul (tent_cont _)) (tent_comp h0).mul_left
  rw [seq_int, seq_int, ← integral_const_mul]
  refine integral_mono (i1 h) ((i1 h₀).const_mul c) fun x => ?_
  show lD γ h (2 ^ j) x * tent δ' x ≤ c * (lD γ h₀ (2 ^ j) x * tent δ' x)
  by_cases hx : |x| < δ
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lD_le h1 hj hx) (tent_nonneg _ _)
  · rw [tent_zero h0 (by linarith [not_lt.1 hx]), mul_zero, mul_zero, mul_zero]

/-- For one parameter. -/
theorem good_cross (hγ : γ ∈ Ioo (0 : ℝ) 2) {y : ℝ} (hy : y ≠ 0) (H₀ : EdgeGood γ {y}ᶜ h₀) (H : EdgeGood γ {0}ᶜ h) (hb : Below h h₀) (ht : EdgeTest univ h) :
    EdgeGood γ univ h ∧ edgeLen γ univ h = edgeLen γ {0}ᶜ h := by
  have lim : QuantumZipper.IsVagueLimitOnR univ (edgeSeq γ h) (edgeLen γ {0}ᶜ h) := by
    refine vague_cross (y := y) (S26TR11.lf_seq γ h) hy (fun n K hK _ => by have := S26TR11.lf_seq γ h₀ n; exact hK.measure_lt_top) H.lim H₀.lim fun ε hε => ?_
    obtain ⟨δ, hδ, s₀, h1⟩ := dens_le hb (-(2 / γ * Real.log ε))
    refine ⟨δ, hδ, fun δ' h0 h2 => ?_⟩
    have := seq_le (γ := γ) (fun s hs x hx => h1 γ hγ.1 s hs x hx) h0 h2
    have e : Real.exp (-(γ / 2 * -(2 / γ * Real.log ε))) = ε := by
      have : -(γ / 2 * -(2 / γ * Real.log ε)) = Real.log ε := by field_simp [hγ.1.ne']
      rw [this, Real.exp_log hε]
    rwa [e] at this
  have e : edgeLen γ univ h = edgeLen γ {0}ᶜ h := (S03A2.edgeLen_spec lim).unique isOpen_univ lim
  refine ⟨⟨by rw [e]; exact lim, fun M K hK _ => ?_, ht⟩, e⟩
  obtain ⟨δ₁, hδ₁, s₀, h1⟩ := dens_le hb 0
  have hr : 0 < |y| := abs_pos.2 hy
  set δ := min δ₁ (|y| / 2)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have b0 := H₀.bands M _ (hK.inter (compact_abs (|y| / 2))) fun x hx h0 => by
    have h4 : |x| ≤ |y| / 2 := hx.2
    rw [mem_singleton_iff.1 h0] at h4; linarith
  have cK : IsCompact (K ∩ {x : ℝ | δ ≤ |x|}) := hK.inter_right (isClosed_le continuous_const continuous_abs)
  have b1 := H.bands M _ cK fun x hx h0 => by
    have h4 : δ ≤ |x| := hx.2
    rw [mem_singleton_iff.1 h0, abs_zero] at h4; linarith
  have b2 := b0.add b1
  rw [add_zero] at b2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b2 (Eventually.of_forall fun _ => zero_le) ?_
  have t : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [t.eventually_ge_atTop (|s₀| + |M|)] with j hj
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have ms : ∀ g : HField, Measurable fun p : ℝ × ℝ => ENNReal.ofReal (edgeDens γ g p.1 p.2) := fun g => by
    simp only [edgeDens_half]
    exact (continuous_lenDens γ g).measurable.ennreal_ofReal
  have mi : Measurable fun s => ∫⁻ x in K ∩ {x : ℝ | |x| ≤ |y| / 2}, ENNReal.ofReal (edgeDens γ h₀ s x) := (ms h₀).lintegral_prod_right'
  rw [← lintegral_add_left mi]
  have mE : MeasurableSet (S03A1B.ends M (2 ^ j)) := measurableSet_Icc.union measurableSet_Icc
  refine setLIntegral_mono' mE fun s hs => ?_
  have hs0 : s₀ ≤ s := by
    have a1 := le_abs_self s₀
    have a2 := le_abs_self M
    have a3 := neg_abs_le M
    have a4 : (0 : ℝ) < 2 ^ j := by positivity
    rcases hs with hs | hs
    · linarith [hs.1]
    · linarith [hs.1]
  have hsub : K ⊆ (K ∩ {x : ℝ | |x| < δ}) ∪ (K ∩ {x : ℝ | δ ≤ |x|}) := fun x hx => by
    rcases lt_or_ge (|x|) δ with h | h
    exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add_left ?_ _))
  have m1 : MeasurableSet (K ∩ {x : ℝ | |x| < δ}) := hK.measurableSet.inter (measurableSet_lt measurable_abs measurable_const)
  refine (setLIntegral_mono' m1 fun x hx => ?_).trans (lintegral_mono_set fun x hx => ⟨hx.1, (show |x| < δ from hx.2).le.trans (min_le_right _ _)⟩)
  refine ENNReal.ofReal_le_ofReal ?_
  have := h1 γ hγ.1 s hs0 x ((show |x| < δ from hx.2).trans_le (min_le_left _ _))
  rw [edgeDens_half, edgeDens_half]
  simpa using this

theorem below_lf (hγ : γ < 2) (h : HField) : IsLocallyFiniteMeasure (S04.boundaryBelow γ univ h) :=
  ⟨fun x => ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), (P62.Boundary.below_local hγ univ h).2 _ isCompact_Icc (subset_univ _)⟩⟩

/-- **A critical length across 0.** -/
theorem cg_cross {y : ℝ} (hy : y ≠ 0) (H₀ : CG {y}ᶜ h₀) (H : CG {0}ᶜ h) (hb : Below h h₀) (ht : EdgeTest univ h) :
    CG univ h ∧ S04.boundaryCritical hWin univ h = cr h := by
  have k := fun n => good_cross (P291.sq_mem n) hy (H₀.good n) (H.good n) hb ht
  have lim : P62.Boundary.Limit univ P291.sq h (cr h) := by
    have l1 : P62.Boundary.Limit {0}ᶜ P291.sq h (cr h) := H.spec isOpen_compl_singleton
    have l0 := H₀.spec isOpen_compl_singleton
    have e : ∀ n, S04.boundaryBelow (P291.sq n) {0}ᶜ h = S04.boundaryBelow (P291.sq n) univ h := fun n => by
      unfold S04.boundaryBelow; rw [(k n).2]
    unfold P62.Boundary.Limit at l1
    simp only [e] at l1
    refine vague_cross (fun n => below_lf (P291.sq_mem n).2 h) hy (fun n K hK hK0 => (P62.Boundary.below_local (P291.sq_mem n).2 _ h₀).2 K hK hK0) l1 l0 fun ε hε => ?_
    obtain ⟨δ, hδ, s₀, h1⟩ := dens_le hb (2 * |Real.log ε|)
    have hr : 0 < |y| := abs_pos.2 hy
    refine ⟨min δ |y|, lt_min hδ hr, fun δ' h0 h2' => ?_⟩
    have h2 := h2'.trans (min_le_left _ _)
    have hs : tsupport (tent δ') ⊆ {y}ᶜ := fun x hx h0' => by
      have h4 : |x| ≤ 3 / 4 * δ' := tent_supp h0 hx
      rw [mem_singleton_iff.1 h0'] at h4
      have := h2'.trans (min_le_right _ _)
      linarith
    filter_upwards [P291.sq_tendsto.eventually (lt_mem_nhds one_lt_two)] with n hn
    have h3 := seq_le (γ := sq n) (fun s hs x hx => h1 (P291.sq n) (P291.sq_mem n).1 s hs x hx) h0 h2
    have h4 := le_of_tendsto_of_tendsto ((k n).1.lim.2.2 _ (tent_cont δ') (tent_comp h0) (subset_univ _))
      (((H₀.good n).lim.2.2 _ (tent_cont δ') (tent_comp h0) hs).const_mul _) h3
    have h5 : Real.exp (-(P291.sq n / 2 * (2 * |Real.log ε|))) ≤ ε := by
      rw [← Real.exp_log hε, Real.log_exp]
      refine Real.exp_le_exp.2 ?_
      have a1 := neg_abs_le (Real.log ε)
      have a2 := mul_le_mul_of_nonneg_right hn.le (abs_nonneg (Real.log ε))
      linarith
    have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 (integral_nonneg fun x => tent_nonneg _ _))
    unfold S04.boundaryBelow
    rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h6 ENNReal.toReal_nonneg
  exact ⟨⟨fun n => (k n).1, _, lim⟩, crit_eq isOpen_univ lim⟩

end CriticalFK.P432
