import CriticalFK.P210Conv

/-! P210 (Lemma 6.5): for almost every sample almost every point of the half-plane lies in a cell
of finite depth. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 InteractingSLE.Impl

theorem E_int (n : ℕ) (ν : Measure (Smp × ℂ)) [IsFiniteMeasure ν] : Integrable (E n) ν :=
  Integrable.of_bound (measurable_E n).aestronglyMeasurable (lam 4) (ae_of_all _ fun p => abs_E n p)

theorem EE_int (n m : ℕ) (ν : Measure (Smp × ℂ)) [IsFiniteMeasure ν] : Integrable (fun p => E n p * E m p) ν :=
  (E_int m ν).bdd_mul (c := lam 4) (measurable_E n).aestronglyMeasurable (ae_of_all _ fun p => abs_E n p)

/-- Orthogonality of the increments over a bounded part of the half-plane. -/
theorem incr_orth (n : ℕ) {K : Set ℂ} (hK : MeasurableSet K) (hKH : K ⊆ H) (hf : volume K ≠ ⊤) :
    ∫ p, E n p * (E (n + 1) p - E n p) ∂smp.prod (volume.restrict K) = 0 := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  set ν := smp.prod (volume.restrict K) with hν
  have hY : Measurable fun p : Smp × ℂ => (past n p.1, p.2) := ((measurable_past n).comp measurable_fst).prodMk measurable_snd
  have hD : Integrable (fun p => E (n + 1) p - E n p) ν := (E_int _ ν).sub (E_int _ ν)
  have h := orth (ν := ν) hY hD (fun s t hs ht => ?_) (g := mnS n) (measurable_mnS n) ?_
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h
    show E n p * _ = _; rw [E_past]
  · have e1 : (fun p : Smp × ℂ => (past n p.1, p.2)) ⁻¹' (s ×ˢ t) = (past n ⁻¹' s) ×ˢ t := rfl
    rw [e1, hν, ← Measure.prod_restrict, integral_prod_symm]
    · refine (integral_congr_ae ?_).trans (integral_zero _ _)
      have h1 := incr_zero n hs
      refine ae_restrict_of_ae ((ae_restrict_iff' hK).2 (h1.mono fun w hw hwK => hw (hKH hwK)))
    · rw [Measure.prod_restrict]; exact hD.integrableOn
  · refine ((EE_int n (n + 1) ν).sub (EE_int n n ν)).congr (ae_of_all _ fun p => ?_)
    show E n p * E (n + 1) p - E n p * E n p = mnS n (past n p.1, p.2) * (E (n + 1) p - E n p)
    rw [← E_past]; ring

/-- The increments tend to zero almost everywhere. -/
theorem incr_lim {K : Set ℂ} (hK : MeasurableSet K) (hKH : K ⊆ H) (hf : volume K ≠ ⊤) :
    ∀ᵐ p ∂smp.prod (volume.restrict K), Tendsto (fun n => E (n + 1) p - E n p) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  set ν := smp.prod (volume.restrict K) with hν
  let D : ℕ → Smp × ℂ → ℝ := fun n p => (E (n + 1) p - E n p) ^ 2
  have hDi : ∀ n, Integrable (D n) ν := fun n => by
    refine (((EE_int (n + 1) (n + 1) ν).sub ((EE_int n (n + 1) ν).const_mul 2)).add (EE_int n n ν)).congr (ae_of_all _ fun p => ?_)
    show E (n + 1) p * E (n + 1) p - 2 * (E n p * E (n + 1) p) + E n p * E n p = (E (n + 1) p - E n p) ^ 2
    ring
  have h1 : ∀ n, ∫ p, D n p ∂ν = ∫ p, E (n + 1) p * E (n + 1) p ∂ν - ∫ p, E n p * E n p ∂ν := fun n => by
    have h2 := incr_orth n hK hKH hf
    have i1 : Integrable (fun p => E n p * (E (n + 1) p - E n p)) ν :=
      ((EE_int n (n + 1) ν).sub (EE_int n n ν)).congr (ae_of_all _ fun p => (mul_sub _ _ _).symm)
    calc ∫ p, D n p ∂ν = ∫ p, (E (n + 1) p * E (n + 1) p - E n p * E n p) - 2 * (E n p * (E (n + 1) p - E n p)) ∂ν :=
          integral_congr_ae (ae_of_all _ fun p => by show (E (n + 1) p - E n p) ^ 2 = _; ring)
      _ = _ := by
          have i2 : Integrable (fun p => E (n + 1) p * E (n + 1) p - E n p * E n p) ν := (EE_int _ _ ν).sub (EE_int _ _ ν)
          rw [integral_sub i2 (i1.const_mul 2), integral_const_mul, h2, mul_zero, sub_zero, integral_sub (EE_int _ _ ν) (EE_int _ _ ν)]
  have hEE : ∀ n, ∫ p, E n p * E n p ∂ν ≤ lam 4 ^ 2 * ν.real univ := fun n => by
    have := integral_mono (EE_int n n ν) (integrable_const (lam 4 ^ 2)) fun p => by
      show E n p * E n p ≤ lam 4 ^ 2
      rw [← sq]; exact sq_le_sq' (by linarith [(abs_le.1 (abs_E n p)).1]) (abs_le.1 (abs_E n p)).2
    rwa [integral_const, smul_eq_mul, mul_comm] at this
  have h2 : ∀ N, ∑ n ∈ Finset.range N, ∫ p, D n p ∂ν ≤ lam 4 ^ 2 * ν.real univ := fun N => by
    simp only [h1]
    rw [Finset.sum_range_sub (fun n => ∫ p, E n p * E n p ∂ν)]
    have := hEE N
    have h0 : 0 ≤ ∫ p, E 0 p * E 0 p ∂ν := integral_nonneg fun p => mul_self_nonneg _
    linarith
  have h3 : ∑' n, ∫⁻ p, ENNReal.ofReal (D n p) ∂ν ≤ ENNReal.ofReal (lam 4 ^ 2 * ν.real univ) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    have e : ∀ n, ∫⁻ p, ENNReal.ofReal (D n p) ∂ν = ENNReal.ofReal (∫ p, D n p ∂ν) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hDi n) (ae_of_all _ fun p => sq_nonneg _)).symm
    simp only [e]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => integral_nonneg fun p => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (h2 N)
  have hDm : ∀ n, Measurable fun p => ENNReal.ofReal (D n p) := fun n =>
    (((measurable_E (n + 1)).sub (measurable_E n)).pow_const 2).ennreal_ofReal
  rw [← lintegral_tsum fun n => (hDm n).aemeasurable] at h3
  filter_upwards [ae_lt_top (Measurable.tsum hDm) (h3.trans_lt ENNReal.ofReal_lt_top).ne] with p hp
  have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  have h6 : Tendsto (fun n => D n p) atTop (𝓝 0) := by
    refine h5.congr fun n => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h7 := (Real.continuous_sqrt.tendsto 0).comp h6
  rw [Real.sqrt_zero] at h7
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h7.congr fun n => ?_)
  exact Real.sqrt_sq_eq_abs _

theorem jump_pos {z : ℂ} (hz : z ∈ H) : 0 < jumpExt 0 z ∧ jumpExt 0 z < 1 := by
  have hz' : 0 < z.im := hz
  have h1 : 0 < Complex.arg z := by
    rcases (Complex.arg_nonneg_iff.2 hz'.le).lt_or_eq with h | h
    · exact h
    · have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
  have h2 : Complex.arg z < π := lt_of_le_of_ne (Complex.arg_le_pi z) fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2; linarith
  rw [jumpExt_eq, Complex.ofReal_zero, sub_zero]
  have h3 := div_pos h1 Real.pi_pos
  have h4 := (div_lt_one Real.pi_pos).2 h2
  constructor <;> linarith

/-- The step from a node to a child which is not a cell. -/
theorem live_step {τ : Ty} {c : Curve} (hl : τ.live) (hc : Good c) {m : ℕ} (hm : val τ c m) (hl' : (cty τ m).live) {z : ℂ} (hz : z ∈ H) :
    (τ = .root ∨ τ.mean (localCoord (sch τ c m) z) * (cty τ m).mean z < 0 ∧ |τ.mean (localCoord (sch τ c m) z)| ≤ |(cty τ m).mean z|) ∧ (cty τ m).mean z ≠ 0 := by
  have hlam := Ty.lam_pos
  obtain ⟨j0, j1⟩ := jump_pos hz
  have hne : ∀ s, (Ty.side s).mean z ≠ 0 := fun s => by
    cases s
    · exact (mul_pos hlam j0).ne'
    · show lam 4 * jumpExt 0 z + -lam 4 ≠ 0; nlinarith
  have hv : markFirst m c := by unfold val at hm; rwa [ite_eq_left hl] at hm
  have hp := poc_of hc hv.1
  have hs := poc_side hc hv.1
  have hsch : sch τ c m = (poc c m).chart ∘ exchange := ite_eq_left hl
  have hF := (Cht.pocket hp).comp .exch
  rcases τ with _ | s | s
  · exact ⟨Or.inl rfl, hne _⟩
  · by_cases e : markedSide m = s
    · have h1 : cty (.side s) m = .side s.opp := ite_eq_left e
      rw [h1, hsch]
      refine ⟨Or.inr ⟨?_, ?_⟩, hne _⟩
      · obtain ⟨k0, k1⟩ := jump_pos (hF.at_pt hz).2
        cases s
        · show lam 4 * jumpExt 0 _ * (lam 4 * jumpExt 0 z + -lam 4) < 0
          exact mul_neg_of_pos_of_neg (mul_pos hlam k0) (by nlinarith)
        · show (lam 4 * jumpExt 0 _ + -lam 4) * (lam 4 * jumpExt 0 z) < 0
          exact mul_neg_of_neg_of_pos (by nlinarith) (mul_pos hlam j0)
      · have := mean_grow hp hz
        rw [hs, e] at this; exact this
    · have h1 : cty (.side s) m = .cell (markedSide m) := ite_eq_right e
      rw [h1] at hl'; exact hl'.elim
  · exact hl.elim

/-- No point stays in the nodes which are not cells while the increments tend to zero. -/
theorem no_chain {z : Cvs} (hz : ∀ n, Fine z n) {w : ℂ} (hlim : Tendsto (fun n => mn z (n + 1) w - mn z n w) atTop (𝓝 0)) : ∃ n, w ∉ alv z n := by
  by_contra hall
  push Not at hall
  have key : ∀ n, mn z (n + 1) w ≠ 0 ∧ (1 ≤ n → mn z n w * mn z (n + 1) w < 0 ∧ |mn z n w| ≤ |mn z (n + 1) w|) := by
    intro n
    obtain ⟨⟨i, m⟩, ⟨hi, hl⟩, u, hu, rfl⟩ := mem_iUnion₂.1 (hall (n + 1))
    have hF := cht_ok (hz (n + 1)) hi
    have hs := sch_ok (hz (n + 1)) hi
    have hli : (ty n i).live := by
      by_contra h
      have : cty (ty n i) m = ty n i := by
        cases hτ : ty n i with
        | root => rw [hτ] at h; exact absurd trivial h
        | side s => rw [hτ] at h; exact absurd trivial h
        | cell s => rfl
      have hl2 : (cty (ty n i) m).live := hl
      rw [this] at hl2; exact h hl2
    have e1 : localCoord (cht z (n + 1) (i, m)) u = localCoord (cht z n i) (localCoord (sch (ty n i) (z n i) m) u) := hs.comp_coord hu
    have m1 := mn_at (hz (n + 1)) hi hu
    have m2 := mn_at (hz n) hi.1 (hs.at_pt hu).2
    rw [← e1] at m2
    rw [m1, m2]
    obtain ⟨h1, h2⟩ := live_step hli (hz (n + 1) n (by omega) i hli).1 hi.2 hl hu
    refine ⟨h2, fun hn => h1.resolve_left fun h => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hne : ∀ (τ : Ty) k, cty τ k ≠ .root := fun τ k => by
      rcases τ with _ | s | s
      · exact fun h => by cases h
      · unfold cty Ty.ct; dsimp only; split_ifs <;> exact fun h => by cases h
      · exact fun h => by cases h
    exact hne _ _ h
  have h1 : ∀ n, |mn z 1 w| ≤ |mn z (n + 1) w| := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans ((key (n + 1)).2 (by omega)).2
  have h0 : 0 < |mn z 1 w| := abs_pos.2 (key 0).1
  obtain ⟨n, hn⟩ := (((tendsto_zero_iff_abs_tendsto_zero _).1 hlim).eventually (gt_mem_nhds h0)).and (eventually_ge_atTop 1) |>.exists
  obtain ⟨h2, h3⟩ := (key n).2 hn.2
  have h4 := h1 n
  have h5 : |mn z (n + 1) w - mn z n w| < |mn z 1 w| := hn.1
  have h6 : |mn z (n + 1) w| ≤ |mn z (n + 1) w - mn z n w| := by
    rcases mul_neg_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_neg b, abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos b, abs_of_pos (by linarith)]; linarith
  linarith

/-- **Absorption.** -/
theorem absorb : ∀ᵐ ω ∂smp, ∀ᵐ w ∂(volume : Measure ℂ), w ∈ H → ∃ n, w ∉ alv (cv ω) n := by
  have h1 : ∀ᵐ ω ∂smp, ∀ k : ℕ, ∀ᵐ w ∂(volume : Measure ℂ), w ∈ H ∩ Metric.ball 0 k → Tendsto (fun n => E (n + 1) (ω, w) - E n (ω, w)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun k => ?_
    have hK : MeasurableSet (H ∩ Metric.ball (0 : ℂ) k) := hWin.isOpen.measurableSet.inter measurableSet_ball
    have h2 := incr_lim hK inter_subset_left ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    exact (Measure.ae_ae_of_ae_prod h2).mono fun ω h => (ae_restrict_iff' hK).1 h
  filter_upwards [h1, ae_Sm] with ω hω hS
  filter_upwards [ae_all_iff.2 hω] with w hw hwH
  obtain ⟨k, hk⟩ := exists_nat_gt ‖w‖
  refine no_chain (fun n => Sm_fine (hS n)) ?_
  refine (hw k ⟨hwH, by simpa using hk⟩).congr fun n => ?_
  show mnS _ _ - mnS _ _ = _
  rw [mnS, mnS, ite_eq_left (hS _), ite_eq_left (hS _)]

end CriticalFK.P210
