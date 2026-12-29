import CriticalFK.P131Paths
import CriticalFK.P121Analytic

/-! P131: the access bound of a strip field gives the network bound in every bounded chart, for the
points of the circle which are limits of flat points with a small right tail. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06

theorem points_dWin : points dWin = Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.interior_eq

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < Real.pi := by
  rw [_root_.IGBlueprint.Lib.N76_1Readings.points_strip]; exact Iff.rfl

theorem add_I_ne {w : ℂ} (h : 0 ≤ w.im) : w + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e
  simp at this; linarith

theorem sq_norm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem cayley_le {w : ℂ} (h : 0 ≤ w.im) : ‖S04.cayley w‖ ≤ 1 := by
  have h1 := norm_pos_iff.2 (add_I_ne h)
  rw [S04.cayley, norm_div, div_le_one h1]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h1.le two_ne_zero).1 ?_
  rw [sq_norm, sq_norm]; simp; nlinarith

theorem cayley_lt {w : ℂ} (h : 0 < w.im) : ‖S04.cayley w‖ < 1 := by
  have h1 := norm_pos_iff.2 (add_I_ne h.le)
  rw [S04.cayley, norm_div, div_lt_one h1]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) h1.le two_ne_zero).1 ?_
  rw [sq_norm, sq_norm]; simp; nlinarith

theorem exp_im_nonneg {z : ℂ} (h : 0 ≤ z.im) (h' : z.im ≤ Real.pi) : 0 ≤ (Complex.exp z).im := by
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h h')

theorem exp_im_pos {z : ℂ} (h : z ∈ points quantumStrip) : 0 < (Complex.exp z).im := by
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mem_strip.1 h).1 (mem_strip.1 h).2)

theorem compactify_le {z : ℂ} (h : 0 ≤ z.im) (h' : z.im ≤ Real.pi) :
    compactify z ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (cayley_le (exp_im_nonneg h h'))

theorem compactify_flat {z : ℂ} (h : z.im = 0 ∨ z.im = Real.pi) :
    compactify z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rcases h with h | h
  · exact compactify_le h.ge (h.le.trans Real.pi_pos.le)
  · exact compactify_le (h.ge.trans' Real.pi_pos.le) h.le

theorem compactify_lt {z : ℂ} (h : z ∈ points quantumStrip) : compactify z ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (cayley_lt (exp_im_pos h))

theorem image_bound {γ θ s : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) (hα : 0 ≤ alpha γ θ)
    {h G : StripField} {m : Measure ℂ} {K : ℝ≥0∞} (acc : AccessBoundLocal γ θ s G m K)
    {A : ℂ → ℂ} (hAc : ContinuousOn A (Metric.closedBall 0 1))
    (hAm : MapsTo A (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hφ : Conf (A ∘ compactify) quantumStrip dWin)
    (H : ∀ p : InteriorPath (points quantumStrip),
      length (unitProxy γ h) ((A ∘ compactify) ∘ p.1) 0 1 =
        weightedLength (localProxy quantumStrip G)
          (fun z => ENNReal.ofReal (‖deriv (A ∘ compactify) z‖ ^ chargeWeight γ)) p.1)
    {A₀ : Set ℂ} {τ : ℝ≥0∞} (hA : A₀ ⊆ Metric.closedBall 0 1)
    (tail : ∀ y ∈ A₀, ∀ ε > 0, ∃ z : ℂ, (z.im = 0 ∨ z.im = Real.pi) ∧
      dist (A (compactify z)) y < ε ∧
      m {w | w.im = z.im ∧ z.re ≤ w.re} / ENNReal.ofReal s ≤ τ) :
    ImageBound γ h A₀ (K * ENNReal.ofReal (s ^ beta γ) * τ ^ alpha γ θ) := by
  intro F hF hFc n a ha ε hε
  have hε2 := half_pos hε
  -- approximating flat points
  have h1 : ∀ i, ∃ z : ℂ, (z.im = 0 ∨ z.im = Real.pi) ∧
      dist (F (A (compactify z))) (a i) < ε / 2 ∧
      m {w | w.im = z.im ∧ z.re ≤ w.re} / ENNReal.ofReal s ≤ τ := by
    intro i
    obtain ⟨y, hy, e⟩ := ha i
    obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1 (hFc y (hA hy)) _ hε2
    obtain ⟨z, z1, z2, z3⟩ := tail y hy d hd
    exact ⟨z, z1, e ▸ hd' (hAm (compactify_flat z1)) z2, z3⟩
  choose z z1 z2 z3 using h1
  have hu : UniformContinuousOn (F ∘ A) (Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous (hFc.comp hAc hAm)
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 hu _ hε2
  obtain ⟨v, hv, -, p, hp⟩ := acc true n z z1 (min ε d) (lt_min hε hd)
  have hφc : ContinuousOn (A ∘ compactify) (points quantumStrip) := hφ.diff.continuousOn
  -- a continuous extension of the image path
  have hq : ∀ i, ∃ q : InteriorPath (points dWin), ∀ t ∈ Icc (0 : ℝ) 1, q.1 t = (A ∘ compactify) ((p i).1 t) := by
    intro i
    have hc : ContinuousOn (fun t : ℝ => (A ∘ compactify) ((p i).1 t)) (Icc 0 1) :=
      hφc.comp (p i).1.continuous.continuousOn (p i).2
    refine ⟨⟨⟨IccExtend zero_le_one ((Icc 0 1).domRestrict fun t : ℝ => (A ∘ compactify) ((p i).1 t)), (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'⟩, fun t ht => ?_⟩, fun t ht => ?_⟩
    · show IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ => (A ∘ compactify) ((p i).1 t)) t ∈ points dWin
      exact (IccExtend_of_mem zero_le_one ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ => (A ∘ compactify) ((p i).1 t)) ht) ▸ hφ.maps ((p i).2 t ht)
    · exact IccExtend_of_mem zero_le_one ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ => (A ∘ compactify) ((p i).1 t)) ht
  choose q hq using hq
  refine ⟨(A ∘ compactify) v, hφ.maps hv, q, fun i => ?_⟩
  obtain ⟨p0, p1, p2⟩ := hp i
  refine ⟨by rw [hq i 0 ⟨le_rfl, zero_le_one⟩, p0], ?_, ?_⟩
  · rw [hq i 1 ⟨zero_le_one, le_rfl⟩]
    refine (dist_triangle _ (F (A (compactify (z i)))) _).trans_lt ?_
    have := hd' (compactify ((p i).1 1))
      (Metric.ball_subset_closedBall (compactify_lt ((p i).2 1 ⟨zero_le_one, le_rfl⟩)))
      (compactify (z i)) (compactify_flat (z1 i)) (p1.trans_le (min_le_right _ _))
    simp only [Function.comp_apply] at this ⊢
    linarith [z2 i]
  · have e : weightedLength (unitProxy γ h) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) (q i).1 =
        weightedLength (unitProxy γ h) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ))
          ((A ∘ compactify) ∘ (p i).1) := by
      have L : ∀ {f g : ℝ → ℂ} (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞), (∀ t ∈ Icc (0 : ℝ) 1, f t = g t) →
          weightedLength D w f ≤ weightedLength D w g := by
        intro f g D w hfg
        rw [weightedLength_eq, weightedLength_eq]
        refine iSup_le fun P => le_trans (le_of_eq ?_) (le_wl P.2.1 P.2.2.1 P.2.2.2)
        have b0 : ∀ i, 0 ≤ P.1.2 i := fun i => P.2.2.1.symm.le.trans (P.2.1 (Nat.zero_le i))
        have b1 : ∀ i ≤ P.1.1, P.1.2 i ≤ 1 := fun i hi => (P.2.1 hi).trans P.2.2.2.le
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        congr 1
        · refine iInf_congr fun u => iInf_congr fun hu => ?_
          rw [hfg u ⟨(b0 i).trans hu.1, hu.2.trans (b1 _ hi)⟩]
        · unfold length
          refine iSup_congr fun k => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun t0 =>
            iSup_congr fun t1 => Finset.sum_congr rfl fun j hj => ?_
          have hj := Finset.mem_range.1 hj
          have c : ∀ j ≤ k, t j ∈ Icc (0 : ℝ) 1 := fun j hj =>
            ⟨((b0 i).trans t0.symm.le).trans (ht (Nat.zero_le j)), ((ht hj).trans t1.le).trans (b1 _ hi)⟩
          rw [hfg _ (c j hj.le), hfg _ (c (j + 1) hj)]
      exact le_antisymm (L _ _ (hq i)) (L _ _ fun t ht => (hq i t ht).symm)
    rw [e]
    have hFφ : Conf (F ∘ (A ∘ compactify)) quantumStrip dWin := hF.comp hφ
    have hw := (P121.U4_6_weight_of γ hγ _ hFφ.diff (fun z hz => points_dWin ▸ hFφ.maps hz)).2
    refine (weighted_push H (W := upperWeight γ) (fun z hz => ?_) (p i)).trans (p2.trans ?_)
    · refine le_trans (le_of_eq ?_) (hw z hz)
      have dF : DifferentiableAt ℂ F ((A ∘ compactify) z) :=
        (hF.diff _ (hφ.maps hz)).differentiableAt (dWin.isOpen.mem_nhds (hφ.maps hz))
      have dφ : DifferentiableAt ℂ (A ∘ compactify) z :=
        (hφ.diff z hz).differentiableAt (quantumStrip.isOpen.mem_nhds hz)
      rw [deriv_comp z dF dφ, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    · refine add_le_add (mul_le_mul_right ?_ _) (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      exact ENNReal.rpow_le_rpow (by simpa using z3 i) hα

theorem imageBound_mono {γ : ℝ} {h : StripField} {A B : Set ℂ} {T T' : ℝ≥0∞} (H : ImageBound γ h B T)
    (hA : A ⊆ B) (hT : T ≤ T') : ImageBound γ h A T' := by
  intro F hF hFc n a ha ε hε
  obtain ⟨v, hv, p, hp⟩ := H F hF hFc n a (fun i => image_mono hA (ha i)) ε hε
  exact ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.trans (add_le_add hT le_rfl)⟩⟩

/-- Without a bound on the length there are always common networks. -/
theorem imageBound_top {γ : ℝ} {h : StripField} {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) :
    ImageBound γ h A ⊤ := by
  intro F hF hFc n a ha ε hε
  have key : ∀ i, ∃ y ∈ Metric.ball (0 : ℂ) 1, dist (F y) (a i) < ε := by
    intro i
    obtain ⟨y, hy, e⟩ := ha i
    obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1 (hFc y (hA hy)) ε hε
    have hcl : y ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact hA hy
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hcl d hd
    exact ⟨w, hw, e ▸ hd' (Metric.ball_subset_closedBall hw) (by rwa [dist_comm])⟩
  choose y hy hy' using key
  refine ⟨0, points_dWin ▸ Metric.mem_ball_self one_pos,
    fun i => ⟨⟨fun t : ℝ => (t : ℂ) * y i, by fun_prop⟩, fun t ht => ?_⟩, fun i => ⟨by simp, ?_, by simp⟩⟩
  · rw [points_dWin, mem_ball_zero_iff]
    show ‖(t : ℂ) * y i‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 (hy i))
  · simpa using hy' i

/-- The bound is closed from above in the constant. -/
theorem imageBound_closed {γ : ℝ} {h : StripField} {A : Set ℂ} {T : ℝ≥0∞}
    (hA : A ⊆ Metric.closedBall 0 1) (H : ∀ T' > T, ImageBound γ h A T') : ImageBound γ h A T := by
  rcases eq_or_ne T ⊤ with rfl | hT
  · exact imageBound_top hA
  intro F hF hFc n a ha ε hε
  have hε2 := half_pos hε
  obtain ⟨v, hv, p, hp⟩ := H (T + ENNReal.ofReal (ε / 2))
    (ENNReal.lt_add_right hT (ENNReal.ofReal_pos.2 hε2).ne') F hF hFc n a ha (ε / 2) hε2
  refine ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1.trans (half_lt_self hε), (hp i).2.2.trans ?_⟩⟩
  rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end CriticalFK.P131
