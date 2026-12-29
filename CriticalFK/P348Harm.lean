import CriticalFK.P53PinnedLaws
import MoT.S03A9AB
import LQGMetric.Field.StandardBorelDist

/-! P348: exponential moments of the harmonic part of the field in a small disk, with one constant for all positions of the disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open LQGMetric LQGMetric.GM QuantumZipper
open InteractingSLE.GFF (IsMarkovDecomposition IsHarmRep restrictDist bumpTest bumpMass bumpMass_pos bumpFun)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348

/-- The zero boundary field in a disk of fixed size ρ inside U, moved to any place z: the harmonic part is bounded on the
concentric disk of radius κ by one function Y of it, whose exponential moments do not depend on z. -/
theorem harm_sup_unif {U : Window} (hU : Bornology.IsBounded (U : Set ℂ)) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : κ < ρ) :
    ∃ M : ℝ → ℝ≥0∞, (∀ t, M t ≠ ⊤) ∧ ∀ z : ℂ, S01.diskWindow z ρ ≤ U →
      ∀ {P : Measure (Fld U)} [IsProbabilityMeasure P] {hV : Fld U → Fld U}, IsZeroBoundaryGFF U id P →
        IsMarkovDecomposition (S01.diskWindow z ρ) U id hV P →
      ∃ Y : Fld U → ℝ, Measurable Y ∧ (∀ T, 0 ≤ Y T) ∧ (∀ t, 0 ≤ t → ∫⁻ h, ENNReal.ofReal (Real.exp (t * Y (h - hV h))) ∂P ≤ M t) ∧
        ∀ᵐ h ∂P, ∀ g, IsHarmRep (S01.diskWindow z ρ) (restrictDist (S01.diskWindow z ρ) (h - hV h)) g →
          ∀ v ∈ Metric.closedBall z κ, |g v| ≤ Y (h - hV h) := by
  set δ₁ := (ρ - κ) / 4 with hδ₁
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; linarith
  set m : ℝ := δ₁ ^ 2 * bumpMass with hm
  have hm0 : 0 < m := mul_pos (by positivity) bumpMass_pos
  set b : ℝ := δ₁ ^ (1 / 4 : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hδ₁0 _
  have hb4 : b ^ 4 = δ₁ := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hδ₁0.le]; norm_num
  obtain ⟨C, hC0, hC⟩ := MoT.S03A3.var_le hU
  set A : ℝ≥0∞ := volume (Metric.closedBall (0 : ℂ) (κ + 2 * δ₁)) with hA
  have hAt : A ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (expNegInvGlue 1) / ENNReal.ofReal m with hc
  have hm1 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  have hct : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hm1
  let B : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp ((t / m) ^ 2 * (C * (expNegInvGlue 1) ^ 2 * b ^ 15) / 2)) * A
  have hB : ∀ t, B t ≠ ⊤ := fun t => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt
  refine ⟨fun t => 1 + c * (B t + B (-t)), fun t => ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top hct (ENNReal.add_ne_top.2 ⟨hB t, hB _⟩)⟩, fun z hVU P _ hV hh hd => ?_⟩
  set V := S01.diskWindow z ρ with hVdef
  let K' := Metric.closedBall z (κ + 2 * δ₁)
  have hK'm : MeasurableSet K' := Metric.isClosed_closedBall.measurableSet
  have hBy : ∀ y ∈ K', Metric.closedBall y δ₁ ⊆ (V : Set ℂ) := fun y hy =>
    Metric.closedBall_subset_ball' (by have := Metric.mem_closedBall.1 hy; rw [hδ₁] at this ⊢; linarith)
  have hBw : ∀ w ∈ Metric.closedBall z (κ + δ₁), Metric.closedBall w δ₁ ⊆ K' := fun w hw =>
    Metric.closedBall_subset_closedBall' (by have := Metric.mem_closedBall.1 hw; linarith)
  have hKK' : Metric.closedBall z (κ + δ₁) ⊆ K' := Metric.closedBall_subset_closedBall (by linarith)
  have hK'V : K' ⊆ (V : Set ℂ) := fun y hy => hBy y hy (Metric.mem_closedBall_self hδ₁0.le)
  set Rm : Fld U → Fld U := fun h => h - hV h with hR
  have hRm : Measurable Rm := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hh.measurable).sub ((measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable)
  have hae0 : ∀ᵐ h ∂P, ∃ g, IsHarmRep V (restrictDist V (Rm h)) g := hd.ae_harmonic
  have hae : ∀ᵐ T ∂(P.map Rm), ∃ g, IsHarmRep V (restrictDist V T) g := MoT.S03F2.ae_law hRm hae0
  obtain ⟨S, G, hS, hS0, hGm, hSr, hG⟩ := InteractingSLE.GFF.exists_measurable_harmonic_version hVU measurable_id hae
  have hRS : ∀ᵐ ω ∂P, Rm ω ∈ S := by
    rw [Measure.map_apply hRm hS.compl] at hS0
    exact ae_iff.2 hS0
  let E : ℝ → Fld U → ℝ≥0∞ := fun t T => ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * G (T, y)))
  have hEj : ∀ t : ℝ, Measurable fun p : Fld U × ℂ => ENNReal.ofReal (Real.exp (t * G p)) := fun t => by fun_prop
  have hEm : ∀ t, Measurable (E t) := fun t => (hEj t).lintegral_prod_right'
  have hEf : ∀ t, ∫⁻ ω, E t (Rm ω) ∂P ≤ B t := by
    intro t
    have hpt : ∀ y ∈ K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (Rm ω, y))) ∂P ≤
        ENNReal.ofReal (Real.exp ((t / m) ^ 2 * (C * (expNegInvGlue 1) ^ 2 * b ^ 15) / 2)) := by
      intro y hy
      have hBU := (hBy y hy).trans hVU
      let σ : Test U := bumpTest y hδ₁0 hBU
      have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (Rm ω, y))) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t / m * (ω σ - hV ω σ))) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hRS] with ω hω
        obtain ⟨g, hg⟩ := hSr _ hω
        have h2 : ω σ - hV ω σ = g y * m := InteractingSLE.GFF.apply_bumpTest_of_isHarmRep hVU hg hδ₁0 (hBy y hy)
        rw [hG _ hω g hg y (hK'V hy), h2]
        congr 2
        field_simp
      rw [h1]
      have h7 := InteractingSLE.GFF.lintegral_exp_sub_markov (t := t / m) hh hd σ
        ((InteractingSLE.GFF.tsupport_bumpFun_subset hδ₁0).trans (hBy y hy))
      simp only [id] at h7
      rw [h7]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h3 := hC σ y b (expNegInvGlue 1) hb0 (expNegInvGlue.nonneg 1)
        (fun x => by
          change |bumpFun y δ₁ x| ≤ _
          rw [abs_of_nonneg (InteractingSLE.GFF.bumpFun_nonneg _ _ _)]
          exact InteractingSLE.GFF.bumpFun_le _ _ _)
        (fun x hx => InteractingSLE.GFF.bumpFun_eq_zero hδ₁0 (by rw [hb4] at hx; rw [dist_eq_norm]; exact hx.le))
      have h4 : 0 ≤ zeroGFFTestCov (V : Set ℂ) (bumpFun y δ₁) (bumpFun y δ₁) :=
        zeroGFFTestCov_self_nonneg (zbAdmissible_of_isBounded (hU.subset hVU)) (bumpTest y hδ₁0 (hBy y hy))
      have h5 : zeroGFFTestCov (U : Set ℂ) σ σ - zeroGFFTestCov (V : Set ℂ) σ σ ≤ C * (expNegInvGlue 1) ^ 2 * b ^ 15 :=
        (sub_le_self _ h4).trans h3
      gcongr
    have h6 : ∫⁻ ω, E t (Rm ω) ∂P = ∫⁻ y in K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G (Rm ω, y))) ∂P :=
      lintegral_lintegral_swap ((hEj t).comp ((hRm.comp measurable_fst).prodMk measurable_snd)).aemeasurable
    rw [h6]
    refine (setLIntegral_mono' hK'm hpt).trans (le_of_eq ?_)
    rw [setLIntegral_const]
    congr 1
    rw [hA, Measure.addHaar_closedBall_center]
  -- the bound at one point
  have key : ∀ᵐ ω ∂P, ∀ g, IsHarmRep V (restrictDist V (Rm ω)) g → ∀ w ∈ Metric.closedBall z (κ + δ₁), ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (t * |g w|)) ≤ c * (E t (Rm ω) + E (-t) (Rm ω)) := by
    filter_upwards [hRS] with ω hω g hg w hw t
    have key : ∀ t : ℝ, ENNReal.ofReal (Real.exp (t * g w)) ≤ c * E t (Rm ω) := fun t => by
      have h1 := InteractingSLE.GFF.ofReal_exp_mul_le_lintegral_of_harmonic V.isOpen hg.1 hδ₁0 (hBy w (hKK' hw)) t (hBw w hw)
      have h2 : ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * g y)) = E t (Rm ω) :=
        setLIntegral_congr_fun hK'm fun y hy => by simp only [hG _ hω g hg y (hK'V hy)]
      rw [h2, ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
      rw [hc, ENNReal.mul_comm_div, mul_div_assoc', ENNReal.le_div_iff_mul_le (Or.inl hm1) (Or.inl ENNReal.ofReal_ne_top)]
      exact h1
    rcases abs_choice (g w) with h1 | h1
    · rw [h1]; exact (key t).trans (by gcongr; exact le_self_add)
    · rw [h1, show t * -g w = -t * g w by ring]; exact (key (-t)).trans (by gcongr; exact le_add_self)
  -- the supremum over rational points
  let pt : ℚ × ℚ → ℂ := fun q => ⟨q.1, q.2⟩
  let F : ℚ × ℚ → Fld U → ℝ := fun q T => if pt q ∈ Metric.ball z (κ + δ₁) then |G (T, pt q)| else 0
  have hF0 : ∀ q T, 0 ≤ F q T := fun q T => by simp only [F]; split_ifs <;> positivity
  have hFm : ∀ q, Measurable (F q) := fun q => by
    simp only [F]
    split_ifs
    · exact (hGm.comp (measurable_id.prodMk measurable_const)).abs
    · exact measurable_const
  refine ⟨fun T => ⨆ q, F q T, Measurable.iSup hFm, fun T => Real.iSup_nonneg fun q => hF0 q T, fun t ht => ?_, ?_⟩
  · have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (t * ⨆ q, F q (Rm ω))) ≤ 1 + c * (E t (Rm ω) + E (-t) (Rm ω)) := by
      filter_upwards [key, hRS] with ω hk hω
      obtain ⟨g, hg⟩ := hSr _ hω
      by_cases htop : c * (E t (Rm ω) + E (-t) (Rm ω)) = ⊤
      · rw [htop]; simp
      rcases ht.eq_or_lt with rfl | ht0
      · simp
      set D := (1 + c * (E t (Rm ω) + E (-t) (Rm ω))).toReal with hD
      have hDt : 1 + c * (E t (Rm ω) + E (-t) (Rm ω)) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, htop⟩
      have hD1 : 1 ≤ D := by
        rw [hD, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hDt le_self_add
      have h2 : ∀ q, F q (Rm ω) ≤ Real.log D / t := by
        intro q
        rw [le_div_iff₀ ht0, mul_comm]
        simp only [F]
        split_ifs with hq
        · rw [Real.le_log_iff_exp_le (by linarith)]
          have hq' := Metric.ball_subset_closedBall hq
          have h3 := hk g hg (pt q) hq' t
          rw [hG _ hω g hg _ (hK'V (hKK' hq'))]
          have h4 := ENNReal.toReal_mono hDt (h3.trans le_add_self)
          rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
        · rw [mul_zero]; exact Real.log_nonneg hD1
      have h5 : t * (⨆ q, F q (Rm ω)) ≤ Real.log D := by
        have := ciSup_le h2
        rwa [le_div_iff₀ ht0, mul_comm] at this
      rw [← ENNReal.ofReal_toReal hDt]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hD, ← Real.exp_log (show 0 < D by linarith)]
      exact Real.exp_le_exp.2 h5
    refine (lintegral_mono_ae h1).trans ?_
    have a1 : Measurable fun ω => E t (Rm ω) := (hEm t).comp hRm
    have a2 : Measurable fun ω => E (-t) (Rm ω) := (hEm (-t)).comp hRm
    have a3 : Measurable fun ω => E t (Rm ω) + E (-t) (Rm ω) := a1.add a2
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ a3,
      lintegral_add_left a1]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (hEf t) (hEf (-t))))
  · filter_upwards [hRS] with ω hω g hg v hv
    have hcont : ContinuousOn g (V : Set ℂ) := fun x hx => (hg.1 x hx).1.continuousAt.continuousWithinAt
    have hKc : IsCompact (Metric.closedBall z (κ + δ₁)) := isCompact_closedBall _ _
    obtain ⟨Bd, hBd⟩ := (hKc.image_of_continuousOn (hcont.mono (hKK'.trans hK'V)).abs).bddAbove
    have hbdd : BddAbove (range fun q => F q (Rm ω)) := by
      refine ⟨max Bd 0, ?_⟩
      rintro _ ⟨q, rfl⟩
      simp only [F]
      split_ifs with hq
      · have hq' := Metric.ball_subset_closedBall hq
        rw [hG _ hω g hg _ (hK'V (hKK' hq'))]
        exact (hBd ⟨_, hq', rfl⟩).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hdense : DenseRange pt := by
      have h1 : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
      have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1 Complex.equivRealProdCLM.symm.continuous
      convert h2 using 1
      funext q; exact Complex.ext rfl rfl
    have hvb : v ∈ Metric.ball z (κ + δ₁) := Metric.closedBall_subset_ball (by linarith) hv
    have hvV := hK'V (hKK' (Metric.ball_subset_closedBall hvb))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hca : ContinuousAt g v := (hg.1 v hvV).1.continuousAt
    obtain ⟨O, hO, hOo, hvO⟩ := eventually_nhds_iff.1 ((Metric.continuousAt_iff'.1 hca ε hε).and (Metric.isOpen_ball.mem_nhds hvb))
    obtain ⟨q, hq⟩ := hdense.exists_mem_open hOo ⟨v, hvO⟩
    obtain ⟨h1, h2'⟩ := hO _ hq
    have h2 : pt q ∈ Metric.ball z (κ + δ₁) := h2'
    have h3 : F q (Rm ω) = |g (pt q)| := by
      simp only [F]
      rw [if_pos h2, hG _ hω g hg _ (hK'V (hKK' (Metric.ball_subset_closedBall h2)))]
    have h4 : |g (pt q)| ≤ ⨆ q, F q (Rm ω) := h3 ▸ le_ciSup hbdd q
    rw [Real.dist_eq] at h1
    have h5 := abs_sub_abs_le_abs_sub (g v) (g (pt q))
    rw [abs_sub_comm] at h5
    linarith

end CriticalFK.P348
