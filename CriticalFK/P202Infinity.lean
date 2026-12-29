import CriticalFK.P202Cells

/-! P202: in a domain which contains a neighbourhood of infinity the two-valued set is almost surely bounded. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric QuantumZipper
open scoped ENNReal

namespace CriticalFK.P202
open S10 Lib.N30_2AnnulusBumps

/-- The bump on the annulus about the origin, in a domain which need not contain the origin. -/
def farBump (U : Window) (r : ℝ) (hr : 0 < r) (t : ℝ) : Test U :=
  asTest U (bump (U := (⊤ : Window)) 0 r hr (fun _ _ => trivial) t)

variable {U : Window} {R₀ r : ℝ} (hR₀ : 0 < R₀) (h4 : 4 * R₀ < r) (hC : (points U)ᶜ ⊆ closedBall 0 R₀) (hr : 0 < r)
  (t : ℝ)
include hR₀ h4 hC

theorem far_ts : tsupport (bump (U := (⊤ : Window)) 0 r hr (fun _ _ => trivial) t : ℂ → ℝ) ⊆ points U := by
  refine (tsupport_bump hr _ t).trans fun w hw => ?_
  by_contra h
  have h1 := mem_closedBall_zero_iff.1 (hC h)
  have h2 := hw.1
  rw [sub_zero] at h2
  linarith

theorem farBump_coe : (farBump U r hr t : ℂ → ℝ) = bump (U := (⊤ : Window)) 0 r hr (fun _ _ => trivial) t :=
  Lib.N2_3.coe_asTest _ (far_ts hR₀ h4 hC hr t)

theorem far_cov_le {A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) {K : Set ℂ} (hKA : K ⊆ (A : Set ℂ)ᶜ)
    (hK : IsPreconnected K) (h1 : ∃ w ∈ K, dist w 0 ≤ r / 2) (h2 : ∃ w ∈ K, 2 * r ≤ dist w 0) :
    greenCov (points A) (farBump U r hr t) (farBump U r hr t) ≤ t ^ 2 * upC := by
  have hT : closedBall (0 : ℂ) (2 * r) ⊆ ((⊤ : Window) : Set ℂ) := fun _ _ => trivial
  have e0 := farBump_coe hR₀ h4 hC hr t
  refine (Lib.N30_2AnnulusPairing.ambient_cov_le_annulus hU hAU (farBump U r hr t) (z := 0) (a := r / 2) (b := 2 * r)
    (by positivity) (by rw [e0]; exact tsupport_bump hr hT t) fun s hs => ?_).trans ?_
  · obtain ⟨w, hw, hwK⟩ := exists_sphere_mem hK h1 h2 hs
    exact ⟨w, hw, hKA hwK⟩
  · have h := annulusBump_weighted_sq_le 0 r hr hT
    have e : ∫ w, (farBump U r hr t w * ‖w - 0‖) ^ 2 =
        t ^ 2 * ∫ w, (annulusBump 0 r hr hT w * ‖w - 0‖) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show (farBump U r hr t w * ‖w - 0‖) ^ 2 = _
      rw [e0]
      show (t * annulusBump 0 r hr hT w * ‖w - 0‖) ^ 2 = _
      ring
    rw [e]
    unfold upC
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t ^ 2 * (2 * Real.pi) ^ 3)
    linarith

theorem le_far_cov (hU : ZBAdmissible U) :
    t ^ 2 * (Real.log (r / (4 * R₀)) / 256) ≤ greenCov (points U) (farBump U r hr t) (farBump U r hr t) := by
  have h2r : 0 < 2 * r := by positivity
  set R : ℝ := 4 * r * (r / (4 * R₀)) with hR
  have hq : 1 < r / (4 * R₀) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hRr : 2 * (2 * r) < R := by rw [hR]; nlinarith
  have hrr : 2 * R₀ < r / 2 := by linarith
  set L := Real.log (r / (4 * R₀)) with hL'
  have hL : 0 < L := Real.log_pos hq
  let f₁ : ℂ → ℝ := MarkovGermVer.logInf (2 * r) R
  let f₂ : ℂ → ℝ := MarkovGermVer.logInf R₀ (r / 2)
  have hc1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁ := MarkovGermVer.contDiff_logInf h2r hRr
  have hc2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂ := MarkovGermVer.contDiff_logInf hR₀ hrr
  let f : ℂ → ℝ := fun x => f₁ x - f₂ x
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hc1.sub hc2
  have hts : tsupport f ⊆ closedBall 0 R ∩ (ball 0 (2 * R₀))ᶜ := by
    refine closure_minimal (fun x hx => ⟨?_, ?_⟩) (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
    · by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      apply hx
      show f₁ x - f₂ x = 0
      rw [show f₁ x = 0 from MarkovGermVer.logInf_eq_zero h2r hRr h.le,
        show f₂ x = 0 from MarkovGermVer.logInf_eq_zero hR₀ hrr (by linarith), sub_self]
    · intro h
      rw [mem_ball_zero_iff] at h
      apply hx
      show f₁ x - f₂ x = 0
      rw [show f₁ x = 1 from MarkovGermVer.logInf_eq_one h2r hRr (by linarith),
        show f₂ x = 1 from MarkovGermVer.logInf_eq_one hR₀ hrr h.le, sub_self]
  have hf : f ∈ zeroSpace (U : Set ℂ) := by
    refine ⟨hfs, (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f)
      (hts.trans inter_subset_left), fun x hx => ?_⟩
    by_contra h
    have h1 := mem_closedBall_zero_iff.1 (hC h)
    exact (hts hx).2 (mem_ball_zero_iff.2 (by linarith))
  have hE : dirichletEnergyOn (U : Set ℂ) f ≤ 256 / L := by
    rw [K3.energy_eq_of_tsupport_subset hf.2.2]
    have i1 := MarkovGermVer.integral_norm_fderiv_logInf_sq_le h2r hRr
    have i2 := MarkovGermVer.integral_norm_fderiv_logInf_sq_le hR₀ hrr
    have e1 : R / (2 * (2 * r)) = r / (4 * R₀) := by rw [hR]; field_simp; ring
    have e2 : r / 2 / (2 * R₀) = r / (4 * R₀) := by field_simp; ring
    rw [e1] at i1
    rw [e2] at i2
    have hcs1 : HasCompactSupport f₁ := HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact MarkovGermVer.logInf_eq_zero h2r hRr hx.le
    have hcs2 : HasCompactSupport f₂ := HasCompactSupport.intro (isCompact_closedBall 0 (r / 2)) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact MarkovGermVer.logInf_eq_zero hR₀ hrr hx.le
    have hint : ∀ {g : ℂ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
        Integrable fun x => ‖fderiv ℝ g x‖ ^ 2 := fun {g} hg hgc => by
      have h1 : Continuous fun x => ‖fderiv ℝ g x‖ ^ 2 := (hg.continuous_fderiv (by simp)).norm.pow 2
      refine h1.integrable_of_hasCompactSupport ?_
      have h2 := hgc.fderiv (𝕜 := ℝ)
      exact h2.comp_left (g := fun v => ‖v‖ ^ 2) (by simp)
    have h3 : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ ∫ x, (2 * ‖fderiv ℝ f₁ x‖ ^ 2 + 2 * ‖fderiv ℝ f₂ x‖ ^ 2) := by
      refine integral_mono (hint hfs hf.2.1) (((hint hc1 hcs1).const_mul 2).add ((hint hc2 hcs2).const_mul 2)) fun x => ?_
      show ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * ‖fderiv ℝ f₁ x‖ ^ 2 + 2 * ‖fderiv ℝ f₂ x‖ ^ 2
      have e : fderiv ℝ f x = fderiv ℝ f₁ x - fderiv ℝ f₂ x :=
        fderiv_fun_sub (hc1.differentiable (by simp) x) (hc2.differentiable (by simp) x)
      rw [e]
      have h4 := norm_sub_le (fderiv ℝ f₁ x) (fderiv ℝ f₂ x)
      nlinarith [sq_nonneg (‖fderiv ℝ f₁ x‖ - ‖fderiv ℝ f₂ x‖), norm_nonneg (fderiv ℝ f₁ x - fderiv ℝ f₂ x),
        norm_nonneg (fderiv ℝ f₁ x), norm_nonneg (fderiv ℝ f₂ x)]
    rw [integral_add ((hint hc1 hcs1).const_mul 2) ((hint hc2 hcs2).const_mul 2), integral_const_mul,
      integral_const_mul] at h3
    calc (2 * Real.pi)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (2 * (2 * Real.pi * K3.logCutoffConst ^ 2 / L) +
            2 * (2 * Real.pi * K3.logCutoffConst ^ 2 / L)) :=
          mul_le_mul_of_nonneg_left (h3.trans (add_le_add (mul_le_mul_of_nonneg_left i1 zero_le_two)
            (mul_le_mul_of_nonneg_left i2 zero_le_two))) (by positivity)
      _ = 256 / L := by
          rw [K3.logCutoffConst]; field_simp; norm_num
  have hT : closedBall (0 : ℂ) (2 * r) ⊆ ((⊤ : Window) : Set ℂ) := fun _ _ => trivial
  have hI : ∫ x, f x * farBump U r hr t x = t := by
    refine Eq.trans ?_ (integral_bump hr hT t)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show f x * farBump U r hr t x = bump 0 r hr hT t x
    rw [farBump_coe hR₀ h4 hC]
    by_cases hx : bump 0 r hr hT t x = 0
    · rw [hx, mul_zero]
    · have h := tsupport_bump hr hT t (subset_tsupport _ hx)
      rw [mem_ofPred_eq, sub_zero] at h
      have : f x = 1 := by
        show f₁ x - f₂ x = 1
        rw [show f₁ x = 1 from MarkovGermVer.logInf_eq_one h2r hRr (by linarith [h.2]),
          show f₂ x = 0 from MarkovGermVer.logInf_eq_zero hR₀ hrr h.1.le, sub_zero]
      rw [this, one_mul]
  have h := InteractingSLE.Sobolev.abs_integral_mul_le_sqrt hU (farBump U r hr t) hf
  rw [hI] at h
  set G := greenCov (points U) (farBump U r hr t) (farBump U r hr t) with hG
  have hG0 : 0 ≤ G := Lib.N26_1Fin.greenCov_nonneg hU le_rfl _
  have hE0 : 0 ≤ dirichletEnergyOn (U : Set ℂ) f := by unfold dirichletEnergyOn; positivity
  have h5 : t ^ 2 ≤ G * dirichletEnergyOn (U : Set ℂ) f := by
    have := pow_le_pow_left₀ (abs_nonneg t) h 2
    rw [sq_abs, mul_pow] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.sq_sqrt hE0]
    congr 1
    exact Real.sq_sqrt hG0
  have h6 : t ^ 2 ≤ G * (256 / L) := h5.trans (mul_le_mul_of_nonneg_left hE hG0)
  calc t ^ 2 * (L / 256) ≤ G * (256 / L) * (L / 256) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = G := by field_simp

omit t in
/-- **One layer near infinity.** -/
theorem coupling_far_le (hU : ZBAdmissible U) (hne : points U ≠ univ) {c a b m : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    (hb : |b| ≤ m) {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P) :
    P.real {x | ∃ w ∈ x.2.trace, 2 * r ≤ dist w 0} ≤
      2 * Real.exp (upC / (2 * m ^ 2)) * Real.exp (-(Real.log (r / (4 * R₀)) / (512 * m ^ 2))) := by
  have hr : 0 < r := by linarith
  set t : ℝ := 1 / m with ht
  have ht0 : 0 < t := by positivity
  have hT : closedBall (0 : ℂ) (2 * r) ⊆ ((⊤ : Window) : Set ℂ) := fun _ _ => trivial
  have e0 := farBump_coe hR₀ h4 hC hr t
  have h := coupling_event_le hU hm ha hb hP (farBump U r hr t)
    (fun w => by rw [e0]; exact mul_nonneg ht0.le (annulusBump_nonneg 0 r hr hT w))
    (by rw [e0]; exact integral_bump hr hT t)
    (E := {x | ∃ w ∈ x.2.trace, 2 * r ≤ dist w 0}) (v := t ^ 2 * upC) (le_far_cov hR₀ h4 hC hr t hU)
    fun x _ hc hhit => ?_
  · refine h.trans (le_of_eq ?_)
    congr 3
    · rw [ht]; field_simp
    · rw [ht]; field_simp; ring
  · have hA : IsOpen (points U \ x.2.trace) := U.isOpen.sdiff x.2.closed.isClosed
    refine far_cov_le hR₀ h4 hC hr t (A := ⟨points U \ x.2.trace, hA⟩) (K := x.2.trace ∪ (points U)ᶜ) hU
      (fun w hw => hw.1) ?_ hc.isPreconnected ?_ ?_
    · rintro w (hw | hw) h
      exacts [h.2 hw, hw h.1]
    · obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 hne
      exact ⟨w, Or.inr hw, (mem_closedBall.1 (hC hw)).trans (by linarith)⟩
    · obtain ⟨w, hw, hwb⟩ := hhit
      exact ⟨w, Or.inl hw, hwb⟩

omit hR₀ h4 hC in
/-- **The set is bounded.** -/
theorem ae_bounded_trace (hU : IsDirichletDomain U) {c a b : ℝ} {P : Measure (Fld U × Layer)}
    (hP : TwoValuedCoupling U c a b P) : ∀ᵐ x ∂P, Bornology.IsBounded x.2.trace := by
  have hprob := hP.1
  rcases hU with h | h
  · filter_upwards [hP.2.2.1] with x hx
    exact h.2.closure.subset hx.1.2.1
  · have hU' : IsDirichletDomain U := Or.inr h
    obtain ⟨R₁, hR₁⟩ := (bounded_compl h).subset_closedBall (0 : ℂ)
    set R := max R₁ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hC := hR₁.trans (closedBall_subset_closedBall (le_max_left R₁ 1))
    set m := |a| + |b| + 1 with hm
    have hm0 : 0 < m := by positivity
    let B : Set (Fld U × Layer) := {x | ¬ Bornology.IsBounded x.2.trace}
    have key : ∀ n : ℕ, P.real B ≤ 2 * Real.exp (upC / (2 * m ^ 2)) *
        Real.exp (-(((n : ℝ) + 1) / (512 * m ^ 2))) := fun n => by
      set r := 4 * R * Real.exp ((n : ℝ) + 1) with hr
      have h1 : 4 * R < r := by
        rw [hr]
        exact lt_mul_of_one_lt_right (by positivity) (Real.one_lt_exp_iff.2 (by positivity))
      have h2 := coupling_far_le hR h1 hC (admissible_of_dirichlet hU') (ne_univ_of_dirichlet hU') hm0
        (a := a) (b := b) (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a]) hP
      have h3 : Real.log (r / (4 * R)) = (n : ℝ) + 1 := by
        rw [hr, mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
      rw [h3] at h2
      refine le_trans (measureReal_mono (fun x hx => ?_)) h2
      by_contra hn
      apply hx
      refine isBounded_closedBall.subset fun w hw => (mem_closedBall.2 (?_ : dist w 0 ≤ 2 * r))
      by_contra hw'
      exact hn ⟨w, hw, (not_le.1 hw').le⟩
    have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (upC / (2 * m ^ 2)) *
        Real.exp (-(((n : ℝ) + 1) / (512 * m ^ 2)))) atTop (𝓝 0) := by
      rw [← mul_zero (2 * Real.exp (upC / (2 * m ^ 2)))]
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const (by positivity))
    have h0 : P.real B = 0 := le_antisymm (ge_of_tendsto' hlim key) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0

end CriticalFK.P202
