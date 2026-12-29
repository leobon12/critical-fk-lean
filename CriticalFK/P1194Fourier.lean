import CriticalFK.P1168Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! P1194: a smooth function with compact support in the open unit box of three
variables is the sum of its Fourier series; the coefficients decay fast. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ContDiff SchwartzMap FourierTransform Real
namespace CriticalFK.P1194

abbrev Freq : Type := Fin 3 → ℤ

/-- The weight of a frequency. -/
def wt (q : Freq) : ℝ := 1 + ‖q‖

theorem one_le_wt (q : Freq) : 1 ≤ wt q := by unfold wt; linarith [norm_nonneg q]

theorem wt_pos (q : Freq) : 0 < wt q := zero_lt_one.trans_le (one_le_wt q)

theorem abs_le_wt (q : Freq) (i : Fin 3) : 1 + |(q i : ℝ)| ≤ wt q := by
  have := norm_le_pi_norm q i
  rw [Int.norm_eq_abs] at this
  unfold wt
  linarith

theorem summable_line : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have hS : Summable fun n : ℤ => (1 / |(n : ℝ) + 0| ^ 2) :=
    (Real.summable_one_div_int_add_rpow 0 2 |>.2 (by norm_num)).congr
      fun n => by norm_num
  refine Summable.of_norm_bounded_eventually hS ?_
  have h0 : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [h0] with n hn
  have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (by positivity), add_zero, one_div]
  gcongr
  linarith

theorem summable_wt : Summable fun q : Freq => (wt q ^ 6)⁻¹ := by
  let g : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  have hg0 : 0 ≤ g := fun n => by positivity
  have h3 : Summable fun p : ℤ × ℤ × ℤ => g p.1 * (g p.2.1 * g p.2.2) :=
    summable_line.mul_of_nonneg (summable_line.mul_of_nonneg summable_line hg0 hg0) hg0
      fun p => mul_nonneg (hg0 _) (hg0 _)
  have hi : Function.Injective fun q : Freq => (q 0, q 1, q 2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine Summable.of_nonneg_of_le (fun q => by have := wt_pos q; positivity) (fun q => ?_)
    (h3.comp_injective hi)
  show (wt q ^ 6)⁻¹ ≤ ((1 + |(q 0 : ℝ)|) ^ 2)⁻¹ *
    (((1 + |(q 1 : ℝ)|) ^ 2)⁻¹ * ((1 + |(q 2 : ℝ)|) ^ 2)⁻¹)
  rw [← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc _ ≤ wt q ^ 2 * (wt q ^ 2 * wt q ^ 2) := by
        gcongr <;> exact abs_le_wt q _
    _ = _ := by ring

/-- The open box. -/
def box : Set (Fin 3 → ℝ) := {x | ∀ i, |x i| < 1 / 2}

/-- The phase of a frequency. -/
def phase (q : Freq) (x : Fin 3 → ℝ) : ℝ := 2 * π * ∑ i, (q i : ℝ) * x i

/-- The representative in the box. -/
def rep (t : UnitAddTorus (Fin 3)) : Fin 3 → ℝ :=
  fun i => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (t i)).1

theorem rep_coe {x : Fin 3 → ℝ} (hx : x ∈ box) : rep (fun i => (x i : UnitAddCircle)) = x := by
  funext i
  have h := abs_lt.1 (hx i)
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -(1 / 2))
    (x := x i) ⟨h.1, by linarith [h.2]⟩)

theorem coe_rep (t : UnitAddTorus (Fin 3)) : (fun i => (rep t i : UnitAddCircle)) = t := by
  funext i
  exact (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).symm_apply_apply (t i)

theorem mFourier_coe (q : Freq) (x : Fin 3 → ℝ) :
    UnitAddTorus.mFourier q (fun i => (x i : UnitAddCircle)) =
      Complex.exp (phase q x * Complex.I) := by
  show ∏ i, fourier (q i) (x i : UnitAddCircle) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  unfold phase
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

theorem continuous_periodic {F : (Fin 3 → ℝ) → ℂ} (hF : Continuous F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ box) : Continuous fun t => F (rep t) := by
  let p : (Fin 3 → ℝ) → UnitAddTorus (Fin 3) := fun x i => (x i : UnitAddCircle)
  have hp : Continuous p :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hK : IsClosed (p '' tsupport F) := (hc.isCompact.image hp).isClosed
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t ∈ p '' tsupport F
  · obtain ⟨x, hx, rfl⟩ := ht
    refine hF.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    refine continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (f := fun t : UnitAddTorus (Fin 3) => t i) ?_
        (continuous_apply i).continuousAt)
    refine AddCircle.continuousAt_equivIoc (1 : ℝ) _ fun h => ?_
    have h1 : rep (p x) i = 1 / 2 := by
      show (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (p x i)).1 = _
      rw [h]
      have e : ((-(1 / 2) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        have := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))
        rw [← this]
        norm_num
      rw [e]
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -(1 / 2))
        (x := 1 / 2) ⟨by norm_num, by norm_num⟩)
    rw [rep_coe (hs hx)] at h1
    have := (abs_lt.1 (hs hx i)).2
    linarith
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds ht] with s hs'
    refine (image_eq_zero_of_notMem_tsupport fun h => hs' ⟨rep s, h, coe_rep s⟩).symm

/-- **The Fourier series in the box.** -/
theorem box_series {F : (Fin 3 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ box) :
    ∃ C : Freq → ℂ, (∀ m : ℕ, Summable fun q => wt q ^ m * ‖C q‖) ∧
      ∀ x ∈ box, HasSum (fun q => C q * Complex.exp (phase q x * Complex.I)) (F x) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e : E ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let f : C(UnitAddTorus (Fin 3), ℂ) := ⟨fun t => F (rep t), continuous_periodic hF.continuous hc hs⟩
  have hge : ContDiff ℝ ∞ (F ∘ e) := hF.comp e.contDiff
  have hgc : HasCompactSupport (F ∘ e) := hc.comp_homeomorph e.toHomeomorph
  let g : 𝓢(E, ℂ) := hgc.toSchwartzMap hge
  let G : 𝓢(E, ℂ) := 𝓕 g
  let ι : Freq → E := fun q => e.symm fun i => (q i : ℝ)
  have hcoef (q : Freq) : UnitAddTorus.mFourierCoeff f q = G (ι q) := by
    have h1 : G (ι q) = ∫ v : E, Complex.exp (↑(-2 * π * inner ℝ v (ι q)) * Complex.I) • g v :=
      Real.fourier_eq' (g : E → ℂ) (ι q)
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral f q fun _ => -(1 / 2)]
    have h2 := (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun x : Fin 3 → ℝ => Complex.exp (↑(-phase q x) * Complex.I) • F x)
    have h3 : ∫ v : E, Complex.exp (↑(-2 * π * inner ℝ v (ι q)) * Complex.I) • g v =
        ∫ x : Fin 3 → ℝ, Complex.exp (↑(-phase q x) * Complex.I) • F x := by
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show _ = Complex.exp (↑(-phase q (WithLp.ofLp v)) * Complex.I) • F (WithLp.ofLp v)
      have e1 : g v = F (WithLp.ofLp v) := rfl
      have e2 : -2 * π * inner ℝ v (ι q) = -phase q (WithLp.ofLp v) := by
        unfold phase
        rw [PiLp.inner_apply]
        have : ∀ i, inner ℝ (v i) (ι q i) = (q i : ℝ) * v i := fun i => rfl
        simp only [this]
        ring
      dsimp only
      rw [e1, e2]
    rw [h3]
    have hm : MeasurableSet {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)} :=
      MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have h4 : ∫ x in {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)},
        Complex.exp (↑(-phase q x) * Complex.I) • F x =
        ∫ x : Fin 3 → ℝ, Complex.exp (↑(-phase q x) * Complex.I) • F x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx fun i => by
        have := abs_lt.1 (hs h i)
        exact ⟨this.1, by linarith [this.2]⟩
      rw [h0, smul_zero]
    rw [← h4]
    refine setIntegral_congr_fun hm fun x hx => ?_
    have e1 : f (fun i => (x i : UnitAddCircle)) = F x := by
      show F (rep _) = F x
      congr 1
      funext i
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -(1 / 2)) (hx i))
    have e2 : phase (-q) x = -phase q x := by
      unfold phase
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [e1, mFourier_coe, e2]
  have hnorm (q : Freq) : ‖q‖ ≤ ‖ι q‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    exact PiLp.norm_apply_le (ι q) i
  have hdec (m : ℕ) : Summable fun q => wt q ^ m * ‖G (ι q)‖ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m + 6, 0)) (k := m + 6)
      (n := 0) le_rfl le_rfl G
    set K := 2 ^ (m + 6) *
      ((Finset.Iic (m + 6, 0)).sup fun p => SchwartzMap.seminorm ℝ p.1 p.2) G
    refine Summable.of_nonneg_of_le (fun q => by have := wt_pos q; positivity) (fun q => ?_)
      (summable_wt.mul_left K)
    have h1 := h (ι q)
    rw [norm_iteratedFDeriv_zero] at h1
    have hw := wt_pos q
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    calc wt q ^ m * ‖G (ι q)‖ * wt q ^ 6 = wt q ^ (m + 6) * ‖G (ι q)‖ := by ring
      _ ≤ _ := by
          gcongr
          unfold wt
          linarith [hnorm q]
  have hsum : Summable (UnitAddTorus.mFourierCoeff f) := by
    refine Summable.of_norm ((hdec 0).congr fun q => ?_)
    rw [pow_zero, one_mul, hcoef]
  refine ⟨fun q => G (ι q), hdec, fun x hx => ?_⟩
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum fun i => (x i : UnitAddCircle)
  have e1 : f (fun i => (x i : UnitAddCircle)) = F x := by
    show F (rep _) = F x
    rw [rep_coe hx]
  rw [e1] at h
  refine h.congr_fun fun q => ?_
  rw [hcoef, mFourier_coe, smul_eq_mul]

end CriticalFK.P1194
