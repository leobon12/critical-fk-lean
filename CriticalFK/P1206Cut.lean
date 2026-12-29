import CriticalFK.P1183Mean
import CriticalFK.P1198Field
import CriticalFK.P200Removal

/-! P1206, 1: a field of the plane read through a generator, and filled in at the
origin. The reading is one measurable map `mvF`; it is correct as soon as SOME
distribution `k` extends the reading and does not charge the origin (`Ext`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace CriticalFK.P1206
open S10 P1018 P1183 LQGMetric

/-- The plane without the origin. -/
abbrev PP : Window := punct ⊤

theorem mem_PP {z : ℂ} : z ∈ points PP ↔ z ≠ 0 := by
  rw [points_punct]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- The late cutoffs are dilations of one bump. -/
theorem bmp_scale (n : ℕ) (z : ℂ) : bmp n z = bmp 0 (((2 : ℝ) ^ n : ℝ) • z) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  have h1 : (bmp n).rOut / (bmp n).rIn = (bmp 0).rOut / (bmp 0).rIn := by
    show ((1 / 2 : ℝ) ^ n) / (1 / 2) ^ (n + 1) = (1 / 2) ^ 0 / (1 / 2) ^ (0 + 1)
    rw [pow_succ]; field_simp; norm_num
  rw [h1]
  congr 1
  show ((1 / 2 : ℝ) ^ (n + 1))⁻¹ • (z - 0) = ((1 / 2 : ℝ) ^ (0 + 1))⁻¹ • ((2 : ℝ) ^ n • z - 0)
  rw [sub_zero, sub_zero, smul_smul]
  congr 1
  rw [one_div, inv_pow, inv_inv, inv_pow, inv_inv, pow_succ]; ring

theorem bmp0_supp : tsupport (bmp 0) ⊆ closedBall (0 : ℂ) 1 := by
  rw [(bmp 0).tsupport_eq]
  exact closedBall_subset_closedBall (by show (1 / 2 : ℝ) ^ 0 ≤ 1; norm_num)

/-- `P200.exists_zoomed_bound` at the origin with the bump `bmp 0`. -/
theorem zoom_bound {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ k ≤ 3, ∀ z,
      ‖iteratedFDeriv ℝ k (fun u : ℂ => f (δ • u) * bmp 0 u) z‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := P200.exists_deriv_bound hf hc
  obtain ⟨T, hT0, hT⟩ := P200.exists_deriv_bound (f := bmp 0) (bmp 0).contDiff
    (bmp 0).hasCompactSupport
  refine ⟨8 * (C * T) + 1, by positivity, fun δ hδ hδ1 k hk z => ?_⟩
  let g : ℂ →L[ℝ] ℂ := δ • ContinuousLinearMap.id ℝ ℂ
  have hg : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right hδ1 (norm_nonneg x)
  have hin (i : ℕ) (hi : i ≤ 3) (x : ℂ) :
      ‖iteratedFDeriv ℝ i (fun u : ℂ => f (δ • u)) x‖ ≤ C := by
    have he : (fun u : ℂ => f (δ • u)) = f ∘ g := by
      funext u; simp [g]
    rw [he, g.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc _ ≤ C * 1 := mul_le_mul (hC i hi _)
          (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hg)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC0
      _ = C := mul_one C
  have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (hf.comp (contDiff_const_smul δ) : ContDiff ℝ (⊤ : ℕ∞) fun u : ℂ => f (δ • u))
    (bmp 0).contDiff z (n := k) (by exact_mod_cast le_top)
  refine h1.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * T) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hin i (by omega) z) (hT _ (by omega) z)
          (norm_nonneg _) hC0) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (C * T) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ (2 : ℝ) ^ 3 * (C * T) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ ≤ _ := by linarith

/-- A regular distribution does not charge the origin. -/
theorem reg_cut {k : PlaneField} (hk : NegativeRegularity k) (φ : PlaneTest) :
    Tendsto (fun n => k (up (cut n φ))) atTop (𝓝 (k φ)) := by
  obtain ⟨B, hB, hb⟩ := zoom_bound φ.contDiff φ.hasCompactSupport
  obtain ⟨C, hC, hr⟩ := hk {0} isCompact_singleton (subset_univ _) 1 one_pos
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have key : ∀ n, |k φ - k (up (cut n φ))| ≤ B * (C * (1 / 2 : ℝ) ^ n) := by
    intro n
    set δ : ℝ := (1 / 2) ^ n with hδd
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let Z : ℂ → ℝ := fun u => φ (δ • u) * bmp 0 u
    have hZ : ContDiff ℝ (⊤ : ℕ∞) Z :=
      (φ.contDiff.comp (contDiff_const_smul δ)).mul (bmp 0).contDiff
    have hsub : tsupport (B⁻¹ • Z) ⊆ closedBall 0 1 :=
      (closure_mono fun u hu => right_ne_zero_of_mul (right_ne_zero_of_mul
        (Function.mem_support.1 hu))).trans bmp0_supp
    let ψ : PlaneTest := ⟨B⁻¹ • Z, contDiff_const.smul hZ,
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hsub, subset_univ _⟩
    have hd (j : ℕ) (hj : j ≤ 3) (z : ℂ) : ‖iteratedFDeriv ℝ j (fun w => ψ w) z‖ ≤ 1 := by
      show ‖iteratedFDeriv ℝ j (B⁻¹ • Z) z‖ ≤ 1
      rw [iteratedFDeriv_const_smul_apply (hZ.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, norm_inv, Real.norm_of_nonneg hB.le, inv_mul_le_iff₀ hB, mul_one]
      exact hb δ hδ hδ1 j hj z
    have hψ : NormalizedTest ψ := ⟨hsub, fun z =>
      ⟨by simpa [Real.norm_eq_abs] using hd 0 (by norm_num) z,
        fun j hj => hd j (by have := Finset.mem_range.1 hj; omega) z⟩⟩
    have hs : scaledTest ⊤ ψ 0 δ = B⁻¹ • (φ - up (cut n φ)) := by
      refine P200.asTest_of _ fun w => ?_
      show B⁻¹ * (φ w - up (cut n φ) w) =
        B⁻¹ * (φ (δ • ((w - 0) / (δ : ℂ))) * bmp 0 ((w - 0) / (δ : ℂ)))
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
      have e1 : δ • ((w - 0) / (δ : ℂ)) = w := by
        rw [sub_zero, Complex.real_smul, mul_div_cancel₀ _ hδc]
      have e2 : (w - 0) / (δ : ℂ) = ((2 : ℝ) ^ n : ℝ) • w := by
        rw [sub_zero, Complex.real_smul, hδd, div_eq_inv_mul, ← Complex.ofReal_inv]
        congr 2
        rw [one_div, inv_pow, inv_inv]
      rw [e1, e2, ← bmp_scale, up_apply, cut_apply]
      ring
    have h1 := hr ψ hψ 0 rfl δ hδ hδ1 (subset_univ _)
    rw [hs, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hB, inv_mul_le_iff₀ hB, map_sub] at h1
    refine h1.trans (le_of_eq ?_)
    congr 2
    show δ ^ ((2 : ℝ) - ((1 : ℚ) : ℝ)) = δ
    norm_num
  have h0 : Tendsto (fun n : ℕ => B * (C * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (hpow.const_mul C).const_mul B
  have h2 := squeeze_zero_norm (f := fun n => k φ - k (up (cut n φ))) (fun n => key n) h0
  have h3 := (tendsto_const_nhds (x := k φ)).sub h2
  simpa using h3

/-- The old point which is read at the origin. -/
def q0 (g : Generator) : ℂ := g.backCoord 0

def offq (g : Generator) : Window := ⟨{q0 g}ᶜ, isOpen_compl_singleton⟩

/-- The coordinate of a generator between punctured planes. -/
theorem conf (g : Generator) : IsConformalBijection g.backCoord PP (offq g) := by
  refine ⟨fun z hz => (P1198.back_diff g (mem_PP.1 hz)).differentiableWithinAt, fun z hz h => ?_,
    (P1198.back_injective g).injOn, fun w hw => ⟨P1198.fwd g w, ?_, P1198.back_fwd g w⟩⟩
  · exact mem_PP.1 hz (P1198.back_injective g h)
  · refine mem_PP.2 fun h => hw ?_
    show w = q0 g
    rw [q0, ← h, P1198.back_fwd]

/-- The push of a test away from the origin. -/
def psh (g : Generator) (χ : Test PP) : PlaneTest := asTest ⊤ (confPushTest (conf g) χ)

theorem psh_coe (g : Generator) (χ : Test PP) : (psh g χ : ℂ → ℝ) = confPushTest (conf g) χ :=
  funext fun z => Lib.N4_7.asTest_apply (le_top : offq g ≤ ⊤) _ z

theorem psh_supp (g : Generator) (χ : Test PP) : tsupport (psh g χ) ⊆ {q0 g}ᶜ := by
  rw [psh_coe]; exact (confPushTest (conf g) χ).tsupport_subset

theorem psh_int (g : Generator) (χ : Test PP) (a : ℂ → ℝ) :
    ∫ y, a y * psh g χ y = ∫ z, a (g.backCoord z) * χ z := by
  rw [psh_coe]
  exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (conf g) χ a

/-- `k` is the reading of `h`, and does not charge the origin. -/
def Ext (g : Generator) (h k : PlaneField) : Prop :=
  (∀ χ : Test PP, k (up χ) = h (psh g χ)) ∧
    ∀ φ : PlaneTest, Tendsto (fun n => k (up (cut n φ))) atTop (𝓝 (k φ))

/-- The measurable reading. -/
def mvF (g : Generator) (h : PlaneField) : PlaneField :=
  pairJInv ⊤ fun j => limUnder atTop fun n => h (psh g (cut n (comb ⊤ j)))

theorem measurable_mvF (g : Generator) : Measurable (mvF g) :=
  (measurable_pairJInv ⊤).comp (measurable_pi_iff.2 fun _ =>
    measurable_limUnder fun _ => measurable_distOn_apply _)

theorem Ext.eq {g : Generator} {h k : PlaneField} (hk : Ext g h k) : mvF g h = k := by
  have e : (fun j => limUnder atTop fun n => h (psh g (cut n (comb ⊤ j)))) = pairJ ⊤ k := by
    funext j
    simp only [← hk.1]
    exact (hk.2 _).limUnder_eq
  rw [mvF, e, pairJInv_pairJ]

/-- Readings are linear; this is used for the reflection `2g - h`. -/
theorem Ext.half {g : Generator} {h m k l : PlaneField} (hk : Ext g h k)
    (hl : Ext g ((2 : ℝ) • m - h) l) : Ext g m ((1 / 2 : ℝ) • (k + l)) := by
  refine ⟨fun χ => ?_, fun φ => ?_⟩
  · show (1 / 2 : ℝ) * (k (up χ) + l (up χ)) = _
    rw [hk.1, hl.1]
    show (1 / 2 : ℝ) * (h _ + (2 * m _ - h _)) = _
    ring
  · exact ((hk.2 φ).add (hl.2 φ)).const_mul (1 / 2 : ℝ)

theorem Ext.of_reg {g : Generator} {h k : PlaneField} (hr : NegativeRegularity k)
    (hk : ∀ χ : Test PP, k (up χ) = h (psh g χ)) : Ext g h k := ⟨hk, reg_cut hr⟩

end CriticalFK.P1206
