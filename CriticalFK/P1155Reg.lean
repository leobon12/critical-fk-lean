import CriticalFK.P1155Glue
import CriticalFK.P1155Part

/-! P1155: functions which almost vanish off a set `F` whose boundary is good
except at finitely many points are close to functions supported in `F`, with
an energy bound which does not depend on the accuracy. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace CriticalFK.P1155

/-- Near `z` a small move in a fixed direction leads from a thin neighborhood of `F` into `F`. -/
def Good (F : Set ℂ) (z : ℂ) : Prop :=
  ∃ v : ℂ, ∃ q > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ζ ∈ ball z q, infDist ζ F < s → ζ + s • v ∈ F

theorem reg {F : Set ℂ} (hb : Bornology.IsBounded F) (N : Finset ℂ)
    (hN : ∀ z ∈ closure F, z ∉ N → Good F z) {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ → ∀ ε > 0, ∃ δ > 0,
      ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → En f ≤ M → ∫ z, f z ^ 2 ≤ P →
        ∫ z in (closure F)ᶜ, f z ^ 2 ≤ δ →
        ∃ u ∈ QuantumZipper.zeroSpace F, En u ≤ M' ∧ |∫ z, (f z - u z) * φ z| ≤ ε := by
  classical
  obtain ⟨L, hL, htr⟩ := exists_trunc
  set A : ℝ := 4 * L ^ 2 * M + 3 + P with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨4 * A + 1, by positivity, fun φ hφ hφc ε hε => ?_⟩
  obtain ⟨τ, hτ, hpair⟩ := pairing_small hφ hφc (show 0 < ε / 4 by positivity)
  obtain ⟨B0, hB0⟩ := hφc.exists_bound_of_continuous hφ
  -- the truncation level
  set K : ℝ := 4 * (|B0| + 1) * (P + 1) / ε with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨η, e1, e2, e3, e4, e5, e6⟩ := htr K hK0
  -- the cutoff near the exceptional points
  obtain ⟨w, w1, w2, w3, w4, w5, w6, ρ, hρ, w7⟩ := exists_points N
    (c := min 1 τ / (8 * K ^ 2 + 1)) (by positivity)
  have hw5 : 8 * K ^ 2 * En w ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left w5 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_one (by positivity)]
    nlinarith [min_le_left 1 τ, sq_nonneg K]
  have hw6 : 4 * K ^ 2 * ∫ z, w z ^ 2 ≤ τ := by
    refine (mul_le_mul_of_nonneg_left w6 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [min_le_right 1 τ, sq_nonneg K, mul_nonneg (sq_nonneg K) hτ.le,
      mul_le_mul_of_nonneg_left (min_le_right 1 τ) (sq_nonneg K)]
  have hcF : IsCompact (closure F) := hb.isCompact_closure
  set Bd : Set ℂ := ⋃ p ∈ N, ball p ρ with hBd
  have hBo : IsOpen Bd := isOpen_biUnion fun p _ => isOpen_ball
  have hwB : ∀ z ∈ Bd, w z = 1 := fun z hz => by
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz; exact w7 p hp z hz
  have hKc : IsCompact (closure F \ Bd) := hcF.diff hBo
  have hgood : ∀ z : ℂ, ∃ v : ℂ, ∃ q > 0, z ∈ closure F \ Bd → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ζ ∈ ball z q,
      infDist ζ F < s → ζ + s • v ∈ F := by
    intro z
    by_cases hz : z ∈ closure F \ Bd
    · obtain ⟨v, q, hq, h⟩ := hN z hz.1 fun h => hz.2 (mem_iUnion₂.2 ⟨z, h, mem_ball_self hρ⟩)
      exact ⟨v, q, hq, fun _ => h⟩
    · exact ⟨0, 1, one_pos, fun h => absurd h hz⟩
  choose v q hq hmove using hgood
  obtain ⟨t, ht, htc⟩ := hKc.elim_nhds_subcover (fun z => ball z (q z))
    fun z _ => ball_mem_nhds z (hq z)
  obtain ⟨χ, c1, c2, c3, c4, c5, W, hWo, hKW, hW1⟩ := exists_partition t (fun z => ball z (q z))
    (fun _ => isOpen_ball) (fun _ => isBounded_ball) hKc htc
  -- a thin neighborhood of `F`, off the exceptional points, lies in `W`
  have hAc : IsCompact ((cthickening 1 F \ Bd) \ W) := (hb.cthickening.isCompact_closure.of_isClosed_subset
    isClosed_cthickening subset_closure).diff hBo |>.diff hWo
  obtain ⟨d, hd, hdis⟩ := (show Disjoint ((cthickening 1 F \ Bd) \ W) (closure F) from
    Set.disjoint_left.2 fun z hz h => hz.2 (hKW ⟨h, hz.1.2⟩)).exists_thickenings hAc isClosed_closure
  have hnear : ∀ z, infDist z F < min 1 d → F.Nonempty → z ∉ Bd → z ∈ W := by
    intro z hz hF hzB
    by_contra hzW
    have h1 : z ∈ thickening 1 F := (mem_thickening_iff_infDist_lt hF).2 (hz.trans_le (min_le_left _ _))
    have h2 : z ∈ thickening d F := (mem_thickening_iff_infDist_lt hF).2 (hz.trans_le (min_le_right _ _))
    refine Set.disjoint_left.1 hdis (self_subset_thickening hd _
      ⟨⟨thickening_subset_cthickening _ _ h1, hzB⟩, hzW⟩) (thickening_subset_of_subset d subset_closure h2)
  -- the size of the moves
  have hev := glue_energy (v := v) (A := A) (t := t) c1 c2 c3 c4 hτ
  have hmv : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j ∈ t, ∀ ζ ∈ ball j (q j), infDist ζ F < s → ζ + s • v j ∈ F :=
    (Filter.eventually_all_finset t).2 fun j hj => hmove j (ht j hj)
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min 1 d :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min one_pos hd))
  obtain ⟨s, hs1, hs2, hs3, hs⟩ := (hev.and (hmv.and (hsm.and self_mem_nhdsWithin))).exists
  have hs : 0 < s := hs
  rcases F.eq_empty_or_nonempty with rfl | hne
  · -- the empty set
    refine ⟨τ, hτ, fun f f1 f2 f3 f4 f5 => ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, ?_, ?_⟩⟩
    · simp [tsupport]
    · have : En (fun _ : ℂ => (0 : ℝ)) = 0 := by simp [En]
      rw [this]; positivity
    · simp only [sub_zero]
      refine (hpair f f1.continuous f2 ?_).trans (by linarith)
      simpa using f5
  obtain ⟨θ, θ1, θ2, θ3, θ4, θ5, θ6, θ7⟩ := exists_theta hcF (isOpen_thickening (δ := s) (E := F))
    ((closure_subset_thickening hs F))
  obtain ⟨b, hb'⟩ := (θ2.fderiv ℝ).exists_bound_of_continuous (θ1.continuous_fderiv (by simp))
  refine ⟨min τ (1 / (2 * b ^ 2 + 1)), by positivity, fun f f1 f2 f3 f4 f5 => ?_⟩
  have hδ1 := f5.trans (min_le_left _ _)
  have hδ2 : 2 * b ^ 2 * ∫ z in (closure F)ᶜ, f z ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (f5.trans (min_le_right _ _)) (by positivity)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have if2 : Integrable fun z => f z ^ 2 := int_sq f1.continuous f2
  have hmF : MeasurableSet (closure F)ᶜ := isClosed_closure.measurableSet.compl
  -- truncation
  let h : ℂ → ℝ := fun z => η (f z)
  have h1 : ContDiff ℝ ∞ h := e1.comp f1
  have h2 : HasCompactSupport h := f2.comp_left e2
  have hEh : En h ≤ L ^ 2 * M := (en_comp e1 e2 e5 f1 f2).trans (mul_le_mul_of_nonneg_left f3 (sq_nonneg _))
  -- away from the points
  let g : ℂ → ℝ := fun z => (1 - w z) * h z
  have w1' : ContDiff ℝ ∞ fun z => 1 - w z := contDiff_const.sub w1
  have g1 : ContDiff ℝ ∞ g := w1'.mul h1
  have g2 : HasCompactSupport g := h2.mul_left
  have hgf : ∀ z, g z ^ 2 ≤ f z ^ 2 := fun z => by
    refine sq_le_sq.2 ?_
    show |(1 - w z) * h z| ≤ _
    rw [abs_mul, abs_of_nonneg (by linarith [w4 z])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [w3 z])).trans (e3 _)
  have hEg : En g ≤ 2 * L ^ 2 * M + 1 := by
    refine (en_mul w1' h1 h2).trans ?_
    have a1 : ∫ z, (1 - w z) ^ 2 * ‖fderiv ℝ h z‖ ^ 2 ≤ En h :=
      integral_mono (int_mul_en' w1' h1 h2) (int_en h1 h2) fun z => mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by linarith [w4 z]) (by linarith [w3 z]))
    have a2 : ∫ z, h z ^ 2 * ‖fderiv ℝ (fun z => 1 - w z) z‖ ^ 2 ≤ 4 * K ^ 2 * En w := by
      unfold En
      rw [← integral_const_mul]
      refine integral_mono (int_mul_en h1 h2 w1') ((int_en w1 w2).const_mul _) fun z => ?_
      show h z ^ 2 * ‖fderiv ℝ (fun z => 1 - w z) z‖ ^ 2 ≤ _
      rw [fderiv_const_sub, norm_neg]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      nlinarith [e4 (f z), abs_nonneg (η (f z)), show |h z| = |η (f z)| from rfl]
    linarith
  -- a thin neighborhood
  let G : ℂ → ℝ := fun z => θ z * g z
  have G1 : ContDiff ℝ ∞ G := θ1.mul g1
  have G2 : HasCompactSupport G := g2.mul_left
  have hEG : En G ≤ A := by
    refine (en_mul θ1 g1 g2).trans ?_
    have a1 : ∫ z, θ z ^ 2 * ‖fderiv ℝ g z‖ ^ 2 ≤ En g :=
      integral_mono (int_mul_en' θ1 g1 g2) (int_en g1 g2) fun z => mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (θ3 z) (θ4 z))
    have a2 : ∫ z, g z ^ 2 * ‖fderiv ℝ θ z‖ ^ 2 ≤ b ^ 2 * ∫ z in (closure F)ᶜ, f z ^ 2 := by
      rw [← integral_const_mul, ← integral_indicator hmF]
      refine integral_mono (int_mul_en g1 g2 θ1)
        ((integrable_indicator_iff hmF).2 (if2.const_mul _).integrableOn) fun z => ?_
      show g z ^ 2 * ‖fderiv ℝ θ z‖ ^ 2 ≤ _
      by_cases hz : z ∈ closure F
      · rw [θ7 z hz, indicator_of_notMem (show z ∉ (closure F)ᶜ from fun h' => h' hz)]; simp
      · rw [indicator_of_mem (show z ∈ (closure F)ᶜ from hz), mul_comm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb' z) 2) (hgf z) (sq_nonneg _) (sq_nonneg _)
    linarith
  have hGf : ∀ z, G z ^ 2 ≤ f z ^ 2 := fun z => by
    refine le_trans ?_ (hgf z)
    show (θ z * g z) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (θ3 z) (θ4 z))
  have hLG : ∫ z, G z ^ 2 ≤ A := by
    have := integral_mono (int_sq G1.continuous G2) if2 hGf
    have hLM : 0 ≤ 4 * L ^ 2 * M := by positivity
    linarith
  have hone : ∀ z, G z ≠ 0 → ∀ᶠ y in 𝓝 z, ∑ j ∈ t, χ j y = 1 := by
    intro z hz
    have hz1 : θ z ≠ 0 := left_ne_zero_of_mul hz
    have hz2 : (1 - w z) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
    have hzW : z ∈ W := hnear z (((mem_thickening_iff_infDist_lt hne).1
      (θ5 (subset_tsupport _ hz1))).trans hs3) hne fun h => hz2 (by rw [hwB z h]; ring)
    filter_upwards [hWo.mem_nhds hzW] with y hy using hW1 y hy
  obtain ⟨k1, k2⟩ := hs1 G G1 G2 hone hEG hLG
  set u := glue t χ v s G with hu
  have u1 : ContDiff ℝ ∞ u := glue_smooth c1 G1
  have u2 : HasCompactSupport u := glue_comp G2
  refine ⟨u, ⟨u1, u2, ?_⟩, k1, ?_⟩
  · -- the support
    have hcpt : IsCompact (⋃ j ∈ t, (fun ζ : ℂ => ζ + s • v j) '' (tsupport (χ j) ∩ tsupport θ)) :=
      t.isCompact_biUnion fun j _ => ((c2 j).isCompact.inter_right (isClosed_tsupport θ)).image
        (by fun_prop)
    refine (closure_minimal (fun z hz => ?_) hcpt.isClosed).trans
      (iUnion₂_subset fun j hj => ?_)
    · obtain ⟨j, hj, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      refine mem_iUnion₂.2 ⟨j, hj, z - s • v j, ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
        subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩, by simp⟩
    · rintro _ ⟨ζ, ⟨h3, h4⟩, rfl⟩
      exact hs2 j hj ζ (c5 j hj h3) ((mem_thickening_iff_infDist_lt hne).1 (θ5 h4))
  · -- the error
    have i : ∀ {a : ℂ → ℝ}, Continuous a → Integrable fun z => a z * φ z := fun ha =>
      (ha.mul hφ).integrable_of_hasCompactSupport hφc.mul_left
    have p1 : |∫ z, (f z - h z) * φ z| ≤ ε / 4 := by
      have a1 : |∫ z, (f z - h z) * φ z| ≤ ∫ z, (|B0| / K) * f z ^ 2 := by
        refine abs_integral_le_integral_abs.trans (integral_mono (i (f1.sub h1).continuous).abs
          (if2.const_mul _) fun z => ?_)
        show |(f z - h z) * φ z| ≤ _
        rw [abs_mul]
        have b1 : |φ z| ≤ |B0| := (hB0 z).trans (le_abs_self _)
        refine (mul_le_mul (e6 (f z)) b1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      refine a1.trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left f4 (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hK0, hK]
      have : ε / 4 * (4 * (|B0| + 1) * (P + 1) / ε) = (|B0| + 1) * (P + 1) := by field_simp
      rw [this]; nlinarith [abs_nonneg B0]
    have p2 : |∫ z, (w z * h z) * φ z| ≤ ε / 4 := by
      refine hpair _ (w1.mul h1).continuous w2.mul_right (le_trans ?_ hw6)
      rw [← integral_const_mul]
      refine integral_mono (int_sq (w1.mul h1).continuous w2.mul_right)
        ((int_sq w1.continuous w2).const_mul _) fun z => ?_
      show (w z * h z) ^ 2 ≤ 4 * K ^ 2 * w z ^ 2
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      nlinarith [e4 (f z), abs_nonneg (η (f z)), show |h z| = |η (f z)| from rfl]
    have hθg : Continuous fun z => (1 - θ z) * g z := ((contDiff_const.sub θ1).mul g1).continuous
    have p3 : |∫ z, ((1 - θ z) * g z) * φ z| ≤ ε / 4 := by
      refine hpair _ hθg g2.mul_left (le_trans ?_ hδ1)
      rw [← integral_indicator hmF]
      refine integral_mono (int_sq hθg g2.mul_left)
        ((integrable_indicator_iff hmF).2 if2.integrableOn) fun z => ?_
      show ((1 - θ z) * g z) ^ 2 ≤ _
      by_cases hz : z ∈ closure F
      · rw [θ6 z hz, indicator_of_notMem (show z ∉ (closure F)ᶜ from fun h' => h' hz)]; simp
      · rw [indicator_of_mem (show z ∈ (closure F)ᶜ from hz), mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (by linarith [θ4 z]) (by linarith [θ3 z]))).trans (hgf z)
    have p4 : |∫ z, (u z - G z) * φ z| ≤ ε / 4 := hpair _ (u1.sub G1).continuous (u2.sub G2) k2
    have e : ∫ z, (f z - u z) * φ z = (∫ z, (f z - h z) * φ z) + (∫ z, (w z * h z) * φ z) +
        (∫ z, ((1 - θ z) * g z) * φ z) - ∫ z, (u z - G z) * φ z := by
      have j1 := i (f1.sub h1).continuous
      have j2 := i (w1.mul h1).continuous
      have j3 := i hθg
      have j4 := i (u1.sub G1).continuous
      have j12 : Integrable fun z => (f z - h z) * φ z + w z * h z * φ z := j1.add j2
      have j123 : Integrable fun z => (f z - h z) * φ z + w z * h z * φ z + (1 - θ z) * g z * φ z :=
        j12.add j3
      rw [← integral_add j1 j2, ← integral_add j12 j3, ← integral_sub j123 j4]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (f z - u z) * φ z = (f z - h z) * φ z + w z * h z * φ z + (1 - θ z) * g z * φ z -
        (u z - G z) * φ z
      show (f z - u z) * φ z = (f z - h z) * φ z + w z * h z * φ z + (1 - θ z) * ((1 - w z) * h z) * φ z -
        (u z - θ z * ((1 - w z) * h z)) * φ z
      ring
    rw [e]
    have := abs_le.1 p1; have := abs_le.1 p2; have := abs_le.1 p3; have := abs_le.1 p4
    rw [abs_le]; constructor <;> linarith

end CriticalFK.P1155
