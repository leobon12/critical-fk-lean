import CriticalFK.P1195Ratio

/-! P1195: averages against profiles do not depend on the coordinate near the circle. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ContDiff
namespace CriticalFK.P1195
open S10 P205 P1194 IGBlueprint.Lib.N79_1Cmn

/-- The profile in the new coordinate. -/
def newProf (H : ℝ × ℂ → ℝ) (S : ℂ → ℂ) (η : ℝ) (x : ℝ × ℂ) : ℝ :=
  max 0 (min 1 (2 - 2 * |‖x.2‖ - 1| / η)) * (H (x.1 * ratio S x.2, S x.2) * ‖deriv S x.2‖ ^ 2)

theorem newProf_shape {S : ℂ → ℂ} {N : Set ℂ} (h : Across S N) {η : ℝ} (hη : 0 < η)
    (hK : ∀ y : ℂ, |‖y‖ - 1| ≤ η → y ∈ N) {H : ℝ × ℂ → ℝ} (hH : Shape H) :
    Shape (newProf H S η) := by
  obtain ⟨a, b, M, ha, hb, hM, hs, -⟩ := hH.bounds
  let K : Set ℂ := {y | |‖y‖ - 1| ≤ η}
  have hKc : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hKk : IsCompact K := (isCompact_closedBall (0 : ℂ) (1 + η)).of_isClosed_subset hKc
    fun y hy => mem_closedBall_zero_iff.2 (by have := (abs_le.1 (show |‖y‖ - 1| ≤ η from hy)).2; linarith)
  have hKN : K ⊆ N := fun y hy => hK y hy
  have hκ : Continuous fun y : ℂ => max 0 (min 1 (2 - 2 * |‖y‖ - 1| / η)) := by fun_prop
  have h0 : ∀ y ∉ K, max 0 (min 1 (2 - 2 * |‖y‖ - 1| / η)) = 0 := fun y hy => by
    have h1 : η < |‖y‖ - 1| := not_le.1 hy
    have h2 : 2 - 2 * |‖y‖ - 1| / η ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hη]; linarith
    exact max_eq_left ((min_le_right _ _).trans h2)
  have hr := ratio_cont h.isOpen h.diff (fun y hy => (h.sides y hy).2.1)
  have hdS : ContinuousOn (deriv S) N := (h.diff.deriv h.isOpen).continuousOn
  have hcont : Continuous (newProf H S η) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x.2 ∈ N
    · have hO := h.isOpen.mem_nhds hx
      have c1 : ContinuousAt (fun x : ℝ × ℂ => ratio S x.2) x :=
        ContinuousAt.comp (g := ratio S) (hr.continuousAt hO) continuousAt_snd
      have c2 : ContinuousAt (fun x : ℝ × ℂ => S x.2) x :=
        ContinuousAt.comp (g := S) (h.diff.continuousOn.continuousAt hO) continuousAt_snd
      have c3 : ContinuousAt (fun x : ℝ × ℂ => deriv S x.2) x :=
        ContinuousAt.comp (g := deriv S) (hdS.continuousAt hO) continuousAt_snd
      exact (hκ.comp continuous_snd).continuousAt.mul
        ((ContinuousAt.comp (g := H) hH.cont.continuousAt ((continuousAt_fst.mul c1).prodMk c2)).mul
          (c3.norm.pow 2))
    · have hx' : x.2 ∉ K := fun k => hx (hKN k)
      have : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] newProf H S η := by
        filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hx'] with w hw
        exact (by unfold newProf; rw [h0 _ hw, zero_mul] : newProf H S η w = 0).symm
      exact continuousAt_const.congr this
  have hKne : K.Nonempty := ⟨1, by show |‖(1 : ℂ)‖ - 1| ≤ η; simp [hη.le]⟩
  obtain ⟨p, hp, hpm⟩ := hKk.exists_isMinOn hKne (hr.mono hKN)
  obtain ⟨q, hq, hqm⟩ := hKk.exists_isMaxOn hKne (hr.mono hKN)
  have hp0 := h.ratio_pos (hKN hp)
  have hq0 := h.ratio_pos (hKN hq)
  let C : Set (ℝ × ℂ) := Icc (a / ratio S q) (b / ratio S p) ×ˢ K
  have hC : IsCompact C := isCompact_Icc.prod hKk
  have hsub : tsupport (newProf H S η) ⊆ C := by
    refine closure_minimal (fun x hx => ?_) hC.isClosed
    have hx' : newProf H S η x ≠ 0 := hx
    have h2 : x.2 ∈ K := by_contra fun k => hx' (by unfold newProf; rw [h0 _ k, zero_mul])
    have h3 : H (x.1 * ratio S x.2, S x.2) ≠ 0 := fun k => hx' (by
      unfold newProf; rw [k, zero_mul, mul_zero])
    obtain ⟨h4, h5⟩ := hs _ h3
    have h6 := h.ratio_pos (hKN h2)
    have h7 : ratio S p ≤ ratio S x.2 := hpm h2
    have h8 : ratio S x.2 ≤ ratio S q := hqm h2
    have hx1 : 0 < x.1 := by
      by_contra hn
      have : x.1 * ratio S x.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) h6.le
      simp only at h4; linarith
    simp only at h4 h5
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rw [div_le_iff₀ hq0]; exact h4.trans (mul_le_mul_of_nonneg_left h8 hx1.le)
    · rw [le_div_iff₀ hp0]; exact (mul_le_mul_of_nonneg_left h7 hx1.le).trans h5
  exact ⟨hcont, hC.of_isClosed_subset (isClosed_tsupport _) hsub, fun x hx =>
    (div_pos ha hq0).trans_le (hsub hx).1.1⟩

/-- **Change of the coordinate.** -/
theorem transfer {T : ℂ → ℂ} {O : Set ℂ} (h : Across T O) {u v : ℂ → ℝ}
    (huv : ∀ z ∈ O, ‖z‖ < 1 → v z = u (T z)) (hu : ProfZero u) : ProfZero v := by
  intro H hH
  have hS := h.symm
  set S := Function.invFunOn T O with hSd
  obtain ⟨η, hη, hη1, hK⟩ := annulus_in hS.isOpen hS.circle
  obtain ⟨a, b, M, ha, hb, hM, hs, -⟩ := hH.bounds
  have hN := newProf_shape hS hη hK hH
  refine (hu _ hN).congr' ?_
  -- near the circle the cutoff is one
  have hO' : IsOpen (O ∩ T ⁻¹' {y | |‖y‖ - 1| < η / 2}) :=
    h.diff.continuousOn.isOpen_inter_preimage h.isOpen (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨η', hη', hη1', hK'⟩ := annulus_in hO' fun z hz => ⟨h.circle hz, by
    show |‖T z‖ - 1| < η / 2
    rw [(h.sides z (h.circle hz)).2.1 (mem_sphere_zero_iff_norm.1 hz), sub_self, abs_zero]
    exact half_pos hη⟩
  filter_upwards [deep (b := b) (show 1 - η' < 1 by linarith)] with k hk
  let W : Window := ⟨O ∩ ball 0 1, h.isOpen.inter isOpen_ball⟩
  have hd : DifferentiableOn ℂ T (points W) := h.diff.mono inter_subset_left
  have hi : InjOn T (points W) := h.inj.mono inter_subset_left
  set ψ : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (pr (newProf H S η) k) with hψ
  have hψ0 : ∀ y ∉ T '' points W, ψ y = 0 := by
    intro y hy
    by_contra hne
    have hyb : y ∈ ball (0 : ℂ) 1 := by_contra fun k => hne (indicator_of_notMem k _)
    rw [hψ, indicator_of_mem hyb] at hne
    have h1 : |‖y‖ - 1| ≤ η := by
      by_contra hn
      apply hne
      have h2 : 2 - 2 * |‖y‖ - 1| / η ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hη]; linarith [not_le.1 hn]
      unfold pr newProf
      rw [max_eq_left ((min_le_right _ _).trans h2), zero_mul, mul_zero]
    obtain ⟨z, hz, rfl⟩ := hK y h1
    refine hy ⟨z, ⟨hz, mem_ball_zero_iff.2 ?_⟩, rfl⟩
    have := (hS.sides _ (mem_image_of_mem T hz)).1 (mem_ball_zero_iff.1 hyb)
    rwa [show S (T z) = z from h.left hz] at this
  have key := integral_pull hd hi v ψ hψ0
  have eR : ∫ x, v (back W T x) * ψ x = ∫ y in ball (0 : ℂ) 1, pr (newProf H S η) k y * u y := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    by_cases hyb : y ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hyb]
      by_cases hy : y ∈ T '' points W
      · obtain ⟨z, hz, rfl⟩ := hy
        rw [back_chart hi hz, huv z hz.1 (mem_ball_zero_iff.1 hz.2), hψ, indicator_of_mem hyb, mul_comm]
      · have h1 := hψ0 y hy
        rw [h1, mul_zero]
        rw [hψ, indicator_of_mem hyb] at h1
        rw [h1, zero_mul]
    · rw [indicator_of_notMem hyb, hψ, indicator_of_notMem hyb, mul_zero]
  have eL : ∫ z, v z * pull W T ψ z = ∫ z in ball (0 : ℂ) 1, pr H k z * v z := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    unfold pull
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hzb]
      by_cases hzO : z ∈ O
      · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hzb
        have hT1 : ‖T z‖ < 1 := (h.sides z hzO).1 hz1
        have hratio : depth k (T z) * ratio S (T z) = depth k z := by
          unfold depth ratio
          rw [ite_eq_right hT1.ne, hSd, h.left hzO]
          have := one_sub_ne hT1.ne
          field_simp
        have hder : ‖deriv S (T z)‖ ^ 2 * ‖deriv T z‖ ^ 2 = 1 := by
          have h1 : HasDerivAt S (deriv S (T z)) (T z) :=
            (hS.diff.differentiableAt (hS.isOpen.mem_nhds (mem_image_of_mem T hzO))).hasDerivAt
          have h2 : HasDerivAt T (deriv T z) z :=
            (h.diff.differentiableAt (h.isOpen.mem_nhds hzO)).hasDerivAt
          have h3 : HasDerivAt (S ∘ T) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq (by
            filter_upwards [h.isOpen.mem_nhds hzO] with w hw
            exact h.left hw)
          rw [← mul_pow, ← norm_mul, (h1.comp z h2).unique h3, norm_one, one_pow]
        rw [indicator_of_mem (show z ∈ points W from ⟨hzO, hzb⟩), hψ,
          indicator_of_mem (mem_ball_zero_iff.2 hT1)]
        unfold pr newProf
        simp only [hratio]
        rw [show S (T z) = z from h.left hzO]
        by_cases hH0 : H (depth k z, z) = 0
        · rw [hH0]; ring
        · have h4 := hk z (hs _ hH0).2
          have h5 : |‖T z‖ - 1| < η / 2 := (hK' z (by rw [abs_le]; constructor <;> linarith)).2
          have h6 : 1 ≤ 2 - 2 * |‖T z‖ - 1| / η := by
            have : 2 * |‖T z‖ - 1| / η ≤ 1 := by rw [div_le_iff₀ hη]; linarith
            linarith
          rw [min_eq_left h6, max_eq_right zero_le_one, one_mul]
          calc v z * ((sleeveWidth k)⁻¹ * (H (depth k z, z) * ‖deriv S (T z)‖ ^ 2) * ‖deriv T z‖ ^ 2)
              = (sleeveWidth k)⁻¹ * H (depth k z, z) * v z * (‖deriv S (T z)‖ ^ 2 * ‖deriv T z‖ ^ 2) := by ring
            _ = _ := by rw [hder, mul_one]
      · rw [indicator_of_notMem (fun h' : z ∈ points W => hzO h'.1), mul_zero]
        have h7 : H (depth k z, z) = 0 := by_contra fun hne => hzO (by
          have h4 := hk z (hs _ hne).2
          exact (hK' z (by rw [abs_le]; constructor <;> linarith [mem_ball_zero_iff.1 hzb])).1)
        rw [pr, h7, mul_zero, zero_mul]
    · rw [indicator_of_notMem hzb, indicator_of_notMem (fun h' : z ∈ points W => hzb h'.2), mul_zero]
  rw [← eR, ← key, eL]

end CriticalFK.P1195
