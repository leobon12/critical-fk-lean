import CriticalFK.P1183Cut
import CriticalFK.P1183Geo
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.N29_1BankPush
import SupercriticalConformalCovariance.ZBConformal.Pullback

/-! P1183, 4: the harmonic mean in the moved chart, also at the origin. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
namespace CriticalFK.P1183
open S10 IGBlueprint.Lib InnerProductSpace LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-- The harmonic mean in the new chart, with its limit at the origin. -/
def vx (a : ℂ) (v : ℂ → ℝ) : ℂ → ℝ :=
  Function.update (fun w => v (bk a w)) 0 (limUnder (𝓝[≠] 0) fun w => v (bk a w))

theorem vx_ne (a : ℂ) (v : ℂ → ℝ) {w : ℂ} (hw : w ≠ 0) : vx a v w = v (bk a w) :=
  Function.update_of_ne hw _ _

section Harm
variable {a : ℂ} {A A' : Window} (hA : ∀ w, w ≠ 0 → (w ∈ points A' ↔ bk a w ∈ points A))
  {v : ℂ → ℝ} (hv : Harmonic (points A) v)
include hA hv

theorem vx_harm_ne {w : ℂ} (hw : w ≠ 0) (h : w ∈ points A') : HarmonicAt (vx a v) w := by
  have h1 : AnalyticAt ℂ (bk a) w := (analyticAt_id.inv hw).add analyticAt_const
  have h2 := N80GreenDisk.harmonicAt_comp (hv _ ((hA w hw).1 h)) h1
  refine (harmonicAt_congr_nhds ?_).2 h2
  filter_upwards [isOpen_ne.mem_nhds hw] with x hx
  exact vx_ne a v hx

theorem vx_tendsto {M : ℝ} (hM : ∀ z ∈ points A, |v z| ≤ M) (h0 : (0 : ℂ) ∈ points A') :
    Tendsto (vx a v) (𝓝[≠] 0) (𝓝 (vx a v 0)) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 A'.isOpen 0 h0
  have h1 : HarmonicOnNhd (vx a v) (ball 0 r \ {0}) := fun w hw =>
    vx_harm_ne hA hv hw.2 (hb hw.1)
  obtain ⟨L, hL⟩ := HarmRemovable.exists_tendsto_of_bounded (M := M) hr h1 fun z hz => by
    rw [vx_ne a v hz.2]; exact hM _ ((hA z hz.2).1 (hb hz.1))
  have h2 : Tendsto (fun w => v (bk a w)) (𝓝[≠] 0) (𝓝 L) := hL.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact vx_ne a v hw)
  have h3 : vx a v 0 = L := (Function.update_self _ _ _).trans h2.limUnder_eq
  rwa [h3]

/-- **The mean is harmonic at the origin too**, because it is bounded. -/
theorem vx_harm {M : ℝ} (hM : ∀ z ∈ points A, |v z| ≤ M) : Harmonic (points A') (vx a v) := by
  intro w h
  by_cases hw : w = 0
  · subst hw
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 A'.isOpen 0 h
    exact N80GreenDisk.harmonicAt_removable hr
      (fun w hw => vx_harm_ne hA hv hw.2 (hb hw.1))
      (continuousAt_iff_punctured_nhds.2 (vx_tendsto hA hv hM h))
  · exact vx_harm_ne hA hv hw h

/-- Closed bounds pass to the origin. -/
theorem vx_mem {M : ℝ} (hM : ∀ z ∈ points A, |v z| ≤ M) {C : Set ℝ} (hC : IsClosed C)
    (h : ∀ z ∈ points A, v z ∈ C) : ∀ w ∈ points A', vx a v w ∈ C := by
  intro w hw
  by_cases h0 : w = 0
  · subst h0
    refine hC.mem_of_tendsto (vx_tendsto hA hv hM hw) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (A'.isOpen.mem_nhds hw)]
      with x hx hx'
    rw [vx_ne a v hx]
    exact h _ ((hA x hx).1 hx')
  · rw [vx_ne a v h0]; exact h _ ((hA w h0).1 hw)

end Harm

theorem int_mul {A V : Window} {u : ℂ → ℝ} (hu : ContinuousOn u (points A)) (χ : Test V)
    (hs : tsupport χ ⊆ points A) : Integrable fun z => u z * χ z := by
  have h1 : IntegrableOn (fun z => u z * χ z) (tsupport χ) :=
    ((hu.mono hs).mul χ.continuous.continuousOn).integrableOn_compact χ.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  exact subset_tsupport _ fun h => hz (by show u z * χ z = 0; rw [h, mul_zero])

/-- The disks around the origin. -/
def dsk (n : ℕ) : Window := ⟨ball 0 ((1 / 2) ^ n), isOpen_ball⟩

section Mean
variable {a : ℂ} {U U' A A' : Window} (hS : IsConformalBijection (bk a) (punct U') U)
  (hA : ∀ w, w ≠ 0 → (w ∈ points A' ↔ bk a w ∈ points A)) (hAU : A' ≤ U')
  {v : ℂ → ℝ} {g : Fld U}
  (hm : ∀ φ : Test U, tsupport φ ⊆ points A → g φ = ∫ z, v z * φ z)
include hA hm

theorem mean_punct (χ : Test (punct U')) (hs : tsupport χ ⊆ points A') :
    g (confPushTest hS χ) = ∫ z, vx a v z * χ z := by
  rw [hm, SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z = 0
    · have : χ z = 0 := χ.zero_on_compl fun h => h.2 hz
      simp only [this, mul_zero]
    · simp only [vx_ne a v hz]
  · refine (N29_1.confPush_support_image hS χ).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hA w (χ.tsupport_subset hw).2).1 (hs hw)

include hAU in
/-- **The mean clause in the new chart**, for tests through the origin as well. -/
theorem mean_push (hc : ContinuousOn (vx a v) (points A')) {g' : Fld U'}
    (hg : ∀ χ, g' (up χ) = g (confPushTest hS χ)) {ns : Test U' → ℕ → ℕ}
    (hns : ∀ φ, StrictMono (ns φ))
    (hl : ∀ n j, Tendsto (fun k => g (confPushTest hS (cut (ns (asTest U' (comb (dsk n) j)) k)
      (asTest U' (comb (dsk n) j))))) atTop (𝓝 (g' (asTest U' (comb (dsk n) j)))))
    (φ : Test U') (hs : tsupport φ ⊆ points A') : g' φ = ∫ z, vx a v z * φ z := by
  have cutI : ∀ (n : ℕ) (φ : Test U'), tsupport φ ⊆ points A' →
      g' (up (cut n φ)) = ∫ z, vx a v z * cut n φ z := fun n φ h => by
    rw [hg]; exact mean_punct hS hA hm _ ((cut_supp n φ).trans h)
  by_cases h0 : (0 : ℂ) ∈ points A'
  swap
  · obtain ⟨n, hn⟩ := (cut_eq φ fun h => h0 (hs h)).exists
    have e : up (cut n φ) = φ := by ext z; rw [up_apply, hn z]
    have h1 := cutI n φ hs
    rw [e] at h1
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [hn z])
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 A'.isOpen 0 h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  have hD : dsk n ≤ A' := fun z hz => hb (ball_subset_ball hn.le hz)
  have hDU : dsk n ≤ U' := hD.trans hAU
  have hcD : ContinuousOn (vx a v) (points (dsk n)) := hc.mono hD
  have hli : LocallyIntegrableOn (vx a v) (points (dsk n)) :=
    hcD.locallyIntegrableOn (dsk n).isOpen.measurableSet
  -- near the origin the two distributions agree
  have hnear : restrictField (dsk n) g' = regular (dsk n) (vx a v) := by
    refine injective_pairJ (U := dsk n) (funext fun j => ?_)
    show restrictField (dsk n) g' (comb (dsk n) j) = regular (dsk n) (vx a v) (comb (dsk n) j)
    rw [N4_7.restrictField_apply hDU, N25_2.regular_apply hli]
    set θ := asTest U' (comb (dsk n) j) with hθ
    have e : (θ : ℂ → ℝ) = comb (dsk n) j := funext (N4_7.asTest_apply hDU _)
    have hsθ : tsupport θ ⊆ points A' := by
      rw [e]; exact ((comb (dsk n) j).tsupport_subset).trans hD
    have h1 := (lim_of_dom θ ((hc.mono hsθ).integrableOn_compact θ.hasCompactSupport)).comp
      (hns θ).tendsto_atTop
    rw [e] at h1
    refine tendsto_nhds_unique (hl n j) (h1.congr fun k => ?_)
    rw [Function.comp_apply, ← hg]
    exact (cutI _ θ hsθ).symm
  -- a general test is cut in two
  have hsub : tsupport (fun z => bmp (n + 1) z * φ z) ⊆ points (dsk n) := by
    refine tsupport_mul_subset_left.trans ?_
    rw [(bmp (n + 1)).tsupport_eq]
    exact closedBall_subset_ball (by
      show (1 / 2 : ℝ) ^ (n + 1) < (1 / 2) ^ n
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      rw [pow_succ]; linarith)
  let b : Test (dsk n) := ⟨fun z => bmp (n + 1) z * φ z, (bmp (n + 1)).contDiff.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, hsub⟩
  have hbv : ∀ z, b z = bmp (n + 1) z * φ z := fun _ => rfl
  have hsplit : φ = up (cut (n + 1) φ) + asTest U' b := by
    ext z
    show φ z = up (cut (n + 1) φ) z + asTest U' b z
    rw [up_apply, N4_7.asTest_apply hDU, cut_apply, hbv]; ring
  have h2 : g' (asTest U' b) = ∫ z, vx a v z * b z := by
    rw [← N4_7.restrictField_apply hDU, hnear, N25_2.regular_apply hli]
  calc g' φ = g' (up (cut (n + 1) φ)) + g' (asTest U' b) := by
        conv_lhs => rw [hsplit]
        rw [map_add]
    _ = (∫ z, vx a v z * cut (n + 1) φ z) + ∫ z, vx a v z * b z := by rw [cutI _ φ hs, h2]
    _ = ∫ z, vx a v z * φ z := by
        rw [← integral_add (int_mul hc _ ((cut_supp _ φ).trans hs)) (int_mul hcD b hsub)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [cut_apply, hbv]; ring

end Mean
end CriticalFK.P1183
