import CriticalFK.P466Side

/-!
# The two kinds of real points of the chart

Copied from `IGBlueprint.Lib.ExtYuFlank`; the argument is known here only up to a multiple of `2π`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol)
open scoped Real

namespace CriticalFK.P466
open InteractingSLE HalfPlaneSep MartChar.RealFlow IGBlueprint.Lib.ExtYu
open IGBlueprint.Lib.ExtYu.Scene (cmp lft rgt bmap refl_val)

namespace Scn
variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scn W s E V T E' Λ F A)
include S

theorem tendsto_inv_alive {x : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol V (x : ℂ) T v) :
    Tendsto (fwdMapInv V T) (𝓝[H] (v T)) (𝓝[H] (x : ℂ)) :=
  tendsto_fwdMapInv_alive S.hV S.hV0 S.hT hv

/-- The logarithm of the derivative of the comparison map. -/
theorem isDerivLog_cmp : IsDerivLog (cmp W V s T F)
    (fun y => logDerivFwd W s (F (fwdMapInv V T y)) + (A (fwdMapInv V T y) + -logDerivFwd V T (fwdMapInv V T y))) H := by
  have h0 := Aux10.isDerivLog_fwdMapInv S.hV S.hV0 S.hT
  have hinv : DifferentiableOn ℂ (fwdMapInv V T) H := (Chart.isConformal_id.loewner S.hV S.hV0 S.hT).1
  have h1 := IsDerivLog.comp QuantumZipper.isOpen_H QuantumZipper.isOpen_H S.hFd hinv
    (fun y hy => (S.inv_mem hy).1) S.log h0
  exact IsDerivLog.comp QuantumZipper.isOpen_H (QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hW S.hs)
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hW S.hs) (S.hFd.comp hinv fun y hy => (S.inv_mem hy).1)
    (fun y hy => S.F_inv_mem hy) (isDerivLog_fwdMap S.hW S.hs) h1

/-- **The arguments agree** up to one multiple of `2π` between the two images of `0`. -/
theorem exists_arg : ∃ n : ℤ, ∀ ξ : ℝ, lft V T < ξ → ξ < rgt V T →
    Tendsto (fun y => (logDerivFwd W s (F (fwdMapInv V T y))).im -
      ((logDerivFwd V T (fwdMapInv V T y)).im - (A (fwdMapInv V T y)).im)) (𝓝[H] (ξ : ℂ)) (𝓝 (2 * π * n)) := by
  have hint : ∀ ξ' ∈ Ioo (lft V T) (rgt V T), ∃ n : ℤ, Tendsto (fun y => (logDerivFwd W s (F (fwdMapInv V T y))).im -
      ((logDerivFwd V T (fwdMapInv V T y)).im - (A (fwdMapInv V T y)).im)) (𝓝[H] (ξ' : ℂ)) (𝓝 (2 * π * n)) := fun ξ' hξ' => by
    obtain ⟨G, hG⟩ := S.exists_reflect hξ'.1 hξ'.2
    obtain ⟨n, hn⟩ := hG.exists_int_tendsto_im (S.isDerivLog_cmp.1.continuousOn.mono inter_subset_left)
      fun z hz => S.isDerivLog_cmp.2 z hz.1
    refine ⟨n, hn.congr fun y => ?_⟩
    simp only [Complex.add_im, Complex.neg_im]; ring
  by_cases hne : (Ioo (lft V T) (rgt V T)).Nonempty
  · obtain ⟨ξ₀, h₀⟩ := hne
    obtain ⟨n, hn⟩ := hint ξ₀ h₀
    refine ⟨n, fun ξ h1 h2 => ?_⟩
    have key := limit_const (a := fun y => (logDerivFwd W s (F (fwdMapInv V T y))).im -
      ((logDerivFwd V T (fwdMapInv V T y)).im - (A (fwdMapInv V T y)).im) - 2 * π * n) (J := Ioo (lft V T) (rgt V T))
      isPreconnected_Ioo (fun x hx => ?_) h₀ (by simpa using hn.sub_const (2 * π * n)) ⟨h1, h2⟩
    · simpa using key.add_const (2 * π * n)
    · obtain ⟨m, hm⟩ := hint x hx
      refine ⟨m - n, ?_⟩
      have := hm.sub_const (2 * π * n)
      convert this using 2
      push_cast; ring
  · exact ⟨0, fun ξ h1 h2 => absurd ⟨ξ, h1, h2⟩ hne⟩

theorem bmap_pos (hT0 : 0 < T) {ξ : ℝ} (hr : ξ < rgt V T) (hpos : 0 < ξ) : 0 < bmap W V s T F ξ := by
  rw [← S.bmap_zero hT0]
  exact S.strictMonoOn_bmap ⟨S.lneg hT0, S.rpos hT0⟩ ⟨(S.lneg hT0).trans hpos, hr⟩ hpos

theorem bmap_neg (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hneg : ξ < 0) : bmap W V s T F ξ < 0 := by
  rw [← S.bmap_zero hT0]
  exact S.strictMonoOn_bmap ⟨hξ, hneg.trans (S.rpos hT0)⟩ ⟨S.lneg hT0, S.rpos hT0⟩ hneg

/-- Between the images of the two sides of `0` the boundary value is not the image of a surviving point. -/
theorem not_alive_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) {x : ℝ} {v : ℝ → ℂ}
    (hv : IsForwardSol W (x : ℂ) s v) : v s ≠ (bmap W V s T F ξ : ℂ) := by
  intro he
  have := FiniteEndpoint.neBot_nhdsWithin_H (z := (ξ : ℂ)) (by simp)
  set 𝒰 := Ultrafilter.of (𝓝[H] (ξ : ℂ))
  have h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[H] (ξ : ℂ) := Ultrafilter.of_le _
  have hH : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ H := h𝒰 self_mem_nhdsWithin
  obtain ⟨q, hq, hlim, hcase⟩ := S.cluster h𝒰
  have h1 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝 (F q)) :=
    (S.tendsto_F_nhds hq).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hH.mono fun y hy => (S.inv_mem hy).1⟩)
  have h2 := (tendsto_fwdMapInv_alive S.hW S.hW0 S.hs hv).comp ((he ▸ S.tendsto_cmp hξ hr).mono_left h𝒰)
  have h3 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝 (x : ℂ)) :=
    (h2.mono_right nhdsWithin_le_nhds).congr' (hH.mono fun y hy => S.inv_cmp hy)
  have hFq : F q = x := tendsto_nhds_unique h1 h3
  rcases hcase with hE | ⟨y, rfl, hy0, w, hw, hwT⟩
  · exact S.alive x v hv (by rw [← hFq]; exact (S.tip hT0).1 (mem_image_of_mem F hE))
  · rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have h1 := WangWu.re_fwdMap_le_neg_rightImg S.hV S.hV0 S.hT hneg hw
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hw ⟨S.hT, le_rfl⟩, hwT, Complex.ofReal_re] at h1
      exact absurd h1 (not_le.2 hξ)
    · have h1 := WangWu.rightImg_sub_le_re_fwdMap S.hV S.hV0 S.hT hpos hw
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hw ⟨S.hT, le_rfl⟩, hwT, Complex.ofReal_re] at h1
      exact absurd h1 (not_le.2 hr)

theorem bmap_le (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) : bmap W V s T F ξ ≤ rgt W s := by
  by_contra hn
  obtain ⟨x, -, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hW S.hs
    (show rightImg W 0 s < bmap W V s T F ξ + W s by unfold rgt at hn; linarith)
  obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hW S.hW0 S.hs hx
  exact S.not_alive_bmap hT0 hξ hr hu (by rw [hus, hg]; push_cast; ring)

theorem le_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) : lft W s ≤ bmap W V s T F ξ := by
  by_contra hn
  obtain ⟨x, -, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hW.neg S.hs
    (show rightImg (fun r => -W r) 0 s < -bmap W V s T F ξ - W s by unfold lft at hn; linarith)
  obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hW.neg (by simp [S.hW0]) S.hs hx
  have h1 := QuantumZipper.RS.isForwardSol_neg hu
  have e : (fun t => -(-W) t) = W := funext fun t => neg_neg _
  have h2 : IsForwardSol W ((-x : ℝ) : ℂ) s (fun t => -u t) := by
    rw [e] at h1; rwa [Complex.ofReal_neg]
  exact S.not_alive_bmap hT0 hξ hr h2 (by simp only [hus, hg, Pi.neg_apply]; push_cast; ring)

/-- A connected set which joins the neighbourhood of a boundary point `x` to a set away from `x` has an image which is not small. -/
theorem no_shrink {x δ : ℝ} (hx : x ≠ 0) (hδ : 0 < δ) : ∃ r > 0, ∀ C ⊆ H, IsPreconnected C → (∃ y ∈ C, ‖y - x‖ < r) →
    (∃ y ∈ C, δ ≤ ‖y - x‖) → ∃ y ∈ C, r ≤ ‖F y - F x‖ := by
  by_contra hn
  push Not at hn
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose C hCH hC h1 h2 h3 using fun n : ℕ => hn _ (hr n)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- on every small circle there is a point with the value `F x`
  have key : ∀ ρ ∈ Ioo 0 δ, F ((x + ρ : ℝ) : ℂ) = F x ∨ F ((x - ρ : ℝ) : ℂ) = F x := by
    intro ρ hρ
    have h4 : ∀ᶠ n in atTop, ∃ y ∈ C n, ‖y - x‖ = ρ := by
      filter_upwards [h0.eventually (gt_mem_nhds hρ.1)] with n hnρ
      obtain ⟨a, ha, ha1⟩ := h1 n
      obtain ⟨b, hb, hb1⟩ := h2 n
      exact (hC n).intermediate_value ha hb (f := fun y : ℂ => ‖y - x‖) (by fun_prop)
        ⟨(ha1.trans hnρ).le, hρ.2.le.trans hb1⟩
    have h5 : ∃ᶠ n in atTop, ∃ y ∈ C n, ‖y - x‖ = ρ := h4.frequently
    choose! y hy hyρ using fun (n : ℕ) (h : ∃ y ∈ C n, ‖y - x‖ = ρ) => h
    have hcpt : IsCompact (sphere (x : ℂ) ρ ∩ Hbar) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨z, hz, hcl⟩ := hcpt.exists_mapClusterPt_of_frequently (f := y) (l := atTop) (by
      refine (h4.mono fun n hn => ⟨?_, ?_⟩).frequently
      · rw [mem_sphere, dist_eq_norm]; exact hyρ n hn
      · exact le_of_lt (show (0 : ℝ) < _ from hCH n (hy n hn)))
    have hzF : F z = F x := by
      obtain ⟨φ, hφ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
      have h6 : Tendsto (fun n => F (y (φ n))) atTop (𝓝 (F z)) := by
        refine (S.hFc z hz.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
        filter_upwards [hφ.tendsto_atTop.eventually h4] with n hn
        exact le_of_lt (show (0 : ℝ) < _ from hCH _ (hy _ hn))
      have h7 : Tendsto (fun n => F (y (φ n))) atTop (𝓝 (F x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h0.comp hφ.tendsto_atTop)
        filter_upwards [hφ.tendsto_atTop.eventually h4] with n hn
        exact (h3 _ _ (hy _ hn)).le
      exact tendsto_nhds_unique h6 h7
    have hzim : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) hz.2
      -- an interior point has no boundary value
      have h10 := S.mapsTo (show z ∈ H from hpos)
      rw [hzF] at h10
      rcases S.bdry x hx with h11 | h11
      · exact h10.2 h11
      · exact lt_irrefl _ (h11 ▸ (show 0 < (F x).im from h10.1))
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have h8 : |z.re - x| = ρ := by
      have h9 := hz.1
      rw [mem_sphere, dist_eq_norm, hzr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h9
      exact h9
    rw [hzr] at hzF
    rcases abs_choice (z.re - x) with h | h
    · left; rw [show x + ρ = z.re by linarith]; exact hzF
    · right; rw [show x - ρ = z.re by linarith]; exact hzF
  obtain ⟨x₁, hx₁, hne⟩ := S.thin (F x) x (x + δ) (by linarith)
  have hcR : Continuous fun u : ℝ => F (u : ℂ) := by
    rw [← continuousOn_univ]
    exact S.hFc.comp Complex.continuous_ofReal.continuousOn fun u _ => by simp [Hbar]
  have hU : IsOpen ({u : ℝ | F (u : ℂ) ≠ F x} ∩ Ioo x (x + δ)) := (isOpen_ne_fun hcR continuous_const).inter isOpen_Ioo
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds ⟨hne, hx₁⟩)
  obtain ⟨x₂, hx₂, hne₂⟩ := S.thin (F x) (2 * x - b) (2 * x - a) (by linarith [hab.1, hab.2])
  have h12 := hsub (show 2 * x - x₂ ∈ Ioo a b from ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩)
  rcases key (x - x₂) ⟨by linarith [h12.2.1], by linarith [h12.2.2]⟩ with h | h
  · exact h12.1 (by rw [show 2 * x - x₂ = x + (x - x₂) by ring]; exact h)
  · exact hne₂ (by rw [show x₂ = x - (x - x₂) by ring]; exact h)

/-- **Outer points**: the chart lands away from the ambient hull at the image of a surviving point. -/
theorem outer {x : ℝ} (hx : x ≠ 0) {v : ℝ → ℂ} (hv : IsForwardSol V (x : ℂ) T v) :
    F x ∈ Λ ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T))
      (𝓝[Theorem14.SB.FinRel.freeNear (fwdHull W s) Λ (F x) r] (F x)) := by
  refine ⟨S.bdry x hx, ?_⟩
  have hxK := RealContact.Term.notMem_closure_fwdHull_of_alive S.hV S.hT ⟨v, hv⟩
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hxK
  obtain ⟨r, hr, hrC⟩ := S.no_shrink hx hδ
  have h1 : Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T)) (𝓝 (F x)) :=
    (S.tendsto_F_nhds (by simp [Hbar])).comp (S.tendsto_inv_alive hv)
  have h0 : Tendsto (fwdMapInv V T) (𝓝[H] (v T)) (𝓝 (x : ℂ)) := (S.tendsto_inv_alive hv).mono_right nhdsWithin_le_nhds
  refine ⟨r, hr, tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, h1 (ball_mem_nhds _ hr), h0 (ball_mem_nhds _ hr)] with y hy hyb hyx
  have hzH := (S.inv_mem hy).1
  have hmem : F (fwdMapInv V T y) ∈ (H \ Λ) ∩ ball (F x) r := ⟨S.mapsTo hzH, hyb⟩
  refine ⟨hmem, Set.disjoint_left.2 fun k hk hkK => ?_⟩
  set C := connectedComponentIn ((H \ Λ) ∩ ball (F x) r) (F (fwdMapInv V T y)) with hC
  have hCD : C ⊆ F '' H := by
    obtain ⟨z₀, hz₀, he⟩ := S.comp
    have hyD : F (fwdMapInv V T y) ∈ connectedComponentIn (H \ Λ) z₀ := by rw [← he]; exact mem_image_of_mem F hzH
    rw [he, connectedComponentIn_eq hyD]
    exact connectedComponentIn_mono _ inter_subset_left
  obtain ⟨G, hGd, hG⟩ := S.exists_inverse
  have hGC : IsPreconnected (G '' C) :=
    isPreconnected_connectedComponentIn.image G (hGd.continuousOn.mono hCD)
  have hGH : G '' C ⊆ H := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hCD hw
    rw [hG z hz]; exact hz
  obtain ⟨q, hq, hqk⟩ := hCD hk
  have hqC : q ∈ G '' C := ⟨k, hk, by rw [← hqk, hG q hq]⟩
  by_cases hqK : q ∈ fwdHull V T
  · obtain ⟨w, ⟨c, hc, rfl⟩, hw⟩ := hrC _ hGH hGC ⟨_, ⟨_, mem_connectedComponentIn hmem, hG _ hzH⟩, by
      rw [← dist_eq_norm]; exact hyx⟩ ⟨q, hqC, by
        by_contra hn
        exact hδK (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hn) (subset_closure hqK)⟩
    obtain ⟨z, hz, rfl⟩ := hCD hc
    rw [hG z hz] at hw
    have h2 := (connectedComponentIn_subset _ _ hc).2
    rw [mem_ball, dist_eq_norm] at h2
    exact absurd h2 (not_lt.2 hw)
  · exact (S.image_subset (mem_image_of_mem F ⟨hq, hqK⟩)).2 (Or.inl (by rw [hqk]; exact hkK))

end Scn

end CriticalFK.P466
