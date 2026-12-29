import CriticalFK.P466Scene

/-!
# The comparison map between the two sides of the tip

Copied from `IGBlueprint.Lib.ExtYuSide`, with the interval `(lft, rgt)` in place of the half-line `(lft, ∞)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol)
open scoped Real

namespace CriticalFK.P466
open InteractingSLE HalfPlaneSep MartChar.RealFlow IGBlueprint.Lib.ExtYu
open IGBlueprint.Lib.ExtYu.Scene (cmp lft rgt bmap refl_val)

/-- A function which increases near each point of an interval increases. -/
theorem strictMonoOn_of_local {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (h : ∀ c ∈ I, ∃ N ∈ 𝓝 c, StrictMonoOn f N) : StrictMonoOn f I := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have key : ∀ x ∈ Icc a b, a < x → f a < f x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hax₀, hfx₀⟩ := hcon
    set Q := {x | x ∈ Icc a b ∧ a < x ∧ f x ≤ f a} with hQ
    have hQb : BddBelow Q := ⟨a, fun x hx => hx.2.1.le⟩
    have hQne : Q.Nonempty := ⟨x₀, hx₀, hax₀, hfx₀⟩
    set c := sInf Q with hc
    have hac : a ≤ c := le_csInf hQne fun x hx => hx.2.1.le
    have hcb : c ≤ b := (csInf_le hQb ⟨hx₀, hax₀, hfx₀⟩).trans hx₀.2
    obtain ⟨N, hN, hm⟩ := h c (hsub ⟨hac, hcb⟩)
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
    rw [Real.ball_eq_Ioo] at hrN
    obtain ⟨x, hx, hxr⟩ := exists_lt_of_csInf_lt hQne (show sInf Q < c + r by linarith)
    have hcx : c ≤ x := csInf_le hQb hx
    rcases hac.eq_or_lt with he | hlt
    · have := hm (hrN ⟨by linarith, by linarith⟩ : a ∈ N) (hrN ⟨by linarith, hxr⟩ : x ∈ N) hx.2.1
      exact absurd hx.2.2 (not_le.2 this)
    · set y := max a (c - r / 2) with hy
      have hyc : y < c := max_lt hlt (by linarith)
      have h1 : f y < f x := hm (hrN ⟨by linarith [le_max_right a (c - r / 2)], by linarith⟩) (hrN ⟨by linarith, hxr⟩) (hyc.trans_le hcx)
      have h2 : f a ≤ f y := by
        rcases (le_max_left a (c - r / 2)).eq_or_lt with e | e
        · rw [hy, ← e]
        · by_contra hn
          exact absurd (csInf_le hQb ⟨⟨e.le, hyc.le.trans hcb⟩, e, (not_le.1 hn).le⟩) (not_le.2 hyc)
      exact absurd hx.2.2 (not_le.2 (h2.trans_lt h1))
  exact key b ⟨hab.le, le_rfl⟩ hab

namespace Scn
variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scn W s E V T E' Λ F A)
include S

theorem inv_mem {y : ℂ} (hy : y ∈ H) : fwdMapInv V T y ∈ H \ fwdHull V T :=
  QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hV S.hV0 S.hT hy

theorem F_inv_mem {y : ℂ} (hy : y ∈ H) : F (fwdMapInv V T y) ∈ H \ fwdHull W s := by
  have h := S.image_subset (mem_image_of_mem F (S.inv_mem hy))
  exact ⟨h.1, fun hK => h.2 (Or.inl hK)⟩

theorem cmp_mem {y : ℂ} (hy : y ∈ H) : cmp W V s T F y ∈ H :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap S.hW S.hs (S.F_inv_mem hy)

theorem inv_cmp {y : ℂ} (hy : y ∈ H) : fwdMapInv W s (cmp W V s T F y) = F (fwdMapInv V T y) :=
  QuantumZipper.RS.fwdMapInv_fwdMap S.hW S.hW0 S.hs (S.F_inv_mem hy)

theorem lft_nonpos : lft V T ≤ 0 := by
  have := Sec5.Aux61Cpt.le_rightImg_zero (w := fun r => -V r) S.hV.neg S.hT
  unfold lft; linarith

theorem tendsto_F_nhds {q : ℂ} (hq : q ∈ Hbar) : Tendsto F (𝓝[H] q) (𝓝 (F q)) :=
  (S.hFc q hq).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => (le_of_lt hz : (0 : ℝ) ≤ z.im))

/-- **The imaginary part of the comparison map vanishes between the two images of `0`.** -/
theorem tendsto_im {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) :
    Tendsto (fun y => (cmp W V s T F y).im) (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hH : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ H := h𝒰 self_mem_nhdsWithin
  obtain ⟨q, hq, hlim, hcase⟩ := S.cluster h𝒰
  have hFq : F q ∉ H \ fwdHull W s := by
    rcases hcase with hE | ⟨x, rfl, hx0, v, hv, hvT⟩
    · rcases S.EE (mem_image_of_mem F hE) with h | h
      · rw [S.hK]; exact fun h' => (H_diff_fillH_subset_H_diff S.hE.isClosed h').2 h
      · exact fun h' => absurd h (ne_of_gt h'.1)
    · rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exfalso
        have h1 := WangWu.re_fwdMap_le_neg_rightImg S.hV S.hV0 S.hT hneg hv
        rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨S.hT, le_rfl⟩, hvT, Complex.ofReal_re] at h1
        exact absurd h1 (not_le.2 hξ)
      · exfalso
        have h1 := WangWu.rightImg_sub_le_re_fwdMap S.hV S.hV0 S.hT hpos hv
        rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨S.hT, le_rfl⟩, hvT, Complex.ofReal_re] at h1
        exact absurd h1 (not_le.2 hr)
  have h1 := (isMapOut_fwdMap S.hW S.hW0 S.hs).tendsto_im_nhdsWithin (isHPHull_fwdHull S.hW S.hs) hFq
  have h2 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝[H \ fwdHull W s] (F q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(S.tendsto_F_nhds hq).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩), ?_⟩
    · exact hH.mono fun y hy => (S.inv_mem hy).1
    · exact hH.mono fun y hy => S.F_inv_mem hy
  refine (h1.comp h2).congr fun y => by simp [Scene.cmp]

theorem differentiableOn_cmp : DifferentiableOn ℂ (cmp W V s T F) H := by
  have h1 : DifferentiableOn ℂ (fwdMapInv V T) H :=
    (Chart.isConformal_id.loewner S.hV S.hV0 S.hT).1
  exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hW S.hs).comp
    (S.hFd.comp h1 fun y hy => (S.inv_mem hy).1) fun y hy => S.F_inv_mem hy

theorem injOn_cmp : InjOn (cmp W V s T F) H := fun y hy y' hy' h => by
  have h1 := congrArg (fwdMapInv W s) h
  rw [S.inv_cmp hy, S.inv_cmp hy'] at h1
  have h2 := S.injH (S.inv_mem hy).1 (S.inv_mem hy').1 h1
  rw [← QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy, h2,
    QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy']

/-- **The reflection of the comparison map** across the interval between the two images of `0`. -/
theorem exists_reflect {c : ℝ} (hc : lft V T < c) (hr : c < rgt V T) :
    ∃ G, Sec5.Aux61TwoS.IsPosReflect (cmp W V s T F) G c (min (c - lft V T) (rgt V T - c)) := by
  refine Sec5.Aux61TwoS.exists_isPosReflect (lt_min (sub_pos.2 hc) (sub_pos.2 hr)) (S.differentiableOn_cmp.mono inter_subset_left)
    (fun y hy => S.cmp_mem hy.1) (S.injOn_cmp.mono inter_subset_left) fun x hx => ?_
  have := (Sec7.Aux37Side.ofReal_mem_ball_iff (x := c)).1 hx
  exact S.tendsto_im (by linarith [this.1, min_le_left (c - lft V T) (rgt V T - c)])
    (by linarith [this.2, min_le_right (c - lft V T) (rgt V T - c)])

theorem tendsto_cmp {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) :
    Tendsto (cmp W V s T F) (𝓝[H] (ξ : ℂ)) (𝓝[H] (bmap W V s T F ξ : ℂ)) := by
  obtain ⟨G, hG⟩ := S.exists_reflect hξ hr
  rw [← refl_val hG (mem_ball_self hG.pos)]
  exact hG.tendsto_nhdsWithin (mem_ball_self hG.pos)

theorem continuousOn_bmap : ContinuousOn (bmap W V s T F) (Ioo (lft V T) (rgt V T)) := by
  intro ξ hξ
  obtain ⟨G, hG⟩ := S.exists_reflect hξ.1 hξ.2
  have hb : (ξ : ℂ) ∈ ball (ξ : ℂ) _ := mem_ball_self hG.pos
  have hc : ContinuousAt (fun x : ℝ => (G x).re) ξ :=
    (Complex.continuous_re.continuousAt.comp (hG.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hb)] with x hx
  rw [refl_val hG hx, Complex.ofReal_re]

/-- The boundary map increases near each point. -/
theorem bmap_local {c : ℝ} (hc : c ∈ Ioo (lft V T) (rgt V T)) :
    ∃ r > 0, StrictMonoOn (bmap W V s T F) (Ioo (c - r) (c + r)) := by
  obtain ⟨G, hG⟩ := S.exists_reflect hc.1 hc.2
  refine ⟨_, hG.pos, fun ξ hξ ξ' hξ' hlt => ?_⟩
  have h := Sec5.Aux61Cpt.IsPosReflect.strictMonoOn_re hG hξ hξ' hlt
  simp only at h
  rwa [refl_val hG ((Sec7.Aux37Side.ofReal_mem_ball_iff (x := c)).2 hξ), refl_val hG ((Sec7.Aux37Side.ofReal_mem_ball_iff (x := c)).2 hξ'),
    Complex.ofReal_re, Complex.ofReal_re] at h

theorem strictMonoOn_bmap : StrictMonoOn (bmap W V s T F) (Ioo (lft V T) (rgt V T)) := by
  refine strictMonoOn_of_local ordConnected_Ioo fun c hc => ?_
  obtain ⟨r, hr, h⟩ := S.bmap_local hc
  exact ⟨_, Ioo_mem_nhds (by linarith) (by linarith), h⟩

/-- A small half-disc at a boundary value is covered by the chart. -/
theorem exists_halfDisc {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) : ∃ d > 0,
    fwdMapInv W s '' (H ∩ ball ((bmap W V s T F ξ : ℝ) : ℂ) d) ⊆ F '' (H \ fwdHull V T) := by
  obtain ⟨G, hG⟩ := S.exists_reflect hξ hr
  obtain ⟨δ, hδ, h⟩ := Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage hG
  rw [refl_val hG (mem_ball_self hG.pos)] at h
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨ζ, ⟨hζH, hζ⟩, rfl⟩
  obtain ⟨t, ht, rfl, htH, -⟩ := h ζ hζ
  have htH' : t ∈ H := htH hζH
  rw [hG.eqOn ⟨htH', ht⟩, S.inv_cmp htH']
  exact mem_image_of_mem F (S.inv_mem htH')

/-- The boundary value `0` is taken only at `0`. -/
theorem eq_zero_of_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) (h0 : bmap W V s T F ξ = 0) : ξ = 0 := by
  obtain ⟨-, l, hl, hlH, hl0, hlF⟩ := S.tip hT0
  obtain ⟨Fi, -, hFi⟩ := S.exists_inverse
  obtain ⟨G, hG⟩ := S.exists_reflect hξ hr
  have h1 := hG.tendsto_leftInv (Θ := fun w => fwdMap V T (Fi (fwdMapInv W s w))) fun y hy => by
    rw [S.inv_cmp hy.1, hFi _ (S.inv_mem hy.1).1, QuantumZipper.RS.fwdMap_fwdMapInv S.hV S.hV0 S.hT hy.1]
  rw [refl_val hG (mem_ball_self hG.pos), h0] at h1
  have h2 : Tendsto (fun q => fwdMap W s (F q)) l (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hlF, hlH.mono fun q hq => ?_⟩
    have h := S.image_subset (mem_image_of_mem F hq)
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap S.hW S.hs ⟨h.1, fun hK => h.2 (Or.inl hK)⟩
  have h3 := (h1.comp h2).mono_right nhdsWithin_le_nhds
  have h4 : Tendsto (fwdMap V T) l (𝓝 (ξ : ℂ)) := h3.congr' (hlH.mono fun q hq => by
    have h := S.image_subset (mem_image_of_mem F hq)
    simp only [Function.comp_apply]
    rw [QuantumZipper.RS.fwdMapInv_fwdMap S.hW S.hW0 S.hs ⟨h.1, fun hK => h.2 (Or.inl hK)⟩, hFi q hq.1])
  exact_mod_cast tendsto_nhds_unique h4 hl0

theorem bmap_zero (hT0 : 0 < T) : bmap W V s T F 0 = 0 := by
  obtain ⟨-, l, hl, hlH, hl0, hlF⟩ := S.tip hT0
  have h1 := (S.tendsto_cmp (S.lneg hT0) (S.rpos hT0)).mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fwdMap V T) l (𝓝[H] ((0 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hl0, hlH.mono fun q hq => QuantumZipper.FwdHolo.mapsTo_fwdMap S.hV S.hT hq⟩
  have h3 : Tendsto (fun q => fwdMap W s (F q)) l (𝓝 ((bmap W V s T F 0 : ℝ) : ℂ)) :=
    (h1.comp h2).congr' (hlH.mono fun q hq => by
      simp only [Function.comp_apply, Scene.cmp]
      rw [QuantumZipper.RS.fwdMapInv_fwdMap S.hV S.hV0 S.hT hq])
  exact_mod_cast tendsto_nhds_unique h3 hlF


end Scn

end CriticalFK.P466
