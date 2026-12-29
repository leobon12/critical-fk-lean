import CriticalFK.P225Banks
import CriticalFK.P225Change
import IGBlueprint.Lib.N27_4_FarBranch
import IGBlueprint.Lib.N1_1LiftChart

/-!
# P225: the unbounded side of the past

For a stage at an inner time `s`: `im`, the component of the half-plane off the past which the chart `zipChart s` parametrizes.
`far`: it contains all far points. `hidden`: when the tip is a real point `y`, the real points between the root and `y` are not in
its closure. `outer`: beyond `y` the line has not been visited, and the points near it are in `im`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

theorem realPt_inj' {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem closure_half_im' {z : ℂ} (h : pt z ∈ closure half) : (0 : ℝ) ≤ z.im := by
  have h1 : z ∈ closure H := by rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact h
  have h2 : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
  rwa [h2] at h1

theorem sign_mul (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := sign_sq' e x
where sign_sq' (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by cases e <;> simp [Side.sign]

theorem abs_sign (e : Side) (x : ℝ) : e.sign * x ≤ |x| := by cases e <;> simp [Side.sign, le_abs_self, neg_le_abs]

namespace CutAt

variable {w : Word} {X : Stage} {s : ℝ≥0} (C : CutAt w X s)

/-- The side of the target. -/
def im (_ : CutAt w X s) : Set Sph := X.zipChart s '' half

include C

theorem comp : IsComp (half \ (X.segment s).trace) C.im := by
  obtain ⟨a, ha, -, -, hZ, hS, -⟩ := C.reg.exists_fine C.pos C.lt.le
  obtain ⟨U, h1, h, -, -⟩ := StrongMarkov.zipChart_chord ha.good.2.2.1 ha.good.2.2.2 ha.good.1 ha.good.2.1 C.pos
  rw [hZ] at h
  rw [hS] at h1
  unfold im
  rwa [h.1.2.2.1.image_eq]

theorem im_sub : C.im ⊆ half \ (X.segment s).trace := by
  rintro _ ⟨z, hz, rfl⟩; exact C.geo.up hz

theorem im_pre : IsPreconnected C.im := by
  obtain ⟨z, -, h⟩ := C.comp
  rw [h]; exact isPreconnected_connectedComponentIn

theorem absorb {S : Set Sph} (hS : IsPreconnected S) (h1 : S ⊆ half \ (X.segment s).trace) (h2 : (S ∩ C.im).Nonempty) : S ⊆ C.im := by
  obtain ⟨z, -, h⟩ := C.comp
  obtain ⟨q, hq, hq'⟩ := h2
  rw [h] at hq' ⊢
  rw [connectedComponentIn_eq hq']
  exact hS.subset_connectedComponentIn hq h1

theorem bounded : ∃ R > 0, ∀ z : ℂ, pt z ∈ (X.segment s).trace → ‖z‖ ≤ R := by
  have h1 : IsCompact (X.η '' Icc 0 s) := isCompact_Icc.image C.reg.cont
  obtain ⟨R, hR⟩ := h1.isBounded.exists_norm_le
  refine ⟨max R 1, by positivity, fun z hz => ?_⟩
  obtain ⟨t, ht, e⟩ := C.mem_past.1 hz
  exact (hR z ⟨t, ⟨bot_le, ht⟩, (OnePoint.coe_injective e).symm⟩).trans (le_max_left _ _)

/-- Far points of the half-plane come from far points. -/
theorem zip_far (M : ℝ) : ∃ R > 0, ∀ z ∈ H, R < ‖z‖ → ∀ v : ℂ, pt v ∈ half → X.zipChart s (pt v) = pt z → M < ‖v‖ := by
  have h1 : IsCompact (pt '' (closedBall (0 : ℂ) M ∩ Hbar)) :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe
  have h2 : pt '' (closedBall (0 : ℂ) M ∩ Hbar) ⊆ closure half := by
    rintro _ ⟨z, hz, rfl⟩; exact N4_5.pt_mem_closure_half hz.2
  have h3 : IsCompact (X.zipChart s '' (pt '' (closedBall (0 : ℂ) M ∩ Hbar))) := h1.image_of_continuousOn (C.geo.cont.mono h2)
  have h4 : pole ∉ X.zipChart s '' (pt '' (closedBall (0 : ℂ) M ∩ Hbar)) := by
    rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    have h0 : (0 : ℝ) ≤ z.im := hz.2
    rcases h0.eq_or_lt with h5 | h5
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h5])
      by_cases h6 : z.re = 0
      · rw [e, h6, Complex.ofReal_zero, C.zip_tip] at h; exact OnePoint.coe_ne_infty _ h
      · obtain ⟨a, ha⟩ := N42_1Fin.exists_side h6
        rcases C.geo.bd a _ ha with h7 | ⟨y, -, h7⟩
        · rw [show realPt z.re = pt z from congrArg pt e.symm, h] at h7; exact C.geo.fin h7
        · rw [show realPt z.re = pt z from congrArg pt e.symm, h] at h7; exact OnePoint.coe_ne_infty _ h7.symm
    · obtain ⟨y, -, h6⟩ := (C.geo.up ⟨z, h5, rfl⟩).1
      rw [h] at h6; exact OnePoint.coe_ne_infty _ h6
  have h5 := h3.isClosed.isOpen_compl.mem_nhds h4
  have h6 : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff).1 (h6.eventually h5)
  refine ⟨max R 1, by positivity, fun z hz hRz v hv hvz => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v', hv', e⟩ := hv
  have e := OnePoint.coe_injective e
  subst e
  exact hR (show R ≤ ‖z‖ from ((le_max_left _ _).trans hRz.le)) ⟨pt v', ⟨v', ⟨by simpa using hcon, (show 0 < v'.im from hv').le⟩, rfl⟩, hvz⟩

/-- All far points are on the side of the target. -/
theorem far : ∃ R > 0, ∀ z ∈ H, R < ‖z‖ → pt z ∈ C.im := by
  obtain ⟨R, hR, h⟩ := C.bounded
  refine ⟨R, hR, fun z hz hzR => ?_⟩
  have h1 : IsPreconnected (pt '' {z : ℂ | z ∈ H ∧ R < ‖z‖}) := (N27_4.isPreconnected_far hR).image _ OnePoint.continuous_coe.continuousOn
  refine C.absorb h1 ?_ ?_ ⟨z, ⟨hz, hzR⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, fun h' => absurd (h z h') (not_le.2 hz.2)⟩
  · -- the chart fixes the point at infinity
    have h2 : Tendsto (X.zipChart s) (𝓝[half] pole) (𝓝 pole) := by
      have := (C.geo.cont pole (by have := N1_1.pole_mem_closure_half; exact this)).mono subset_closure
      rwa [ContinuousWithinAt, C.geo.inf] at this
    have h3 : {q : Sph | ∀ z : ℂ, q = pt z → R < ‖z‖} ∈ 𝓝 pole := by
      have h4 : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds (by
          rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h)
      filter_upwards [h4] with q hq z hz
      by_contra hcon
      exact hq ⟨z, by simpa using not_lt.1 hcon, hz.symm⟩
    have : NeBot (𝓝[half] pole) := mem_closure_iff_nhdsWithin_neBot.1 N1_1.pole_mem_closure_half
    obtain ⟨q, hq1, hq2⟩ := ((h2.eventually h3).and self_mem_nhdsWithin).exists
    obtain ⟨y, hy, e⟩ := (C.geo.up hq2).1
    exact ⟨pt y, ⟨y, ⟨hy, hq1 y e.symm⟩, rfl⟩, ⟨q, hq2, e.symm⟩⟩

theorem closure_im : closure C.im ⊆ X.zipChart s '' closure half := by
  have h1 : IsCompact (X.zipChart s '' closure half) := (isClosed_closure.isCompact).image_of_continuousOn C.geo.cont
  exact closure_minimal (image_mono subset_closure) h1.isClosed

/-- **The line between the root and a real tip is hidden.** -/
theorem hidden {e : Side} {y t : ℝ} (hy : X.η s = y) (hty : e.sign * t < e.sign * y) (ht : t ∈ e.ray)
    (hn : realPt t ∉ (X.segment s).trace) : realPt t ∉ closure C.im := by
  intro h
  obtain ⟨q, hq, h1⟩ := C.closure_im h
  have hyt : realPt y ∈ (X.segment s).trace := C.mem_past.2 ⟨s, le_rfl, by rw [hy]; rfl⟩
  have hye : y ∈ e.ray := show 0 < e.sign * y from (show 0 < e.sign * t from ht).trans hty
  rcases q with _ | z
  · have : X.zipChart s pole = realPt t := h1
    rw [C.geo.inf] at this; exact OnePoint.coe_ne_infty _ this.symm
  · change X.zipChart s (pt z) = realPt t at h1
    have h0 : (0 : ℝ) ≤ z.im := closure_half_im' hq
    rcases h0.eq_or_lt with h5 | h5
    · have e' : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simp [← h5]))
      rw [e'] at h1
      by_cases h6 : z.re = 0
      · rw [h6, show realPt 0 = pt 0 by simp [realPt], C.zip_tip, hy] at h1
        have := realPt_inj' h1
        rw [this] at hty; exact lt_irrefl _ hty
      · obtain ⟨a, ha⟩ := N42_1Fin.exists_side h6
        have hta : t ∈ a.ray := by
          rcases C.geo.bd a _ ha with h7 | ⟨y', h8, h7⟩
          · exact absurd (h1 ▸ h7) hn
          · rwa [realPt_inj' (h1.symm.trans h7)]
        have hae : a = e := by
          have h8 : 0 < a.sign * t := hta
          have h9 : 0 < e.sign * t := ht
          cases a <;> cases e <;> simp only [Side.sign] at h8 h9 <;> first | rfl | (exfalso; linarith)
        subst hae
        exact absurd (C.geo.far a _ ha t h1 hn y hye hyt) (not_lt.2 hty.le)
    · obtain ⟨y', hy', h6⟩ := (C.geo.up ⟨z, h5, rfl⟩).1
      rw [h1] at h6
      have h7 : 0 < y'.im := hy'
      rw [OnePoint.coe_injective h6] at h7
      simp at h7

/-- An earlier past has a larger target side. -/
theorem im_anti {s' : ℝ≥0} (h0 : 0 < s') (h : s' ≤ s) : ∃ C' : CutAt w X s', C.im ⊆ C'.im := by
  let C' : CutAt w X s' := ⟨C.reg, C.ord, h0, (ENNReal.coe_le_coe.2 h).trans_lt C.lt⟩
  refine ⟨C', C'.absorb C.im_pre (fun q hq => ⟨(C.im_sub hq).1, fun h1 => (C.im_sub hq).2 ?_⟩) ?_⟩
  · obtain ⟨t, ht, e⟩ := C'.mem_past.1 h1
    exact C.mem_past.2 ⟨t, ht.trans h, e⟩
  · obtain ⟨R, hR, h1⟩ := C.far
    obtain ⟨R', hR', h2⟩ := C'.far
    have h3 : ((max R R' + 1 : ℝ) : ℂ) * Complex.I ∈ H := by
      show 0 < (((max R R' + 1 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
    have h4 : ‖((max R R' + 1 : ℝ) : ℂ) * Complex.I‖ = max R R' + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact ⟨_, h1 _ h3 (by rw [h4]; linarith [le_max_left R R']), h2 _ h3 (by rw [h4]; linarith [le_max_right R R'])⟩

/-- **Beyond a real tip the line has not been visited.** -/
theorem outer {e : Side} {y t : ℝ} (hy : X.η s = y) (hye : y ∈ e.ray) (hty : e.sign * y < e.sign * t) :
    realPt t ∉ (X.segment s).trace := by
  intro h
  obtain ⟨s', hs', h1⟩ := C.mem_past.1 h
  have h1 : X.η s' = t := (OnePoint.coe_injective h1).symm
  have hne : s' ≠ s := fun h2 => by
    rw [h2, hy] at h1
    rw [Complex.ofReal_injective h1] at hty; exact lt_irrefl _ hty
  have hlt := lt_of_le_of_ne hs' hne
  have h0 : 0 < s' := by
    rcases eq_or_ne s' 0 with h2 | h2
    · have h3 : X.η 0 = 0 := C.reg.gen.1.1
      rw [h2, h3] at h1
      have h4 : t = 0 := by exact_mod_cast h1.symm
      have h5 : 0 < e.sign * y := hye
      rw [h4, mul_zero] at hty; linarith
    · exact pos_iff_ne_zero.2 h2
  obtain ⟨C', hC'⟩ := C.im_anti h0 hs'
  refine C'.hidden (e := e) (y := t) (t := y) h1 hty hye ?_ (closure_mono hC' ?_)
  · intro h2
    obtain ⟨s'', hs'', h3⟩ := C'.mem_past.1 h2
    have h4 := C.eta_inj (hs''.trans hs') le_rfl (((OnePoint.coe_injective h3).symm).trans hy.symm)
    exact absurd hs'' (not_le.2 (h4 ▸ hlt))
  · have h2 : X.zipChart s (pt 0) = realPt y := by rw [C.zip_tip, hy]; rfl
    rw [← h2]
    have h3 : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
    exact image_closure_subset' C.geo.cont ⟨_, h3, rfl⟩
where
  image_closure_subset' {f : Sph → Sph} (hf : ContinuousOn f (closure half)) : f '' closure half ⊆ closure (f '' half) := hf.image_closure

/-- The points of the half-plane near the line beyond the tip are on the side of the target. -/
theorem outer_nhd {e : Side} {y t : ℝ} (hy : X.η s = y) (hye : y ∈ e.ray) (hty : e.sign * y < e.sign * t) :
    ∃ r > 0, ∀ z ∈ H ∩ ball (t : ℂ) r, pt z ∈ C.im := by
  set K : Set ℂ := X.η '' Icc 0 s
  have hK : IsCompact K := isCompact_Icc.image C.reg.cont
  set m := (e.sign * y + e.sign * t) / 2 with hm
  let L : Set ℂ := {z : ℂ | z.im = 0 ∧ m ≤ e.sign * z.re}
  have hL : IsClosed L := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have hd : Disjoint K L := disjoint_left.2 fun z ⟨a, ha, h1⟩ ⟨h2, h3⟩ => by
    refine C.outer hy hye (t := z.re) (by linarith) (C.mem_past.2 ⟨a, ha.2, ?_⟩)
    rw [h1]; exact congrArg pt (Complex.ext rfl (by simp [h2]))
  obtain ⟨ρ, hρ, h1⟩ := hd.exists_thickenings hK hL
  let S : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < ρ ∧ m ≤ e.sign * z.re}
  have hS : Convex ℝ S := by
    refine (convex_halfSpace_im_gt 0).inter ((convex_halfSpace_im_lt ρ).inter ?_)
    exact convex_halfSpace_ge (f := fun z : ℂ => e.sign * z.re) ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ m
  have hSK : ∀ z ∈ S, z ∉ K := fun z hz hzK => by
    refine disjoint_left.1 h1 (self_subset_thickening hρ _ hzK) (mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨by simp, by simpa using hz.2.2⟩, ?_⟩)
    rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I from by apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1]
    exact hz.2.1
  have hSim : pt '' S ⊆ C.im := by
    refine C.absorb (hS.isPreconnected.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz.1, rfl⟩, fun h2 => ?_⟩
      obtain ⟨a, ha, h3⟩ := C.mem_past.1 h2
      exact hSK z hz ⟨a, ⟨bot_le, ha⟩, (OnePoint.coe_injective h3).symm⟩
    · obtain ⟨R, hR, h2⟩ := C.far
      let q : ℂ := ⟨e.sign * (|m| + R + 1), ρ / 2⟩
      have hq : q ∈ S := ⟨by show 0 < ρ / 2; linarith, by show ρ / 2 < ρ; linarith, by
        show m ≤ e.sign * (e.sign * (|m| + R + 1)); rw [sign_mul]; linarith [le_abs_self m]⟩
      refine ⟨pt q, ⟨q, hq, rfl⟩, h2 q hq.1 (lt_of_lt_of_le ?_ (Complex.abs_re_le_norm q))⟩
      have h3 := abs_sign e q.re
      rw [show e.sign * q.re = |m| + R + 1 from sign_mul _ _] at h3
      linarith [abs_nonneg m]
  have hmt : m < e.sign * t := by rw [hm]; linarith
  refine ⟨min ρ (e.sign * t - m), lt_min hρ (by linarith), fun z hz => hSim ⟨z, ⟨hz.1, ?_, ?_⟩, rfl⟩⟩
  · have h2 : ‖z - t‖ < ρ := (mem_ball_iff_norm.1 hz.2).trans_le (min_le_left _ _)
    have h3 := (Complex.abs_im_le_norm (z - t)).trans_lt h2
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact (le_abs_self _).trans_lt h3
  · have h2 : ‖z - t‖ < e.sign * t - m := (mem_ball_iff_norm.1 hz.2).trans_le (min_le_right _ _)
    have h3 := (Complex.abs_re_le_norm (z - t)).trans_lt h2
    simp only [Complex.sub_re, Complex.ofReal_re] at h3
    have h4 := abs_sign e (t - z.re)
    rw [abs_sub_comm] at h4
    rw [mul_sub] at h4
    linarith

end CutAt

end CriticalFK.P225
