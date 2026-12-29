import CriticalFK.P1387Iso
import CriticalFK.P1387Circle
import CriticalFK.P703Plan
import CriticalFK.P486Orient
import CriticalFK.P266Uniform
import InteractingSLE.Foundations.Topology.Schoenflies.Disc
import IGBlueprint.Lib.N79_1RingUnique
import Mathlib.Analysis.Calculus.Deriv.Star

/-! P1387: every homeomorphism of the sphere, or its complex conjugate, is isotopic to the identity (`P703.Gap6`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Real ComplexConjugate
namespace CriticalFK.P1387

/-- A plane homeomorphism whose boundary values on the unit circle are those of a disk chart after an increasing lift. -/
theorem pos_core (g : ℂ ≃ₜ ℂ) {φ : ℂ → ℂ} (hφc : ContinuousOn φ (closedBall 0 1)) (hφi : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = g '' closedBall 0 1) (h0 : φ 0 = 0) {a : ℂ} (hd : HasDerivAt φ a 0) (ha : a ≠ 0)
    {σ : ℝ → ℝ} (hc : Continuous σ) (hs : StrictMono σ) (hp : ∀ x, σ (x + 2 * π) = σ x + 2 * π)
    (he : ∀ x : ℝ, φ (Circle.exp (σ x)) = g (Circle.exp x)) : Pos g.onePointCongr := by
  obtain ⟨R, hRc, hRb, hRn, hRs, hRe⟩ := exists_twist hc hs hp
  have hRm : ∀ z, R z ∈ closedBall (0 : ℂ) 1 ↔ ‖z‖ ≤ 1 := fun z => by rw [mem_closedBall_zero_iff, hRn]
  let h : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then g.symm (φ (R z)) else z
  have hin : ∀ z, ‖z‖ ≤ 1 → h z = g.symm (φ (R z)) := fun z hz => by simp only [h]; exact ite_eq_left hz
  have hcirc : ∀ z, ‖z‖ = 1 → g.symm (φ (R z)) = z := fun z hz => by
    have h1 := polar z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    rw [h1, hRe, he, g.symm_apply_apply]
  have hout : ∀ z, 1 ≤ ‖z‖ → h z = z := fun z hz => by
    rcases hz.eq_or_lt with h1 | h1
    · rw [hin z h1.symm.le, hcirc z h1.symm]
    · simp only [h]; exact ite_eq_right (not_le.2 h1)
  have hball : ∀ z, ‖z‖ ≤ 1 → ‖h z‖ ≤ 1 := fun z hz => by
    have h1 : φ (R z) ∈ g '' closedBall 0 1 := him ▸ mem_image_of_mem φ ((hRm z).2 hz)
    obtain ⟨w, hw, hw'⟩ := h1
    rw [hin z hz, ← hw', g.symm_apply_apply]
    exact mem_closedBall_zero_iff.1 hw
  have hcont : Continuous h := by
    have h1 : ContinuousOn h (closedBall 0 1) := by
      refine ContinuousOn.congr (f := fun z => g.symm (φ (R z))) ?_ fun z hz => hin z (mem_closedBall_zero_iff.1 hz)
      exact g.symm.continuous.comp_continuousOn (hφc.comp hRc.continuousOn fun z hz =>
        (hRm z).2 (mem_closedBall_zero_iff.1 hz))
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have h2 : ContinuousOn h {z : ℂ | 1 ≤ ‖z‖} := continuousOn_id.congr fun z hz => hout z hz
    rw [← continuousOn_univ]
    convert h1.union_of_isClosed h2 isClosed_closedBall hcl using 1
    refine (eq_univ_of_forall fun z => ?_).symm
    rcases le_total ‖z‖ 1 with h | h
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr h
  have hbij : Function.Bijective h := by
    constructor
    · intro z w hzw
      rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · rw [hin z hz, hin w hw] at hzw
        exact hRb.1 (hφi ((hRm z).2 hz) ((hRm w).2 hw) (g.symm.injective hzw))
      · rw [hout w hw.le] at hzw
        exact absurd (hzw ▸ hball z hz) (not_le.2 hw)
      · rw [hout z hz.le] at hzw
        exact absurd (hzw ▸ hball w hw) (not_le.2 hz)
      · rwa [hout z hz.le, hout w hw.le] at hzw
    · intro w
      rcases le_total ‖w‖ 1 with hw | hw
      · have h1 : g w ∈ φ '' closedBall 0 1 := him ▸ mem_image_of_mem g (mem_closedBall_zero_iff.2 hw)
        obtain ⟨u, hu, hu'⟩ := h1
        obtain ⟨z, rfl⟩ := hRb.2 u
        exact ⟨z, by rw [hin z ((hRm z).1 hu), hu', g.symm_apply_apply]⟩
      · exact ⟨w, hout w hw⟩
  obtain ⟨e, he'⟩ := exists_homeo hcont hbij hout
  have h1 : Pos e.onePointCongr := pos_alexander e fun z hz => (he' z).trans (hout z hz)
  have hnear : ∀ z : ℂ, ‖z‖ < 1 / 2 → (e.trans g) z = φ z := fun z hz => by
    change g (e z) = _
    rw [he', hin z (by linarith), g.apply_symm_apply, hRs z hz]
  have h2 : Pos (e.trans g).onePointCongr := by
    refine pos_deriv _ ha ((hnear 0 (by norm_num)).trans h0) (hd.congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    exact hnear z (mem_ball_zero_iff.1 hz)
  convert h1.symm.trans h2 using 1
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (by
      change g z = g (e (e.symm z)); rw [e.apply_symm_apply])

/-- The disk chart of the image of the unit disk. -/
theorem exists_chart (g : ℂ ≃ₜ ℂ) (hg : g 0 = 0) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = g '' closedBall 0 1 ∧ φ '' sphere 0 1 = g '' sphere 0 1 ∧ φ 0 = 0 ∧
      ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt φ a 0 := by
  have hfr : frontier (g '' ball 0 1) = g '' sphere 0 1 := by
    rw [← g.image_frontier, frontier_ball (0 : ℂ) one_ne_zero]
  have hcomp : ∀ a ∉ g '' ball 0 1, ¬ Bornology.IsBounded (connectedComponentIn (g '' ball 0 1)ᶜ a) := by
    -- the image of a ray is an unbounded connected part of the complement
    intro a ha hb
    obtain ⟨b, rfl⟩ := g.surjective a
    have hb1 : 1 ≤ ‖b‖ := not_lt.1 fun h => ha ⟨b, mem_ball_zero_iff.2 h, rfl⟩
    let T : Set ℂ := (fun r : ℝ => g ((r : ℂ) * b)) '' Ici 1
    have hT : IsPreconnected T := isPreconnected_Ici.image _ (by fun_prop)
    have hsub : T ⊆ connectedComponentIn (g '' ball 0 1)ᶜ (g b) := by
      refine hT.subset_connectedComponentIn ⟨1, le_refl (1 : ℝ), by simp⟩ ?_
      rintro _ ⟨r, hr, rfl⟩ ⟨w, hw, hw'⟩
      have hr' : (1 : ℝ) ≤ r := hr
      rw [g.injective hw', mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at hw
      nlinarith
    have hbT := (hb.subset hsub).isCompact_closure.image g.symm.continuous
    obtain ⟨M, hM⟩ := hbT.isBounded.exists_norm_le
    have hr : (1 : ℝ) ≤ max 1 (M + 1) := le_max_left _ _
    have h7 := hM (((max 1 (M + 1) : ℝ) : ℂ) * b)
      ⟨_, subset_closure ⟨_, hr, rfl⟩, g.symm_apply_apply _⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h7
    nlinarith [le_max_right 1 (M + 1)]
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := InteractingSLE.Foundations.Schoenflies.carath_basepoint
    (U := g '' ball 0 1) (p := 0) (g.isOpenMap _ isOpen_ball)
    ((convex_ball (0 : ℂ) 1).isPreconnected.image g g.continuous.continuousOn) ⟨0, by simp, hg⟩
    (((isCompact_closedBall (0 : ℂ) 1).image g.continuous).isBounded.subset (image_mono ball_subset_closedBall))
    hcomp
    (hfr ▸ ⟨g, g.continuous.continuousOn, g.injective.injOn, rfl⟩)
  refine ⟨φ, h1, h2, ?_, h6.trans hfr, h4, deriv φ 0, ?_, ?_⟩
  · rw [← ball_union_sphere, image_union, image_union, h5, h6, hfr]
  · exact IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_ball h3 (h2.mono ball_subset_closedBall) (by simp)
  · exact (h3.differentiableAt (isOpen_ball.mem_nhds (by simp))).hasDerivAt

theorem conj_exp (x : ℝ) : conj (Circle.exp x : ℂ) = (Circle.exp (-x) : ℂ) := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- The dichotomy for a plane homeomorphism which fixes 0. -/
theorem plane_dichotomy (g : ℂ ≃ₜ ℂ) (hg : g 0 = 0) :
    Pos g.onePointCongr ∨ Pos (g.trans Complex.conjLIE.toHomeomorph).onePointCongr := by
  obtain ⟨φ, hφc, hφi, him, hims, h0, a, ha, hd⟩ := exists_chart g hg
  have hsub : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by simp
  let Φ : Circle → ℂ := fun u => φ u
  have hΦc : Continuous Φ := hφc.comp_continuous continuous_subtype_val hsub
  have hΦi : Function.Injective Φ := fun u v h => Subtype.ext (hφi (hsub u) (hsub v) h)
  have hex : ∀ x : ℝ, ∃ u : Circle, Φ u = g (Circle.exp x) := fun x => by
    have h1 : g (Circle.exp x) ∈ φ '' sphere 0 1 := hims ▸ mem_image_of_mem g (by simp)
    obtain ⟨w, hw, hw'⟩ := h1
    exact ⟨⟨w, hw⟩, hw'⟩
  choose c hcΦ using hex
  have hcc : Continuous c := by
    rw [(hΦc.isClosedEmbedding hΦi).isEmbedding.continuous_iff]
    refine Continuous.congr (f := fun x : ℝ => g (Circle.exp x)) ?_ fun x => (hcΦ x).symm
    exact g.continuous.comp (continuous_subtype_val.comp Circle.exp.continuous)
  obtain ⟨σ, hσc, hσ, h⟩ := exists_lift hcc fun x y => by
    rw [← hΦi.eq_iff, hcΦ, hcΦ, g.injective.eq_iff]
    exact Subtype.val_inj
  have he : ∀ x : ℝ, φ (Circle.exp (σ x)) = g (Circle.exp x) := fun x => by rw [hσ]; exact hcΦ x
  rcases h with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · exact Or.inl (pos_core g hφc hφi him h0 hd ha hσc hs hp he)
  · right
    have hcm : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → conj z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.1 hz
    refine pos_core (g.trans Complex.conjLIE.toHomeomorph) (φ := fun z => conj (φ (conj z))) (a := conj a)
      (σ := fun x => -σ x) ?_ ?_ ?_ ?_ ?_ ?_ hσc.neg (fun x y h => neg_lt_neg (hs h)) (fun x => ?_) fun x => ?_
    · exact Complex.continuous_conj.comp_continuousOn (hφc.comp Complex.continuous_conj.continuousOn hcm)
    · intro z hz w hw h
      exact (starRingEnd ℂ).injective (hφi (hcm z hz) (hcm w hw) ((starRingEnd ℂ).injective h))
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 : φ (conj z) ∈ g '' closedBall 0 1 := him ▸ mem_image_of_mem φ (hcm z hz)
        obtain ⟨u, hu, hu'⟩ := h1
        exact ⟨u, hu, congrArg conj hu'⟩
      · rintro ⟨u, hu, rfl⟩
        have h1 : g u ∈ φ '' closedBall 0 1 := him ▸ mem_image_of_mem g hu
        obtain ⟨z, hz, hz'⟩ := h1
        exact ⟨conj z, hcm z hz, by
          change conj (φ (conj (conj z))) = conj (g u); rw [Complex.conj_conj, hz']⟩
    · simp [h0]
    · have h1 : HasDerivAt φ a (conj (0 : ℂ)) := by rwa [map_zero]
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2
    · simpa using ha
    · rw [hp]; ring
    · change conj (φ (conj (Circle.exp (-σ x) : ℂ))) = conj (g (Circle.exp x))
      rw [conj_exp, neg_neg, he]

/-- **Kneser**: every homeomorphism of the sphere is isotopic to the identity, or its complex conjugate is. -/
theorem Gap6_of : CriticalFK.P703.Gap6 := by
  intro F
  obtain ⟨B, hB, hB0, hB1⟩ := P486.exists_mobius_pair
    (p := F (IGBlueprint.pt 0)) (q := F IGBlueprint.pole) fun h => OnePoint.coe_ne_infty _ (F.injective h)
  have hBp : Pos B.symm := pos_mobius (P266.mobius_symm hB)
  obtain ⟨g, hg, hg'⟩ := P486.exists_plane (F.trans B) hB1
  have h0 : g 0 = 0 := OnePoint.coe_injective ((hg' 0).symm.trans hB0)
  have hF : F = (F.trans B).trans B.symm := by
    ext x; exact (B.symm_apply_apply _).symm
  rcases plane_dichotomy g h0 with h | h
  · left
    rw [hg] at h
    rw [hF]
    exact h.trans hBp
  · right
    have h1 : (g.trans Complex.conjLIE.toHomeomorph).onePointCongr = (F.trans B).trans P703.conjSphere := by
      rw [← hg]
      ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rfl
    rw [h1] at h
    have h2 := h.trans (hBp.conj P703.conjSphere)
    convert h2 using 1
    ext x
    change P703.conjSphere (F x) =
      P703.conjSphere (B.symm (P703.conjSphere.symm (P703.conjSphere (B (F x)))))
    rw [P703.conjSphere.symm_apply_apply, B.symm_apply_apply]

end CriticalFK.P1387
#print axioms CriticalFK.P1387.Gap6_of
