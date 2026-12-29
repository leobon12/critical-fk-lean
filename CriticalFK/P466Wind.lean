import CriticalFK.P466Disk
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N79_1RingUnique

/-!
# Winding numbers and frontiers under the inverse of a chart of the disk
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal Classical
namespace CriticalFK.P466
open S44

/-- **Winding numbers are read in a chart.** -/
theorem winds_back {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1)) {β : ℝ≥0 → ℂ} {a b : ℝ≥0}
    (hc : ContinuousOn β (Icc a b)) (hm : ∀ t ∈ Icc a b, β t ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (he : β a = β b) {k : ℤ}
    (h : Winds (fun t => f (β t)) a b (f z) k) : Winds β a b z k := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  have ho : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have c1 : ContinuousOn (dslope f z) (ball 0 1) := ((Complex.differentiableOn_dslope (ho.mem_nhds hz)).2 hd).continuousOn
  have c2 : ∀ w ∈ ball (0 : ℂ) 1, dslope f z w ≠ 0 := fun w hw => by
    rcases eq_or_ne w z with rfl | hne
    · rw [dslope_same]; exact Lib.N79_1Ring.deriv_ne_zero_of_injOn ho hd hi hw
    · rw [dslope_of_ne _ hne, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => hne (hi hw hz e)) (sub_ne_zero.2 hne)
  obtain ⟨L, l1, l2⟩ := Lib.N79_1RingEdge.exists_log (convex_ball (0 : ℂ) 1) ho ⟨0, mem_ball_self one_pos⟩ c1 c2
  refine ⟨fun t => θ t - (L (β t)).im, h1.sub (Complex.continuous_im.comp_continuousOn (l1.comp hc hm)), fun t ht => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ : f (β t) ≠ f z ∧ f (β t) - f z = ‖f (β t) - f z‖ * cis (θ t) := h2 t ht
    have hne : β t ≠ z := fun e => k1 (by rw [e])
    refine ⟨hne, ?_⟩
    have e1 : f (β t) - f z = (β t - z) * Complex.exp (L (β t)) := by
      rw [l2 _ (hm t ht), dslope_of_ne _ hne, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.2 hne)]
    have e2 : Complex.exp (L (β t)) = (Real.exp (L (β t)).re : ℂ) * cis (L (β t)).im := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, mul_comm ((L (β t)).im : ℂ), mul_comm Complex.I]
      try rw [Complex.re_add_im]
    have hr : (Real.exp (L (β t)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hcn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => Lib.N29_8Fin.norm_cis x
    have hc0 : ∀ x : ℝ, cis x ≠ 0 := fun x hx => by have := hcn x; rw [hx] at this; simp at this
    have e3 : ‖f (β t) - f z‖ = ‖β t - z‖ * Real.exp (L (β t)).re := by
      rw [e1, e2, norm_mul, norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have e4 : cis (θ t) = cis (θ t - (L (β t)).im) * cis (L (β t)).im := by rw [← cis_add]; congr 1; ring
    rw [e3, e4, e1, e2] at k2
    show β t - z = ‖β t - z‖ * cis (θ t - (L (β t)).im)
    refine mul_right_cancel₀ (mul_ne_zero hr (hc0 (L (β t)).im)) ?_
    rw [k2]; push_cast; ring
  · simp only [he]
    rw [← h3]; ring

/-- The part of the disk which the chart sends into `V`. -/
def pre (f : ℂ → ℂ) (V : Set ℂ) : Set ℂ := ball 0 1 ∩ f ⁻¹' V

/-- **The frontier of a set inside the domain, read in the chart.** -/
theorem pre_spec {f : ℂ → ℂ} {U V : Set ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hf : BijOn f (ball 0 1) U) (hV : IsOpen V)
    (hK : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    IsOpen (pre f V) ∧ f '' pre f V = V ∧ closure (pre f V) ⊆ ball 0 1 ∧ f '' closure (pre f V) = closure V ∧
      frontier (pre f V) = ball 0 1 ∩ f ⁻¹' frontier V ∧ f '' frontier (pre f V) = frontier V := by
  have ho : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hinv := Lib.N28_2.differentiableOn_invFunOn_ball hd hf.injOn
  rw [hf.image_eq] at hinv
  set j := Function.invFunOn f (ball (0 : ℂ) 1) with hj
  have j1 : ∀ w ∈ U, j w ∈ ball (0 : ℂ) 1 ∧ f (j w) = w := fun w hw => by
    have : w ∈ f '' ball (0 : ℂ) 1 := hf.image_eq ▸ hw
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have j2 : ∀ z ∈ ball (0 : ℂ) 1, j (f z) = z := fun z hz => hf.injOn (j1 _ (hf.mapsTo hz)).1 hz (j1 _ (hf.mapsTo hz)).2
  have e1 : ∀ S ⊆ U, pre f S = j '' S := fun S hS => by
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨f z, h2, j2 z h1⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨(j1 w (hS hw)).1, by show f (j w) ∈ S; rw [(j1 w (hS hw)).2]; exact hw⟩
  have hV' : V ⊆ U := subset_closure.trans hVU
  have o1 : IsOpen (pre f V) := hd.continuousOn.isOpen_inter_preimage ho hV
  have e2 : ∀ S ⊆ U, f '' pre f S = S := fun S hS => by
    rw [e1 S hS, image_image]
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; show f (j v) ∈ S; rw [(j1 v (hS hv)).2]; exact hv
    · exact fun hw => ⟨w, hw, (j1 w (hS hw)).2⟩
  have hc2 : IsCompact (pre f (closure V)) := by
    rw [e1 _ hVU]; exact hK.image_of_continuousOn (hinv.continuousOn.mono hVU)
  have e3 : closure (pre f V) = pre f (closure V) := by
    refine (closure_minimal (inter_subset_inter_right _ (preimage_mono subset_closure)) hc2.isClosed).antisymm ?_
    show pre f (closure V) ⊆ closure (pre f V)
    rw [e1 _ hVU, e1 _ hV']
    exact (hinv.continuousOn.mono hVU).image_closure
  have e4 : frontier (pre f V) = pre f (frontier V) := by
    rw [o1.frontier_eq, e3, hV.frontier_eq]
    ext z; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => h3 h.2⟩
  exact ⟨o1, e2 V hV', e3 ▸ inter_subset_left, by rw [e3]; exact e2 _ hVU, e4, by
    rw [e4]; exact e2 _ (frontier_subset_closure.trans hVU)⟩

end CriticalFK.P466
