import CriticalFK.P30RingTop

/-! P615, topology of the plane: a closed cell in the disk leaves a ring. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P615
open LQGMetric.JordanMap InteractingSLE.WangWu

/-- If the complement of `K` is connected, so is the part of it in the disk: push the outside into a collar. -/
theorem isPreconnected_ball_diff {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ ball 0 1) (hc : IsPreconnected Kᶜ) :
    IsPreconnected (ball (0 : ℂ) 1 \ K) := by
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖w‖ < 1 := by simpa using hs hw
      exact ⟨max ‖w‖ (1 / 2), by positivity, max_lt h1 (by norm_num), fun v hv => (hmax hv).trans (le_max_left _ _)⟩
  set e : ℂ → ℝ := fun z => max (‖z‖ - ρ) 0 with he
  have e0 : ∀ z, 0 ≤ e z := fun z => le_max_right _ _
  set m : ℂ → ℝ := fun z => (ρ + (1 - ρ) * (e z / (1 + e z))) / (ρ + e z) with hm
  have hmc : Continuous m := by
    have hec : Continuous e := by fun_prop
    refine Continuous.div (continuous_const.add (continuous_const.mul (hec.div (by fun_prop) fun z => ?_)))
      (by fun_prop) fun z => ?_ <;> have := e0 z <;> positivity
  have hin : ∀ z, ‖z‖ ≤ ρ → m z = 1 := fun z hz => by
    have : e z = 0 := max_eq_right (by linarith)
    simp [hm, this, ρ0.ne']
  have hout : ∀ z, ρ < ‖z‖ → ‖(m z : ℂ) * z‖ = ρ + (1 - ρ) * ((‖z‖ - ρ) / (1 + (‖z‖ - ρ))) := fun z hz => by
    have h1 : e z = ‖z‖ - ρ := max_eq_left (by linarith)
    have h2 : 0 < ‖z‖ - ρ := by linarith
    have h3 : 0 < 1 - ρ := by linarith
    have h4 : 0 < ‖z‖ := ρ0.trans hz
    have h5 : 0 ≤ m z := by simp only [hm, h1]; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h5]
    simp only [hm, h1]
    rw [add_sub_cancel, div_mul_cancel₀ _ h4.ne']
  have himg : (fun z => (m z : ℂ) * z) '' Kᶜ = ball 0 1 \ K := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_or_gt ‖z‖ ρ with h | h
      · simp only [hin z h, Complex.ofReal_one, one_mul]
        exact ⟨by simpa using h.trans_lt ρ1, hz⟩
      · have h1 := hout z h
        have h2 : 0 < ‖z‖ - ρ := by linarith
        have h3 : (‖z‖ - ρ) / (1 + (‖z‖ - ρ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have h4 : 0 < (‖z‖ - ρ) / (1 + (‖z‖ - ρ)) := by positivity
        refine ⟨?_, fun hk => ?_⟩
        · rw [mem_ball_zero_iff, h1]; nlinarith
        · have := hρ _ hk; rw [h1] at this; nlinarith
    · rintro w ⟨hw, hwK⟩
      rcases le_or_gt ‖w‖ ρ with h | h
      · exact ⟨w, hwK, by simp [hin w h]⟩
      · have hw1 : ‖w‖ < 1 := by simpa using hw
        have hw0 : 0 < ‖w‖ := ρ0.trans h
        set x := (‖w‖ - ρ) / (1 - ‖w‖) with hx
        have hx0 : 0 < x := div_pos (by linarith) (by linarith)
        set z : ℂ := (((ρ + x) / ‖w‖ : ℝ) : ℂ) * w with hz
        have hzn : ‖z‖ = ρ + x := by
          rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
        have h1 : e z = x := by simp only [he, hzn]; rw [add_sub_cancel_left]; exact max_eq_left hx0.le
        refine ⟨z, fun hk => absurd (hρ z hk) (by rw [hzn]; linarith), ?_⟩
        show (m z : ℂ) * z = w
        have h2 : m z * ((ρ + x) / ‖w‖) = 1 := by
          have h3 : x / (1 + x) = (‖w‖ - ρ) / (1 - ρ) := by
            have : 1 - ‖w‖ ≠ 0 := by linarith
            have h' : 1 - ρ ≠ 0 := by linarith
            have h'' : 1 + x = (1 - ρ) / (1 - ‖w‖) := by rw [hx]; field_simp; ring
            rw [h'', hx]; field_simp
          have h4 : ρ + x ≠ 0 := by positivity
          have h' : 1 - ρ ≠ 0 := by linarith
          simp only [hm, h1, h3]
          rw [mul_div_cancel₀ _ h', add_sub_cancel]
          field_simp
        rw [hz, ← mul_assoc, ← Complex.ofReal_mul, h2, Complex.ofReal_one, one_mul]
  rw [← himg]
  exact hc.image _ (by fun_prop)

/-- An embedded closed disc fills its boundary curve. -/
theorem cell_eq {Ψ : ℂ → ℂ} (hc : ContinuousOn Ψ (closedBall 0 1)) (hi : InjOn Ψ (closedBall 0 1)) :
    Ψ '' ball 0 1 = jordanIn (Ψ '' sphere 0 1) := by
  have hJ : IsJordanCurve (Ψ '' sphere 0 1) :=
    ⟨Ψ, hc.mono sphere_subset_closedBall, hi.mono sphere_subset_closedBall, rfl⟩
  have hVo : IsOpen (Ψ '' ball 0 1) :=
    IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  have hd : Disjoint (Ψ '' ball 0 1) (Ψ '' sphere 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rw [hi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e] at hw
    simp at hz hw; linarith
  have hK : IsCompact (Ψ '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hKe : Ψ '' closedBall 0 1 = Ψ '' ball 0 1 ∪ Ψ '' sphere 0 1 := by rw [← image_union, ball_union_sphere]
  have hVp : IsPreconnected (Ψ '' ball 0 1) :=
    (convex_ball _ _).isPreconnected.image _ (hc.mono ball_subset_closedBall)
  have hVn : (Ψ '' ball 0 1).Nonempty := ⟨_, 0, by simp, rfl⟩
  -- a connected set which misses the curve and meets the cell lies in the cell
  have key : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (Ψ '' sphere 0 1) → (S ∩ Ψ '' ball 0 1).Nonempty →
      S ⊆ Ψ '' ball 0 1 := by
    intro S hS hSd hSn
    refine hS.subset_left_of_subset_union hVo hK.isClosed.isOpen_compl
      (disjoint_left.2 fun x hx h => h (by rw [hKe]; exact Or.inl hx)) (fun x hx => ?_) hSn
    by_cases h : x ∈ Ψ '' closedBall 0 1
    · rw [hKe] at h
      exact Or.inl (h.resolve_right (disjoint_left.1 hSd hx))
    · exact Or.inr h
  obtain ⟨hIo, hIp, hIb, hIn, hOo, hOp, hOb, -, -⟩ := JordanSides hJ
  rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hVp hd with h | h
  · refine h.antisymm (key _ hIp (disjoint_left.2 fun x hx => hx.1) ?_)
    obtain ⟨x, hx⟩ := hVn; exact ⟨x, h hx, hx⟩
  · refine absurd ((hK.isBounded.subset ?_).subset (key _ hOp (disjoint_left.2 fun x hx => hx.1) ?_)) hOb
    · rw [hKe]; exact subset_union_left
    · obtain ⟨x, hx⟩ := hVn; exact ⟨x, h hx, hx⟩

theorem cell_compl {Ψ : ℂ → ℂ} (hc : ContinuousOn Ψ (closedBall 0 1)) (hi : InjOn Ψ (closedBall 0 1)) :
    IsPreconnected (Ψ '' closedBall 0 1)ᶜ ∧ frontier (Ψ '' closedBall 0 1) = Ψ '' sphere 0 1 := by
  have hJ : IsJordanCurve (Ψ '' sphere 0 1) :=
    ⟨Ψ, hc.mono sphere_subset_closedBall, hi.mono sphere_subset_closedBall, rfl⟩
  have h : (Ψ '' closedBall 0 1)ᶜ = jordanOut (Ψ '' sphere 0 1) := by
    rw [← ball_union_sphere, image_union, cell_eq hc hi, compl_union]
    ext x
    have := compl_eq_jordanIn_union_jordanOut (Γ := Ψ '' sphere 0 1)
    constructor
    · rintro ⟨h1, h2⟩
      rw [this] at h2; exact h2.resolve_left h1
    · intro hx
      exact ⟨fun h' => hx.2 h'.2, hx.1⟩
  refine ⟨h ▸ isPreconnected_jordanOut hJ, ?_⟩
  rw [← frontier_compl, h, frontier_jordanOut hJ]

end CriticalFK.P615
