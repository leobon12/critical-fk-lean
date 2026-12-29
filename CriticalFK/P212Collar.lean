import IGBlueprint.Lib.N11_4RbaTop

/-! P212: a connected set in a thin collar of the disk which avoids small sets joining the circle to the inner disk is
small. The topology is Janiszewski's theorem. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
namespace CriticalFK.P212

/-- The connected set `B(0,ρ) ∪ A ∪ {|z| ≥ 1} ∪ {∞}` for a connected `A` from the inner disk to the circle; it is
off the compact set `C`. -/
theorem way {ρ : ℝ} (hρ : 0 < ρ) {A C : Set ℂ} (hA : IsPreconnected A)
    (hA1 : (A ∩ ball 0 ρ).Nonempty) (hA2 : (A ∩ sphere 0 1).Nonempty) (hC : C ⊆ closedBall 0 1)
    (hCA : Disjoint A C) (hCρ : Disjoint (ball (0 : ℂ) ρ) C) :
    ∃ P : Set Sph, IsPreconnected P ∧ Disjoint P (pt '' C) ∧ pt 0 ∈ P ∧ pole ∈ P := by
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  obtain ⟨w, hwA, hwρ⟩ := hA1
  obtain ⟨u, huA, hu⟩ := hA2
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  -- the ray from `u`
  let R : Set ℂ := (fun s : ℝ => (s : ℂ) * u) '' Ici 1
  have hRn : ∀ z ∈ R, 1 ≤ ‖z‖ := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 : (1 : ℝ) ≤ s := hs
    show 1 ≤ ‖(s : ℂ) * u‖
    rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact h1
  have hRc : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  have huR : u ∈ R := ⟨1, self_mem_Ici, by simp⟩
  have hS : IsPreconnected ((ball (0 : ℂ) ρ ∪ A) ∪ R) :=
    ((convex_ball (0 : ℂ) ρ).isPreconnected.union w hwρ hwA hA).union u (Or.inr huA) huR hRc
  have hinf : pole ∈ closure (pt '' R) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have h1 : Tendsto (fun s : ℝ => pt ((s : ℂ) * u)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_id.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
      show s = ‖(s : ℂ) * u‖
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    obtain ⟨s, h2, h3⟩ := ((h1.eventually hU).and (eventually_ge_atTop 1)).exists
    exact ⟨_, h2, _, ⟨s, h3, rfl⟩, rfl⟩
  refine ⟨insert pole (pt '' ((ball (0 : ℂ) ρ ∪ A) ∪ R)), ?_, ?_, Or.inr ⟨0, Or.inl (Or.inl (mem_ball_self hρ)), rfl⟩,
    Or.inl rfl⟩
  · refine (hS.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact closure_mono (image_mono subset_union_right) hinf
  · rw [disjoint_left]
    rintro z (rfl | ⟨v, hv, rfl⟩) ⟨v', hv', e⟩
    · exact OnePoint.coe_ne_infty _ e
    · rw [OnePoint.coe_injective e] at hv'
      rcases hv with (hv | hv) | hv
      · exact disjoint_left.1 hCρ hv hv'
      · exact disjoint_left.1 hCA hv hv'
      · obtain ⟨s, hs, rfl⟩ := hv
        have hs1 : (1 : ℝ) ≤ s := hs
        have h1 : ‖(s : ℂ) * u‖ ≤ 1 := mem_closedBall_zero_iff.1 (hC hv')
        rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
        have : s = 1 := le_antisymm h1 hs1
        subst this
        refine disjoint_left.1 hCA huA ?_
        simpa using hv'

theorem quad_anti {A a b t u : ℝ} (ha : 0 < a) (h : t ≤ u) (hu : b + u * a ≤ 0) :
    A + 2 * u * b + u ^ 2 * a ≤ A + 2 * t * b + t ^ 2 * a := by
  have h1 : b + t * a ≤ 0 := by nlinarith
  have h2 : 0 ≤ (u - t) * (-(b + t * a) + -(b + u * a)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem quad_mono {A a b t u : ℝ} (ha : 0 < a) (h : t ≤ u) (ht : 0 ≤ b + t * a) :
    A + 2 * t * b + t ^ 2 * a ≤ A + 2 * u * b + u ^ 2 * a := by
  have h1 : 0 ≤ b + u * a := by nlinarith
  have h2 : 0 ≤ (u - t) * ((b + t * a) + (b + u * a)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The points of the line through `p` and `q` in the closed annulus are joined to `p` or `q` in it. -/
theorem line_part {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hρη : 1 - ρ ^ 2 < η ^ 2) {p q : ℂ}
    (hp : ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1) (hq : ρ ≤ ‖q‖ ∧ ‖q‖ ≤ 1) (hpq : η ≤ dist p q) {s : ℝ}
    (h1 : ρ ≤ ‖p + s * (q - p)‖) (h2 : ‖p + s * (q - p)‖ ≤ 1) :
    ∃ e ∈ ({0, 1} : Set ℝ), ∀ t ∈ uIcc e s, ρ ≤ ‖p + t * (q - p)‖ ∧ ‖p + t * (q - p)‖ ≤ 1 := by
  -- the square of the norm along the line is a convex quadratic function
  set b : ℝ := p.re * (q - p).re + p.im * (q - p).im with hb
  set a : ℝ := ‖q - p‖ ^ 2 with ha
  have hf : ∀ t : ℝ, ‖p + t * (q - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * b + t ^ 2 * a := by
    intro t
    rw [ha, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hb]
    ring
  have ha1 : η ^ 2 ≤ a := by
    rw [ha, ← dist_eq_norm, dist_comm]; exact pow_le_pow_left₀ hη.le hpq 2
  have hfq := hf 1
  rw [show p + (1 : ℝ) * (q - p) = q by push_cast; ring] at hfq
  have sq : ∀ {v : ℂ}, ρ ≤ ‖v‖ ∧ ‖v‖ ≤ 1 → ρ ^ 2 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 1 := fun {v} hv =>
    ⟨pow_le_pow_left₀ hρ.le hv.1 2, by have := norm_nonneg v; nlinarith [hv.2]⟩
  have back : ∀ t : ℝ, ρ ^ 2 ≤ ‖p + t * (q - p)‖ ^ 2 → ‖p + t * (q - p)‖ ^ 2 ≤ 1 →
      ρ ≤ ‖p + t * (q - p)‖ ∧ ‖p + t * (q - p)‖ ≤ 1 := fun t k1 k2 =>
    ⟨le_of_sq_le_sq k1 (norm_nonneg _), by
      have := norm_nonneg (p + t * (q - p)); nlinarith⟩
  have hP := sq hp
  have hQ := sq hq
  have hS := sq ⟨h1, h2⟩
  have hb0 : b < 0 := by nlinarith
  have hb1 : 0 < b + a := by nlinarith
  rw [hf s] at hS
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have h0 := hf 0
  have h1' := hf 1
  have e0 : p + (0 : ℝ) * (q - p) = p := by push_cast; ring
  have e1 : p + (1 : ℝ) * (q - p) = q := by push_cast; ring
  rw [e0] at h0
  rw [e1] at h1'
  rw [h0] at hP
  rw [h1'] at hQ
  -- the minimum is at `-b/a`, in the open unit interval
  by_cases hs : b + s * a ≤ 0
  · refine ⟨0, by simp, fun t ht => back t ?_ ?_⟩ <;> rw [hf t]
    · rcases le_total 0 s with h | h
      · rw [uIcc_of_le h] at ht; exact hS.1.trans (quad_anti ha0 ht.2 hs)
      · rw [uIcc_of_ge h] at ht; exact hP.1.trans (quad_anti ha0 ht.2 (by linarith))
    · rcases le_total 0 s with h | h
      · rw [uIcc_of_le h] at ht; exact (quad_anti ha0 ht.1 (by nlinarith [ht.2])).trans hP.2
      · rw [uIcc_of_ge h] at ht; exact (quad_anti ha0 ht.1 (by nlinarith [ht.2])).trans hS.2
  · have hs' : 0 < b + s * a := not_le.1 hs
    refine ⟨1, by simp, fun t ht => back t ?_ ?_⟩ <;> rw [hf t]
    · rcases le_total 1 s with h | h
      · rw [uIcc_of_le h] at ht; exact hQ.1.trans (quad_mono ha0 ht.1 (by linarith))
      · rw [uIcc_of_ge h] at ht; exact hS.1.trans (quad_mono ha0 ht.1 hs'.le)
    · rcases le_total 1 s with h | h
      · rw [uIcc_of_le h] at ht; exact (quad_mono ha0 ht.2 (by nlinarith [ht.1])).trans hS.2
      · rw [uIcc_of_ge h] at ht; exact (quad_mono ha0 ht.2 (by nlinarith [ht.1])).trans hQ.2

/-- **A connected compact set in the collar does not join the two sides.** `Γ` contains `p` and `q`; the sets `A₁`,
`A₂` go from the inner disk to the circle on different sides of the line through `p` and `q`. -/
theorem no_pass {ρ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hρη : 1 - ρ ^ 2 < η ^ 2) {p q : ℂ}
    (hpq : η ≤ dist p q) {Γ : Set ℂ} (hΓ : IsCompact Γ) (hΓc : IsPreconnected Γ) (hpΓ : p ∈ Γ) (hqΓ : q ∈ Γ)
    (hΓD : ∀ z ∈ Γ, ρ ≤ ‖z‖ ∧ ‖z‖ < 1) {l : ℂ → ℝ} (hl : Continuous l)
    (hline : ∀ z, l z = 0 → ∃ s : ℝ, z = p + s * (q - p)) (hline' : ∀ s : ℝ, l (p + s * (q - p)) = 0)
    {A₁ A₂ : Set ℂ} (h1 : IsPreconnected A₁) (h2 : IsPreconnected A₂)
    (h1i : (A₁ ∩ ball 0 ρ).Nonempty) (h2i : (A₂ ∩ ball 0 ρ).Nonempty)
    (h1o : (A₁ ∩ sphere 0 1).Nonempty) (h2o : (A₂ ∩ sphere 0 1).Nonempty)
    (h1l : ∀ z ∈ A₁, 0 < l z) (h2l : ∀ z ∈ A₂, l z < 0) (h1Γ : Disjoint A₁ Γ) (h2Γ : Disjoint A₂ Γ) : False := by
  let R : Set ℂ := {z | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hR : IsCompact R := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  let B₁ := Γ ∪ (R ∩ {z | l z ≤ 0})
  let B₂ := Γ ∪ (R ∩ {z | 0 ≤ l z})
  have hB₁ : IsCompact B₁ := hΓ.union (hR.inter_right (isClosed_le hl continuous_const))
  have hB₂ : IsCompact B₂ := hΓ.union (hR.inter_right (isClosed_le continuous_const hl))
  have hΓR : Γ ⊆ R := fun z hz => ⟨(hΓD z hz).1, (hΓD z hz).2.le⟩
  have hsub₁ : B₁ ⊆ R := union_subset hΓR inter_subset_left
  have hsub₂ : B₂ ⊆ R := union_subset hΓR inter_subset_left
  have hRb : R ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hRρ : ∀ {B : Set ℂ}, B ⊆ R → Disjoint (ball (0 : ℂ) ρ) B := fun hB =>
    disjoint_left.2 fun z hz hz' => absurd (mem_ball_zero_iff.1 hz) (not_lt.2 (hB hz').1)
  obtain ⟨P₁, a1, a2, a3, a4⟩ := way hρ h1 h1i h1o (hsub₁.trans hRb)
    (disjoint_union_right.2 ⟨h1Γ, disjoint_left.2 fun z hz hz' => absurd (h1l z hz) (not_lt.2 hz'.2)⟩) (hRρ hsub₁)
  obtain ⟨P₂, b1, b2, b3, b4⟩ := way hρ h2 h2i h2o (hsub₂.trans hRb)
    (disjoint_union_right.2 ⟨h2Γ, disjoint_left.2 fun z hz hz' => absurd (h2l z hz) (not_lt.2 hz'.2)⟩) (hRρ hsub₂)
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  -- the common part is connected
  have hcap : IsPreconnected (B₁ ∩ B₂) := by
    refine isPreconnected_of_forall p fun z hz => ?_
    by_cases hzΓ : z ∈ Γ
    · exact ⟨Γ, fun v hv => ⟨Or.inl hv, Or.inl hv⟩, hpΓ, hzΓ, hΓc⟩
    have hz1 : z ∈ R ∩ {z | l z ≤ 0} := hz.1.resolve_left hzΓ
    have hz2 : z ∈ R ∩ {z | 0 ≤ l z} := hz.2.resolve_left hzΓ
    obtain ⟨s, rfl⟩ := hline z (le_antisymm hz1.2 hz2.2)
    obtain ⟨e, he, hs⟩ := line_part hρ hη hρη (hΓR hpΓ) (hΓR hqΓ) hpq hz1.1.1 hz1.1.2
    have hcont : Continuous fun t : ℝ => p + t * (q - p) := by fun_prop
    have heΓ : p + (e : ℂ) * (q - p) ∈ Γ := by
      rcases he with rfl | he
      · simpa using hpΓ
      · rw [mem_singleton_iff.1 he]; simpa using hqΓ
    refine ⟨Γ ∪ (fun t : ℝ => p + t * (q - p)) '' uIcc e s, ?_, Or.inl hpΓ, Or.inr ⟨s, right_mem_uIcc, rfl⟩,
      hΓc.union _ heΓ ⟨e, left_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ hcont.continuousOn)⟩
    rintro v (hv | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl hv, Or.inl hv⟩
    · exact ⟨Or.inr ⟨hs t ht, (hline' t).le⟩, Or.inr ⟨hs t ht, (hline' t).ge⟩⟩
  have hcap' : IsPreconnected (pt '' B₁ ∩ pt '' B₂) := by
    have hj : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
    rw [← image_inter hj]; exact hcap.image _ hc.continuousOn
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join (hB₁.image hc).isClosed (hB₂.image hc).isClosed hcap'
    a1 b1 a2 b2 a3 a4 b3 b4
  -- the union is the closed annulus, which separates
  have hU : ∀ z ∈ R, pt z ∈ pt '' B₁ ∪ pt '' B₂ := fun z hz => by
    rcases le_total (l z) 0 with h | h
    · exact Or.inl ⟨z, Or.inr ⟨hz, h⟩, rfl⟩
    · exact Or.inr ⟨z, Or.inr ⟨hz, h⟩, rfl⟩
  have ho1 : IsOpen (pt '' ball (0 : ℂ) 1) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hcl : IsClosed (pt '' closedBall (0 : ℂ) ρ) := ((isCompact_closedBall _ _).image hc).isClosed
  have hE : E ⊆ pt '' ball (0 : ℂ) 1 ∪ (pt '' closedBall (0 : ℂ) ρ)ᶜ := by
    intro z hz
    by_cases h : z ∈ pt '' closedBall (0 : ℂ) ρ
    · exact Or.inl (image_mono (closedBall_subset_ball hρ1) h)
    · exact Or.inr h
  obtain ⟨z, hz, ⟨w, hw, rfl⟩, hz2⟩ := e1 _ _ ho1 hcl.isOpen_compl hE ⟨_, e2, 0, mem_ball_self one_pos, rfl⟩
    ⟨_, e3, by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e⟩
  refine disjoint_left.1 e4 hz (hU w ⟨?_, (mem_ball_zero_iff.1 hw).le⟩)
  by_contra h
  exact hz2 ⟨w, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩

end CriticalFK.P212
