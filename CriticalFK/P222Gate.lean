import IGBlueprint.Lib.N5_4DiskTube

/-! A short crosscut of the unit disk cuts off a small gate, and a path which
joins two boundary neighborhoods crosses a chord which separates them. -/
noncomputable section
open Set Topology Metric
open scoped ComplexConjugate
open InteractingSLE.Foundations.ThetaCurve
namespace CriticalFK.P222

theorem inner_grow {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖y - z‖ ≤ ‖(y + s • (-z - y)) - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  have h2 : y.re ^ 2 + y.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm y; rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg y]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.neg_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.neg_im]
  nlinarith [mul_nonneg hs (sub_nonneg.2 h2), sq_nonneg (s * (-z.re - y.re)),
    sq_nonneg (s * (-z.im - y.im))]

theorem outside_preconnected {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (hδ : δ < 2) :
    IsPreconnected (closedBall (0 : ℂ) 1 \ ball z δ) := by
  have h0 : -z ∈ closedBall (0 : ℂ) 1 \ ball z δ := by
    refine ⟨by simp [hz], ?_⟩
    rw [mem_ball, dist_eq_norm, show -z - z = (-2 : ℝ) • z by
      rw [Complex.real_smul]; push_cast; ring, norm_smul, hz]
    norm_num; exact hδ.le
  have hstar : StarConvex ℝ (-z) (closedBall (0 : ℂ) 1 \ ball z δ) := by
    rw [starConvex_iff_forall_pos h0]
    intro y hy a b ha hb hab
    refine ⟨(convex_closedBall (0 : ℂ) 1) h0.1 hy.1 ha.le hb.le hab, ?_⟩
    have := inner_grow hz (by simpa using hy.1) ha.le
    have e : a • -z + b • y = y + a • (-z - y) := by
      rw [← eq_sub_iff_add_eq'] at hab; subst hab; module
    rw [e, mem_ball, dist_eq_norm, not_lt]
    have h2 := hy.2
    rw [mem_ball, dist_eq_norm, not_lt] at h2
    exact h2.trans this
  exact (hstar.isPathConnected h0).isConnected.isPreconnected

/-- **The gate of a short crosscut.** -/
theorem exists_gate {w : ℝ → ℂ} {a b z : ℂ} {δ : ℝ} (hw : IsArcFrom w a b)
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hin : arcInt w ⊆ ball 0 1) (hz : ‖z‖ = 1) (hδ : δ < 2) (hs : arc w ⊆ ball z δ) :
    ∃ E : Set ℂ, E ⊆ ball z δ ∧
      (∃ c ∈ sphere (0 : ℂ) 1, c ∈ ball z δ ∧ ∃ ρ > 0, ball c ρ ∩ closedBall 0 1 ⊆ E) ∧
      Disjoint E (arc w) ∧ ∀ S : Set ℂ, IsPreconnected S → S ⊆ closedBall 0 1 → Disjoint S (arc w) →
        (S ∩ E).Nonempty → S ⊆ E := by
  obtain ⟨F, hFc, hFi, hFb, hFs, hFw⟩ :=
    IGBlueprint.Lib.N5_4.exists_disk_straighten hw ha hb hw.ne hin
  let C := closedBall (0 : ℂ) 1
  have hFC : F '' C = C := by
    change F '' closedBall 0 1 = closedBall 0 1
    rw [← ball_union_sphere, image_union, hFb, hFs]
  -- one half, with sign σ
  let K : ℝ → Set ℂ := fun σ => F '' (C ∩ {x | σ * x.im ≤ 0})
  have hKc : ∀ σ, IsClosed (K σ) := fun σ =>
    (((isCompact_closedBall _ _).inter_right (isClosed_le
      (continuous_const.mul Complex.continuous_im) continuous_const)).image_of_continuousOn
        (hFc.mono inter_subset_left)).isClosed
  have hKK : ∀ σ : ℝ, σ ≠ 0 → K σ ∩ K (-σ) ⊆ arc w := by
    rintro σ hσ _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    have hxy := hFi hy.1 hx.1 he
    subst hxy
    have h1 : σ * y.im = 0 := le_antisymm hx.2 (by have : -σ * y.im ≤ 0 := hy.2; linarith)
    have h2 : y.im = 0 := (mul_eq_zero.1 h1).resolve_left hσ
    have hn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.1
    have hab := abs_le.1 ((Complex.abs_re_le_norm y).trans hn)
    have ht : (1 + y.re) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hab.1], by linarith [hab.2]⟩
    refine ⟨_, ht, ?_⟩
    rw [← hFw _ ht]
    congr 1
    apply Complex.ext
    · simp [IGBlueprint.Lib.N30_1Arc.u₀]; ring
    · simpa [IGBlueprint.Lib.N30_1Arc.u₀] using h2.symm
  have hcov : ∀ σ : ℝ, C ⊆ K σ ∪ K (-σ) := by
    intro σ x hx
    rw [← hFC] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases le_total (σ * y.im) 0 with h | h
    · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, by change -σ * y.im ≤ 0; linarith⟩, rfl⟩
  have hclop : ∀ σ : ℝ, σ ≠ 0 → ∀ S : Set ℂ, IsPreconnected S → S ⊆ C → Disjoint S (arc w) →
      (S ∩ (C \ K σ)).Nonempty → S ⊆ C \ K σ := by
    intro σ hσ S hS hSC hSw ⟨x, hxS, hx⟩ y hy
    refine ⟨hSC hy, fun hyK => ?_⟩
    have hdis := Set.disjoint_left.1 hSw
    obtain ⟨u, huS, hu1, hu2⟩ := hS (K σ)ᶜ (K (-σ))ᶜ (hKc σ).isOpen_compl (hKc (-σ)).isOpen_compl
      (fun u hu => by
        by_contra h
        simp only [mem_union, mem_compl_iff, not_or, not_not] at h
        exact hdis hu (hKK σ hσ h))
      ⟨x, hxS, hx.2⟩ ⟨y, hy, fun h => hdis hy (hKK σ hσ ⟨hyK, h⟩)⟩
    exact (hcov σ (hSC huS)).elim hu1 hu2
  have hT := outside_preconnected hz hδ
  have hTw : Disjoint (C \ ball z δ) (arc w) :=
    Set.disjoint_left.2 fun x hx hxw => hx.2 (hs hxw)
  have key : ∃ σ : ℝ, σ ^ 2 = 1 ∧ C \ ball z δ ⊆ K σ := by
    by_cases h : ((C \ ball z δ) ∩ (C \ K 1)).Nonempty
    · refine ⟨-1, by norm_num, fun x hx => ?_⟩
      exact (hcov 1 hx.1).resolve_left (hclop 1 one_ne_zero _ hT sdiff_subset hTw h hx).2
    · refine ⟨1, by norm_num, fun x hx => ?_⟩
      by_contra hn
      exact h ⟨x, hx, hx.1, hn⟩
  obtain ⟨σ, hσ, hTK⟩ := key
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hEb : C \ K σ ⊆ ball z δ := fun x hx => by
    by_contra h; exact hx.2 (hTK ⟨hx.1, h⟩)
  have hI : σ • Complex.I ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs, hσ, one_pow])
  have hc : F (σ • Complex.I) ∈ sphere (0 : ℂ) 1 := hFs ▸ mem_image_of_mem F hI
  have hcK : F (σ • Complex.I) ∉ K σ := by
    rintro ⟨y, hy, he⟩
    have := hFi hy.1 (sphere_subset_closedBall hI) he
    subst this
    have h : σ * (σ • Complex.I).im ≤ 0 := hy.2
    simp at h
    nlinarith
  refine ⟨C \ K σ, hEb, ⟨_, hc, hEb ⟨sphere_subset_closedBall hc, hcK⟩, ?_⟩, ?_,
    fun S h1 h2 h3 h4 => hclop σ hσ0 S h1 h2 h3 h4⟩
  · obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (hKc σ).isOpen_compl _ hcK
    exact ⟨ρ, hρ, fun x hx => ⟨hx.2, h hx.1⟩⟩
  · rw [Set.disjoint_left]
    rintro _ hx ⟨t, ht, rfl⟩
    refine hx.2 ⟨IGBlueprint.Lib.N30_1Arc.u₀ t, ⟨?_, ?_⟩, hFw t ht⟩
    · rw [mem_closedBall_zero_iff, IGBlueprint.Lib.N30_1Arc.u₀, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · change σ * (IGBlueprint.Lib.N30_1Arc.u₀ t).im ≤ 0
      simp [IGBlueprint.Lib.N30_1Arc.u₀]

end CriticalFK.P222
