import CriticalFK.P226Literature
import IGBlueprint.Lib.N72_4FinPrbTop
import IGBlueprint.Lib.N72_9FinArcCor

/-!
# P226: the direction of a contact

`cross_path`: in the closed half-plane a compact connected set between two real points meets every path from a real point
between them to the pole. `no_turn`: two simple chords which run together from one real contact to the next one, and whose
futures come together again in the common window, leave the second contact in the same direction. This is the use of the
end marker on p. 102 of the paper; it needs no direction tag for the later contacts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib

theorem cross_path {J K : Set Sph} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJh : J ⊆ closure half) (hJp : pole ∉ J)
    {xb y xa : ℝ} (hb : xb < y) (ha : y < xa) (mb : realPt xb ∈ J) (ma : realPt xa ∈ J)
    (hK : JoinedIn K (realPt y) pole) (hKh : K ⊆ closure half) : (K ∩ J).Nonempty := by
  obtain ⟨γ, hγ⟩ := hK
  -- the first time at the pole
  have hc : IsCompact {t : unitInterval | γ t = pole} := (isClosed_eq γ.continuous continuous_const).isCompact
  obtain ⟨T, hT, hmin⟩ := hc.exists_isLeast ⟨1, γ.target⟩
  have hT' : γ T = pole := hT
  have h0 : (0 : unitInterval) < T := by
    refine lt_of_le_of_ne unitInterval.nonneg' fun h => ?_
    rw [← h, γ.source] at hT'
    exact OnePoint.coe_ne_infty _ hT'
  -- the compact set lies in a ball
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, pt z ∈ J → ‖z - y‖ < R := by
    have h1 : IsCompact {z : ℂ | pt z ∈ J} := by
      refine OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 ?_
      have h : ((↑) : ℂ → Sph) '' {z : ℂ | pt z ∈ J} = J := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hw
          induction w using OnePoint.rec with
          | infty => exact (hJp hw).elim
          | coe z => exact ⟨z, hw, rfl⟩
      rw [h]; exact hJ
    obtain ⟨R, hR⟩ := (h1.image (f := fun z : ℂ => ‖z - y‖) (by fun_prop)).bddAbove
    exact ⟨R + 1, fun z hz => (hR (mem_image_of_mem _ hz)).trans_lt (lt_add_one _)⟩
  -- a far point just before
  have h2 : ∀ᶠ t in 𝓝 T, γ t ∈ (pt '' closedBall (y : ℂ) R)ᶜ := by
    refine γ.continuous.continuousAt.eventually_mem (IsOpen.mem_nhds ?_ ?_)
    · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    · rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z (hz.trans hT')
  have h3 : (𝓝[<] T).NeBot := by
    have h4 : (Ico 0 T).Nonempty := ⟨0, le_rfl, h0⟩
    exact nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  obtain ⟨s, hs, hsT⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] T, _).exists
  have hsT' : s < T := hsT
  have hne : ∀ u ∈ Icc 0 s, γ u ≠ pole := fun u hu h => absurd (hmin h) (not_le.2 (hu.2.trans_lt hsT'))
  obtain ⟨β, hβ⟩ := OnePoint.ne_infty_iff_exists.1 (hne s ⟨unitInterval.nonneg', le_rfl⟩)
  have hfar : R < ‖β - y‖ := by
    by_contra h
    exact hs ⟨β, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h, hβ⟩
  obtain ⟨w, ⟨u, hu, rfl⟩, hw'⟩ := N72_4Fin.Prb.cross_sph hJ hJc hJh hJp hb ha mb ma (K := γ '' Icc 0 s) (β := β)
    (isPreconnected_Icc.image _ γ.continuous.continuousOn) (by rintro _ ⟨u, -, rfl⟩; exact hKh (hγ u))
    (by rintro ⟨u, hu, h⟩; exact hne u hu h) ⟨0, ⟨le_rfl, unitInterval.nonneg'⟩, γ.source⟩
    ⟨s, ⟨unitInterval.nonneg', le_rfl⟩, hβ.symm⟩ fun z hz => (hR z hz).trans hfar
  exact ⟨γ u, hγ u, hw'⟩

/-- A stretch of a curve joins its ends. -/
theorem joined_run (A : Curve) {a b : ℝ} (hab : a ≤ b) : JoinedIn (A.run '' Icc a b) (A.run a) (A.run b) :=
  ((convex_Icc a b).isPathConnected ⟨a, le_rfl, hab⟩ |>.image' (N17_2Window.continuous_run A).continuousOn).joinedIn _
    (mem_image_of_mem _ ⟨le_rfl, hab⟩) _ (mem_image_of_mem _ ⟨hab, le_rfl⟩)

/-- The half circle around the real point `a`. -/
def arcPt (a r θ : ℝ) : Sph := pt (a + r * Complex.exp (θ * Complex.I))

theorem continuous_arcPt (a r : ℝ) : Continuous (arcPt a r) := OnePoint.continuous_coe.comp (by fun_prop)

theorem arcPt_dist (a r θ : ℝ) (hr : 0 < r) : ‖((a : ℂ) + r * Complex.exp (θ * Complex.I)) - a‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem arcPt_im (a r θ : ℝ) : ((a : ℂ) + r * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
  simp [Complex.exp_ofReal_mul_I_im]

theorem arcPt_zero (a r : ℝ) : arcPt a r 0 = realPt (a + r) := by simp [arcPt, realPt]

theorem arcPt_half {a r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 Real.pi) :
    (0 : ℝ) ≤ ((a : ℂ) + r * Complex.exp (θ * Complex.I)).im := by
  rw [arcPt_im]; exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc hθ)

/-- Every point of the closed half-plane on the circle is on the half circle. -/
theorem exists_arcPt {a r : ℝ} {z : ℂ} (hz : 0 ≤ z.im) (h : ‖z - a‖ = r) : ∃ θ ∈ Icc 0 Real.pi, pt z = arcPt a r θ := by
  refine ⟨(z - a).arg, ⟨Complex.arg_nonneg_iff.2 (by simpa using hz), Complex.arg_le_pi _⟩, ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I (z - a)
  rw [h] at this
  rw [arcPt, this, add_sub_cancel]

theorem im_nonneg_of {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 := N27_4Fin.closure_upper ▸ (OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image QuantumZipper.H ▸
    (show z ∈ pt ⁻¹' closure (pt '' QuantumZipper.H) from h))
  exact h1

/-- **The end marker excludes a turn at a contact.** -/
theorem no_turn {A B : Curve} (hA : A.Simple) (hB : B.Simple) (hAf : A.finish = pole) (hBf : B.finish = pole)
    (hAh : A.trace ⊆ closure half) (hBh : B.trace ⊆ closure half) {τ₁ τ t σ₁ σ v α₁ α β₁ β : ℝ} (h0 : 0 ≤ τ₁) (h1 : τ₁ < τ)
    (h2 : τ < t) (h3 : t ≤ 1) (k0 : 0 ≤ σ₁) (k1 : σ₁ < σ) (k2 : σ < v) (k3 : v ≤ 1) (a1 : A.run τ₁ = realPt α₁) (a2 : A.run τ = realPt α)
    (b1 : B.run σ₁ = realPt β₁) (b2 : B.run σ = realPt β) (hα : α₁ < α) (hβ : β < β₁) {Θ : SphereMap} {Z : Set Sph}
    (hΘ : ContinuousOn Θ Z) (hi : InjOn Θ Z) (hm : MapsTo Θ Z (closure half)) (hZ : A.run '' Icc τ₁ t ⊆ Z)
    (hco : Θ '' (A.run '' Icc τ₁ τ) = B.run '' Icc σ₁ σ) (he : Θ (A.run t) = B.run v) (hs : Θ (realPt α) = realPt β)
    (hnear : ∃ ρ > 0, (∀ z : ℂ, 0 ≤ z.im → ‖z - α‖ < ρ → pt z ∈ Z) ∧
      ∀ r ∈ Ioo α (α + ρ), ∃ r', Θ (realPt r) = realPt r' ∧ β < r') : False := by
  obtain ⟨ρ, hρ, n1, n2⟩ := hnear
  have ne : ∀ {X : Curve}, X.Simple → X.finish = pole → ∀ s, 0 ≤ s → s < 1 → X.run s ≠ pole := fun hX hf s h h' e =>
    h'.ne (hX ⟨h, h'.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hf.symm))
  have mem : ∀ {X : Curve} {s : ℝ}, 0 ≤ s → s ≤ 1 → X.run s ∈ X.trace := fun h h' => mem_image_of_mem _ ⟨h, h'⟩
  have hcA := N17_2Window.continuous_run A
  have hcB := N17_2Window.continuous_run B
  -- the points of `A` after `t` are far from `α`
  obtain ⟨r₀, hr₀, n3⟩ : ∃ r₀ > 0, ∀ z : ℂ, ‖z - α‖ < r₀ → pt z ∉ A.run '' Icc t 1 := by
    have h : pt ⁻¹' (A.run '' Icc t 1)ᶜ ∈ 𝓝 (α : ℂ) := by
      refine OnePoint.continuous_coe.continuousAt.preimage_mem_nhds
        ((isCompact_Icc.image hcA).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨u, hu, e⟩
      have : u = τ := hA ⟨(h0.trans h1.le).trans (h2.le.trans hu.1), hu.2⟩ ⟨h0.trans h1.le, h2.le.trans h3⟩ (e.trans a2.symm)
      linarith [hu.1]
    obtain ⟨r₀, hr, h'⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨r₀, hr, fun z hz => h' (by rwa [mem_ball, dist_eq_norm])⟩
  -- the images of the real points are near `β`
  obtain ⟨r₁, hr₁, n4⟩ : ∃ r₁ > 0, ∀ r ∈ Ioo α (α + r₁), r < α + ρ → ∀ r', Θ (realPt r) = realPt r' → r' < β₁ := by
    have hαZ : realPt α ∈ Z := n1 α (by simp) (by simpa using hρ)
    have hop : Θ (realPt α) ∈ pt '' {z : ℂ | z.re < β₁} := by rw [hs]; exact ⟨β, by simpa using hβ, rfl⟩
    have h4 := (hΘ _ hαZ).eventually_mem ((OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hop)
    rw [eventually_nhdsWithin_iff] at h4
    have h5 := (OnePoint.continuous_coe.continuousAt (x := (α : ℂ))).eventually h4
    obtain ⟨r₁, hr, h'⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨r₁, hr, fun r hr1 hr2 r' e => ?_⟩
    have h6 := h' (y := (r : ℂ)) (by rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg] <;> linarith [hr1.1, hr1.2])
      (n1 r (by simp) (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg] <;> linarith [hr1.1]))
    change Θ (realPt r) ∈ _ at h6
    rw [e] at h6
    obtain ⟨z, hz, e'⟩ := h6
    have : z = r' := OnePoint.coe_injective e'
    rw [this] at hz; simpa using hz
  -- the radius
  obtain ⟨r, hr, r1, r2, r3, r4⟩ : ∃ r > 0, r < ρ ∧ r < r₀ ∧ r < r₁ ∧ r < α - α₁ := by
    have : 0 < min (min ρ r₀) (min r₁ (α - α₁)) := lt_min (lt_min hρ hr₀) (lt_min hr₁ (by linarith))
    refine ⟨_, half_pos this, ?_⟩
    have := half_lt_self this
    simp only [lt_min_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have arcZ : ∀ θ ∈ Icc 0 Real.pi, arcPt α r θ ∈ Z := fun θ hθ => n1 _ (arcPt_half hr hθ) (by rw [arcPt_dist _ _ _ hr]; exact r1)
  have arcH : ∀ θ ∈ Icc 0 Real.pi, arcPt α r θ ∈ closure half := fun θ hθ => StrongMarkov.pt_mem_closure_half' (arcPt_half hr hθ)
  -- the last piece before `τ` meets the circle
  set c := A.run '' Icc τ₁ τ with hc
  have hcc : IsCompact c := isCompact_Icc.image hcA
  have hch : c ⊆ closure half := by
    rintro _ ⟨s, hs, rfl⟩; exact hAh (mem (h0.trans hs.1) (hs.2.trans (h2.le.trans h3)))
  have hcp : pole ∉ c := by rintro ⟨s, hs, e⟩; exact ne hA hAf s (h0.trans hs.1) (hs.2.trans_lt (h2.trans_le h3)) e
  have hmeet : ∃ θ ∈ Icc 0 Real.pi, arcPt α r θ ∈ c := by
    have hv : ContinuousOn (fun s => ‖value (A.run s) - α‖) (Icc τ₁ τ) := by
      refine ContinuousOn.norm (ContinuousOn.sub (fun s hs => ?_) continuousOn_const)
      have h5 : ContinuousAt value (A.run s) := by
        have := ne hA hAf s (h0.trans hs.1) (hs.2.trans_lt (h2.trans_le h3))
        rw [← N17_2Chart.pt_value this]; exact N59_2Fin.continuousAt_value
      exact (h5.comp hcA.continuousAt).continuousWithinAt
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' h1.le hv (show r ∈ Icc _ _ by
      simp only [a1, a2]
      constructor
      · show ‖((α : ℝ) : ℂ) - α‖ ≤ r; simpa using hr.le
      · show r ≤ ‖((α₁ : ℝ) : ℂ) - α‖
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
    have hsp : pt (value (A.run s)) = A.run s := N17_2Chart.pt_value (ne hA hAf s (h0.trans hs.1) (hs.2.trans_lt (h2.trans_le h3)))
    obtain ⟨θ, hθ, e'⟩ := exists_arcPt (z := value (A.run s)) (im_nonneg_of (by rw [hsp]; exact hch (mem_image_of_mem _ hs))) e
    exact ⟨θ, hθ, e' ▸ hsp.symm ▸ mem_image_of_mem _ hs⟩
  obtain ⟨θ₀, ⟨hθ₀, u₀, hu₀, e₀⟩, hmin⟩ := (isCompact_Icc.inter_right (hcc.isClosed.preimage (continuous_arcPt α r))).exists_isLeast hmeet
  have offα : ∀ θ, arcPt α r θ ≠ realPt α := fun θ e => by
    have h5 := arcPt_dist α r θ hr
    rw [OnePoint.coe_injective e] at h5
    simp at h5; exact hr.ne h5
  have hu₀τ : u₀ < τ := lt_of_le_of_ne hu₀.2 fun e => offα θ₀ (by rw [← e₀, e, a2])
  -- the future of `A` meets the circle before
  have hJ1 : IsPreconnected (A.run '' Icc τ₁ u₀ ∪ arcPt α r '' Icc 0 θ₀) :=
    IsPreconnected.union (A.run u₀) (mem_image_of_mem _ ⟨hu₀.1, le_rfl⟩) (e₀ ▸ mem_image_of_mem _ ⟨hθ₀.1, le_rfl⟩)
      (isPreconnected_Icc.image _ hcA.continuousOn) (isPreconnected_Icc.image _ (continuous_arcPt α r).continuousOn)
  have harc : ∀ θ ∈ Icc 0 θ₀, θ ∈ Icc 0 Real.pi := fun θ hθ => ⟨hθ.1, hθ.2.trans hθ₀.2⟩
  obtain ⟨w, ⟨ρ', hρ', rfl⟩, hw⟩ := cross_path (J := A.run '' Icc τ₁ u₀ ∪ arcPt α r '' Icc 0 θ₀) (K := A.run '' Icc τ 1)
    ((isCompact_Icc.image hcA).union (isCompact_Icc.image (continuous_arcPt α r))) hJ1
    (union_subset ((image_mono (Icc_subset_Icc_right hu₀.2)).trans hch) (by rintro _ ⟨θ, hθ, rfl⟩; exact arcH θ (harc θ hθ)))
    (by
      rintro (h | ⟨θ, -, h⟩)
      · exact hcp (image_mono (Icc_subset_Icc_right hu₀.2) h)
      · exact OnePoint.coe_ne_infty _ h)
    hα (show α < α + r by linarith) (Or.inl ⟨τ₁, ⟨le_rfl, hu₀.1⟩, a1⟩) (Or.inr ⟨0, ⟨le_rfl, hθ₀.1⟩, arcPt_zero _ _⟩)
    (by have := joined_run A (h2.le.trans h3); rwa [a2, show A.run 1 = pole from hAf] at this)
    (by rintro _ ⟨s, hs, rfl⟩; exact hAh (mem ((h0.trans h1.le).trans hs.1) hs.2))
  have hρ0 : 0 ≤ ρ' := (h0.trans h1.le).trans hρ'.1
  have inj : ∀ s ∈ Icc τ₁ τ, A.run s = A.run ρ' → s = ρ' := fun s hs e =>
    hA ⟨h0.trans hs.1, hs.2.trans (h2.le.trans h3)⟩ ⟨hρ0, hρ'.2⟩ e
  obtain ⟨θ₁, hθ₁, e₁⟩ : ∃ θ₁ ∈ Icc 0 θ₀, arcPt α r θ₁ = A.run ρ' := by
    rcases hw with ⟨s, hs, e⟩ | ⟨θ, hθ, e⟩
    · have := inj s ⟨hs.1, hs.2.trans hu₀.2⟩ e
      linarith [hs.2, hρ'.1]
    · exact ⟨θ, hθ, e⟩
  have hτρ : τ < ρ' := lt_of_le_of_ne hρ'.1 fun e => offα θ₁ (by rw [e₁, ← e, a2])
  have hθ₁₀ : θ₁ < θ₀ := lt_of_le_of_ne hθ₁.2 fun e => by
    have := inj u₀ hu₀ (by rw [e₀, ← e₁, e]); linarith
  have hρt : ρ' < t := by
    by_contra h
    refine n3 _ (by rw [arcPt_dist α r θ₁ hr]; exact r2) ?_
    change arcPt α r θ₁ ∈ _
    rw [e₁]; exact mem_image_of_mem _ ⟨not_lt.1 h, hρ'.2⟩
  have harc1 : ∀ θ ∈ Icc 0 θ₁, θ ∈ Icc 0 Real.pi := fun θ hθ => harc θ ⟨hθ.1, hθ.2.trans hθ₁.2⟩
  -- the path in the second half-plane
  obtain ⟨y, ey, hy⟩ := n2 (α + r) ⟨by linarith, by linarith⟩
  have hy' : y < β₁ := n4 (α + r) ⟨by linarith, by linarith⟩ (by linarith) y ey
  have hsub1 : arcPt α r '' Icc 0 θ₁ ⊆ Z := by rintro _ ⟨θ, hθ, rfl⟩; exact arcZ θ (harc1 θ hθ)
  have hsub2 : A.run '' Icc ρ' t ⊆ Z := (image_mono (Icc_subset_Icc_left (h1.le.trans hτρ.le))).trans hZ
  have hcZ : c ⊆ Z := (image_mono (Icc_subset_Icc_right h2.le)).trans hZ
  set K : Set Sph := Θ '' (arcPt α r '' Icc 0 θ₁) ∪ Θ '' (A.run '' Icc ρ' t) ∪ B.run '' Icc v 1 with hK
  have j1 : JoinedIn K (realPt y) (Θ (A.run ρ')) := by
    have h5 := ((convex_Icc 0 θ₁).isPathConnected ⟨0, le_rfl, hθ₁.1⟩ |>.image' (hΘ.comp (continuous_arcPt α r).continuousOn fun θ hθ => arcZ θ (harc1 θ hθ))).joinedIn _
      (mem_image_of_mem _ ⟨le_rfl, hθ₁.1⟩) _ (mem_image_of_mem _ ⟨hθ₁.1, le_rfl⟩)
    rw [Function.comp_apply, Function.comp_apply, arcPt_zero, ey, e₁, image_comp] at h5
    exact h5.mono fun z hz => Or.inl (Or.inl hz)
  have j2 : JoinedIn K (Θ (A.run ρ')) (B.run v) := by
    have h5 := ((convex_Icc ρ' t).isPathConnected ⟨t, hρt.le, le_rfl⟩ |>.image' (hΘ.comp hcA.continuousOn fun s hs => hsub2 (mem_image_of_mem _ hs))).joinedIn _
      (mem_image_of_mem _ ⟨le_rfl, hρt.le⟩) _ (mem_image_of_mem _ ⟨hρt.le, le_rfl⟩)
    rw [Function.comp_apply, Function.comp_apply, he, image_comp] at h5
    exact h5.mono fun z hz => Or.inl (Or.inr hz)
  have j3 : JoinedIn K (B.run v) pole := by
    have h5 := joined_run B k3
    rw [show B.run 1 = pole from hBf] at h5
    exact h5.mono fun z hz => Or.inr hz
  have hσ0 : 0 ≤ σ := k0.trans k1.le
  obtain ⟨w, hwK, s, hs, rfl⟩ := cross_path (J := B.run '' Icc σ₁ σ) (isCompact_Icc.image hcB) (isPreconnected_Icc.image _ hcB.continuousOn)
    (by rintro _ ⟨s, hs, rfl⟩; exact hBh (mem (k0.trans hs.1) (hs.2.trans (k2.le.trans k3))))
    (by rintro ⟨s, hs, e⟩; exact ne hB hBf s (k0.trans hs.1) (hs.2.trans_lt (k2.trans_le k3)) e)
    hy hy' ⟨σ, ⟨k1.le, le_rfl⟩, b2⟩ ⟨σ₁, ⟨le_rfl, k1.le⟩, b1⟩ ((j1.trans j2).trans j3) (by
      rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨s, hs, rfl⟩)
      · exact hm (hsub1 hz)
      · exact hm (hsub2 hz)
      · exact hBh (mem ((hσ0.trans k2.le).trans hs.1) hs.2))
  obtain ⟨z, hz, ez⟩ : B.run s ∈ Θ '' c := hco ▸ mem_image_of_mem _ hs
  rcases hwK with (⟨z', ⟨θ, hθ, rfl⟩, e⟩ | ⟨z', ⟨s', hs', rfl⟩, e⟩) | ⟨s', hs', e⟩
  · have := hi (arcZ θ (harc1 θ hθ)) (hcZ hz) (e.trans ez.symm)
    have := hmin ⟨harc1 θ hθ, show arcPt α r θ ∈ c from this ▸ hz⟩
    linarith [hθ.2]
  · have h5 := hi (hsub2 (mem_image_of_mem _ hs')) (hcZ hz) (e.trans ez.symm)
    obtain ⟨s'', hs'', rfl⟩ := hz
    have := hA ⟨h0.trans hs''.1, hs''.2.trans (h2.le.trans h3)⟩ ⟨hρ0.trans hs'.1, hs'.2.trans h3⟩ h5.symm
    linarith [hs''.2, hs'.1]
  · have := hB ⟨(hσ0.trans k2.le).trans hs'.1, hs'.2⟩ ⟨k0.trans hs.1, hs.2.trans (k2.le.trans k3)⟩ e
    linarith [hs'.1, hs.2]

end CriticalFK.P226
