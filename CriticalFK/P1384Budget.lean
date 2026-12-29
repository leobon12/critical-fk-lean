import CriticalFK.P1384Rings

/-! P1384: density budgets from the rings, and the rings of charts which converge to a Möbius map. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1384
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

theorem planar_rf (g : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) (r q : ℝ) :
    S16.mappedFamily g (S16.planarRing x r (q * r)) = rf g x r 1 q := by
  have h : S16.planarRing x r (q * r) = (fun γ : Curve ℂ => P541.ptC.comp γ) '' (RoundRing.mk x r 1 q).through := by
    have := P541.crossing_lift {z | r < dist z x ∧ dist z x < q * r} (Metric.sphere x r) (Metric.sphere x (q * r))
    refine Eq.trans this ?_
    unfold RoundRing.through RoundRing.domain
    simp only [one_mul]
    rfl
  rw [S16.mappedFamily, h, image_image]
  ext γ; constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, fun t => rfl⟩
  · rintro ⟨p, hp, he⟩; exact ⟨p, hp, ContinuousMap.ext fun t => (he t).symm⟩

theorem imageEL_rf (g : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) (r q : ℝ) :
    S16.imageEL g (S16.planarRing x r (q * r)) = extremalLength roundArea (rf g x r 1 q) := by
  rw [S16.imageEL, planar_rf]; exact P703.EL_metric _ _

theorem rf_scale (g : ST1.Sphere ≃ₜ ST1.Sphere) (x : ℂ) (r v : ℝ) {u : ℝ} (hu : 0 < u) :
    rf g x r u v = rf g x (u * r) 1 (v / u) := by
  have h : (RoundRing.mk x r u v).through = (RoundRing.mk x (u * r) 1 (v / u)).through := by
    unfold RoundRing.through RoundRing.domain
    have e : v / u * (u * r) = v * r := by field_simp
    simp only [one_mul, e]
  unfold rf; rw [h]

/-- The constant of the ring for charts which converge to a Möbius map. -/
def base (q : ℝ) : ℝ := ((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)

theorem base_pos (q : ℝ) (hq : 1 < q) : 0 < base q := by
  have h1 : 0 < (q - 1) / 3 := by linarith
  have h2 : 0 < (1 + 2 * q) / 3 := by linarith
  have := Real.pi_pos
  unfold base; positivity

theorem rings_of_tendsto {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {M : ST1.Sphere ≃ₜ ST1.Sphere} (hM : ST2.IsMobius M)
    (h : TendstoUniformly (fun n => f n) M atTop) : Rings base f := by
  intro χ hχ x r u v hr hu huv
  have h1 := P541.rings_of_tendsto (g := fun n => χ.trans (f n)) (P46.isMobius_trans M χ hM hχ) (h.comp χ) (x := x)
    (mul_pos hu hr) ((one_lt_div hu).2 huv)
  filter_upwards [h1] with n hn
  rw [imageEL_rf, ← rf_scale _ _ _ _ hu] at hn
  exact hn

theorem Rings.comp {c : ℝ → ℝ} {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} (h : Rings c f) {M : ST1.Sphere ≃ₜ ST1.Sphere}
    (hM : ST2.IsMobius M) : Rings c (fun j => M.trans (f j)) :=
  fun χ hχ => h (χ.trans M) (P46.isMobius_trans M χ hM hχ)

section
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Around every point a ring of ratio two, such that points inside and outside are at small distance. -/
theorem exists_cap (p : ST2.Sphere) {δ : ℝ} (hδ : 0 < δ) : ∃ (χ : ST2.Sphere ≃ₜ ST2.Sphere) (r : ℝ),
    ST2.IsMobius χ ∧ 0 < r ∧ χ.symm p ∉ pt '' Metric.closedBall (0 : ℂ) (2 * r) ∧
      ∀ y, χ.symm y ∉ pt '' Metric.ball (0 : ℂ) (1 * r) → dist y p < δ := by
  obtain ⟨N, hN, hp⟩ := P541.exists_mobius_pole p
  have ho : IsOpen (N ⁻¹' Metric.ball p δ) := Metric.isOpen_ball.preimage N.continuous
  have hk : IsCompact ((N ⁻¹' Metric.ball p δ)ᶜ) := ho.isClosed_compl.isCompact
  have hu : (N ⁻¹' Metric.ball p δ)ᶜ ⊆ ⋃ n : ℕ, (pt '' Metric.ball (0 : ℂ) (n + 1) : Set ST2.Sphere) := by
    intro y hy
    have hy' : y ≠ pole := by
      rintro rfl; exact hy (by rw [mem_preimage, hp]; exact Metric.mem_ball_self hδ)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖P30.val y‖
    exact mem_iUnion.2 ⟨n, P30.val y, by simp; linarith, P30.pt_val hy'⟩
  obtain ⟨n, hn⟩ := hk.elim_directed_cover _ (fun n => P30.isOpenEmbedding_pt.isOpenMap _ Metric.isOpen_ball) hu
    (directed_of_isDirected_le fun a b hab => image_mono (Metric.ball_subset_ball (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)))
  refine ⟨N, n + 1, hN, by positivity, ?_, fun y hy => ?_⟩
  · rw [← hp, N.symm_apply_apply]
    rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
  · by_contra hcon
    refine hy ?_
    rw [one_mul]
    exact hn (by rw [mem_compl_iff, mem_preimage, N.apply_symm_apply]; exact hcon)

/-- **The budgets from the rings.** -/
theorem budgets_of_rings {c : ℝ → ℝ} (hc : ∀ q, 1 < q → 0 < c q) {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere}
    (h : Rings c f) : S16.DensityBudgets f := by
  have hbud : ∀ {Γ : Set (Curve ST2.Sphere)} {e : ℝ}, 0 < e → ENNReal.ofReal e ≤ extremalLength roundArea Γ →
      S16.ELBudget Γ 1 (2 / ENNReal.ofReal e) := fun he h1 =>
    P541.budget_of_le (ENNReal.ofReal_pos.2 he) ENNReal.ofReal_ne_top h1
  have hE : ∀ {e : ℝ}, 0 < e → 0 < 2 / ENNReal.ofReal e ∧ 2 / ENNReal.ofReal e < ∞ := fun he =>
    ⟨ENNReal.div_pos two_ne_zero ENNReal.ofReal_ne_top, ENNReal.div_lt_top (by norm_num) (ENNReal.ofReal_pos.2 he).ne'⟩
  refine ⟨fun δ hδ => ?_, fun χ hχ K _ q hq => ?_⟩
  · choose χ r h1 h2 h3 h4 using fun p : ST2.Sphere => exists_cap p (half_pos hδ)
    obtain ⟨F, hF⟩ := (isCompact_univ : IsCompact (univ : Set ST2.Sphere)).elim_finite_subcover
      (fun p => (χ p).symm ⁻¹' (pt '' Metric.closedBall (0 : ℂ) (2 * r p))ᶜ)
      (fun p => (((isCompact_closedBall (0 : ℂ) (2 * r p)).image P30.isOpenEmbedding_pt.continuous).isClosed.isOpen_compl).preimage
        (χ p).symm.continuous)
      (fun p _ => mem_iUnion.2 ⟨p, h3 p⟩)
    have hne : F.Nonempty := by
      obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hF (mem_univ (pole : ST2.Sphere)))
      exact ⟨p, hp⟩
    have hc2 := hc 2 one_lt_two
    have he : 0 < c 2 / F.card := div_pos hc2 (by exact_mod_cast hne.card_pos)
    refine ⟨1, 2 / ENNReal.ofReal (c 2 / F.card), one_pos, (hE he).1, (hE he).2, ?_⟩
    have hev : ∀ᶠ n in atTop, ∀ p ∈ F, ENNReal.ofReal (c 2) ≤
        @extremalLength ST2.Sphere IGBlueprint.Lib.CurveBorel.sphMetric _ _ roundArea (rf ((χ p).trans (f n)) 0 (r p) 1 2) := by
      refine (Filter.eventually_all_finset F).2 fun p _ => ?_
      filter_upwards [h (χ p) (h1 p) 0 (r p) 1 2 (h2 p) one_pos one_lt_two] with n hn
      rw [div_one] at hn
      exact hn.trans (P703.EL_metric _ _).ge
    filter_upwards [hev] with n hn
    refine hbud he ((extremalLength_biUnion P30.exists_density_round F hne _ hc2 hn).trans ?_)
    refine P30.comparison' roundArea ?_
    rintro _ ⟨γ, ⟨s, t, hst⟩, rfl⟩
    obtain ⟨p, hp, hs⟩ := mem_iUnion₂.1 (hF (mem_univ (γ s)))
    have ht : (χ p).symm (γ t) ∈ pt '' Metric.ball (0 : ℂ) (1 * r p) := by
      by_contra hcon
      have a := h4 p _ hcon
      have b := h4 p (γ s) (fun ⟨w, hw, e⟩ => hs ⟨w, by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw; linarith [h2 p], e⟩)
      have := dist_triangle_right (γ s) (γ t) p
      have hst' : δ ≤ dist (γ s) (γ t) := hst
      linarith
    obtain ⟨g, hg, p', hp', he'⟩ := sub_of (χ p) γ t s (h2 p) one_lt_two ht hs
    refine ⟨_, mem_iUnion₂.2 ⟨p, hp, p', hp', fun t => ?_⟩, g, hg, rfl⟩
    exact congrArg (f n) (he' t)
  · refine ⟨1, 2 / ENNReal.ofReal (c q), one_pos, (hE (hc q hq)).1, (hE (hc q hq)).2, fun x r hr _ => ?_⟩
    filter_upwards [h χ hχ x r 1 q hr one_pos hq] with n hn
    refine hbud (hc q hq) ?_
    rw [div_one, ← imageEL_rf] at hn
    exact hn

end
end CriticalFK.P1384
