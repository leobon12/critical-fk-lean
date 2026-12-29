import CriticalFK.P100Late
import CriticalFK.P100Mean

/-! The side of a cut region, read just before the cut, does not depend on the probe. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal
open Lib.N78_Dec
namespace CriticalFK.P100
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open P106 (d0 Gen dom drv)
open P112 (Cut Cht Acc rim)

/-- The circle without a small arc. -/
theorem exists_arc {p : ℂ} (hp : ‖p‖ = 1) {δ : ℝ} (hδ : 0 < δ) : ∃ J : Set ℂ, IsCompact J ∧ IsPreconnected J ∧
    (∀ w ∈ J, ‖w‖ = 1) ∧ p ∉ J ∧ ∀ w : ℂ, ‖w‖ = 1 → δ ≤ dist w p → w ∈ J := by
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp; norm_num at hp
  have hc : Continuous fun θ : ℝ => p * cis θ := continuous_const.mul continuous_cis
  have h0 : cis 0 = 1 := by simp [cis]
  obtain ⟨α, hα, ha⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) δ hδ
  set β := min (α / 2) 1 with hβ
  have hβ0 : 0 < β := lt_min (half_pos hα) one_pos
  have hβα : β < α := (min_le_left _ _).trans_lt (half_lt_self hα)
  have hc1 : ∀ θ : ℝ, ‖p * cis θ‖ = 1 := fun θ => by rw [norm_mul, hp, one_mul]; exact norm_cis θ
  have hnear : ∀ θ : ℝ, |θ| ≤ β → dist (p * cis θ) p < δ := fun θ hθ => by
    have := ha (x := θ) (by rw [Real.dist_eq, sub_zero]; exact hθ.trans_lt hβα)
    rwa [h0, mul_one] at this
  refine ⟨(fun θ => p * cis θ) '' Icc β (2 * Real.pi - β), isCompact_Icc.image hc,
    isPreconnected_Icc.image _ hc.continuousOn, ?_, ?_, fun w hw hd => ?_⟩
  · rintro _ ⟨θ, -, rfl⟩; exact hc1 θ
  · rintro ⟨θ, hθ, e⟩
    have e' : cis θ = cis 0 := by rw [h0]; exact mul_left_cancel₀ hp0 (e.trans (mul_one p).symm)
    exact cis_ne (show 0 < θ from hβ0.trans_le hθ.1) (by linarith [hθ.2]) e'.symm
  · obtain ⟨θ, hθ, e⟩ := P112.angle (q := w / p) (by rw [norm_div, hw, hp, div_one]) 0
    have ew : p * cis θ = w := by rw [e]; field_simp
    refine ⟨θ, ⟨?_, ?_⟩, ew⟩
    · by_contra h
      have := hnear θ (by rw [abs_of_nonneg hθ.1]; exact (not_le.1 h).le)
      rw [ew] at this; exact absurd hd (not_le.2 this)
    · by_contra h
      have h2 := hθ.2
      have h3 : cis (θ - 2 * Real.pi) = cis θ := by
        have := P112.cis_shift θ (-1); rw [← this]; congr 1; push_cast; ring
      have := hnear (θ - 2 * Real.pi) (by rw [abs_of_nonpos (by linarith)]; linarith [not_le.1 h])
      rw [h3, ew] at this; exact absurd hd (not_le.2 this)

variable {g : Geometry} {σ : ℝ≥0} {U : Set ℂ} {F : ℂ → ℂ}

theorem ball_near {w : ℂ} (hw : ‖w‖ = 1) {ε : ℝ} (hε : 0 < ε) : (Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1).Nonempty := by
  have : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw.le
  exact mem_closure_iff.1 this _ Metric.isOpen_ball (Metric.mem_ball_self hε)

theorem near_bot (w : ℂ) (hw : ‖w‖ = 1) : (𝓝[Metric.ball (0 : ℂ) 1] w).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw.le

/-- A holomorphic function with values in the half-plane and real boundary values off zero on `J`
has one sign near `J`; the corresponding angle tends to zero. -/
theorem one_sign {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (G z).im) {J : Set ℂ} (hJ : IsPreconnected J) (hJ1 : ∀ w ∈ J, ‖w‖ = 1)
    (hb : ∀ w ∈ J, ∀ 𝒰 : Ultrafilter ℂ, ↑𝒰 ≤ 𝓝[Metric.ball 0 1] w → ∃ x : ℝ, x ≠ 0 ∧ Tendsto G 𝒰 (𝓝 (x : ℂ))) :
    (∀ w ∈ J, Tendsto (fun z => (G z).arg) (𝓝[Metric.ball 0 1] w) (𝓝 0)) ∨
    (∀ w ∈ J, Tendsto (fun z => Real.pi - (G z).arg) (𝓝[Metric.ball 0 1] w) (𝓝 0)) := by
  let V : Set ℂ := {w | ∃ ε > 0, ∀ z ∈ Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1, 0 < (G z).re}
  let V' : Set ℂ := {w | ∃ ε > 0, ∀ z ∈ Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1, (G z).re < 0}
  have hop : ∀ P : ℂ → Prop, IsOpen {w | ∃ ε > 0, ∀ z ∈ Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1, P z} := by
    intro P
    refine Metric.isOpen_iff.2 fun w ⟨ε, hε, h⟩ => ⟨ε / 2, half_pos hε, fun w' hw' => ⟨ε / 2, half_pos hε, fun z hz => ?_⟩⟩
    exact h z ⟨by have := dist_triangle z w' w; rw [Metric.mem_ball] at *; linarith [Metric.mem_ball.1 hz.1], hz.2⟩
  have hcov : J ⊆ V ∪ V' := by
    intro w hw
    have h1 : ∀ᶠ z in 𝓝[Metric.ball 0 1] w, (G z).re ≠ 0 := by
      refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
      obtain ⟨x, hx, hl⟩ := hb w hw 𝒰 h𝒰
      exact ((Complex.continuous_re.tendsto _).comp hl).eventually_ne (by simpa using hx)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hcn : IsPreconnected ((fun z => (G z).re) '' (Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1)) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
        (Complex.continuous_re.comp_continuousOn (hd.continuousOn.mono inter_subset_right))
    have h3 : ∀ z ∈ Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1, (G z).re ≠ 0 := fun z hz => h2 hz
    obtain ⟨z0, hz0⟩ := ball_near (hJ1 w hw) hε
    rcases (h3 z0 hz0).lt_or_gt with h | h
    · refine Or.inr ⟨ε, hε, fun z hz => ?_⟩
      by_contra k
      obtain ⟨y, hy, e⟩ := hcn.ordConnected.out (mem_image_of_mem _ hz0) (mem_image_of_mem _ hz) ⟨h.le, not_lt.1 k⟩
      exact h3 y hy e
    · refine Or.inl ⟨ε, hε, fun z hz => ?_⟩
      by_contra k
      obtain ⟨y, hy, e⟩ := hcn.ordConnected.out (mem_image_of_mem _ hz) (mem_image_of_mem _ hz0) ⟨not_lt.1 k, h.le⟩
      exact h3 y hy e
  have hdis : J ∩ (V ∩ V') = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hw, ⟨ε, hε, h1⟩, ε', hε', h2⟩ := hw
    obtain ⟨z, hz⟩ := ball_near (hJ1 w hw) (lt_min hε hε')
    have a := h1 z ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
    have b := h2 z ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    exact lt_asymm a b
  have hev : ∀ (w : ℂ) (P : ℂ → Prop), (∃ ε > 0, ∀ z ∈ Metric.ball w ε ∩ Metric.ball (0 : ℂ) 1, P z) →
      ∀ᶠ z in 𝓝[Metric.ball 0 1] w, P z := fun w P ⟨ε, hε, h⟩ => Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, h⟩
  rcases (isPreconnected_iff_subset_of_disjoint.1 hJ) V V' (hop _) (hop _) hcov hdis with h | h
  · refine Or.inl fun w hw => tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨x, hx, hl⟩ := hb w hw 𝒰 h𝒰
    have := near_bot w (hJ1 w hw)
    have hx0 : 0 ≤ x := by
      have := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hl) (Filter.Eventually.mono (h𝒰 (hev w _ (h hw)) : ∀ᶠ z in (𝒰 : Filter ℂ), 0 < (G z).re) fun z hz => hz.le)
      simpa using this
    have h5 := (Complex.continuousAt_arg (x := (x : ℂ)) (Or.inl (by simpa using lt_of_le_of_ne hx0 hx.symm))).tendsto.comp hl
    rw [Complex.arg_ofReal_of_nonneg hx0] at h5
    exact h5
  · refine Or.inr fun w hw => tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨x, hx, hl⟩ := hb w hw 𝒰 h𝒰
    have hx0 : x ≤ 0 := by
      have := le_of_tendsto ((Complex.continuous_re.tendsto _).comp hl) (Filter.Eventually.mono (h𝒰 (hev w _ (h hw)) : ∀ᶠ z in (𝒰 : Filter ℂ), (G z).re < 0) fun z hz => hz.le)
      simpa using this
    have hx1 : x < 0 := lt_of_le_of_ne hx0 hx
    have h5 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx1) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Filter.Eventually.mono (h𝒰 self_mem_nhdsWithin : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Metric.ball (0 : ℂ) 1) fun z hz => (hG z hz).le⟩)
    rw [Complex.arg_ofReal_of_neg hx1] at h5
    have := h5.const_sub Real.pi
    rwa [sub_self] at this

/-- **Two points of the region are on the same side** of the tip shortly before the cut. -/
theorem Reg.same (r : Reg g σ U F) {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) : ∃ m < σ, ∀ u ∈ Ioo m σ,
    ((seen g u F w₁).re < 0 ↔ (seen g u F w₂).re < 0) := by
  have hacc : ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ p', ‖p'‖ = 1 → F p' = parentTrace d0 g σ → Acc F (parentTrace d0 g) σ p' → p' = p := by
    by_cases h : ∃ p : ℂ, ‖p‖ = 1 ∧ F p = parentTrace d0 g σ ∧ Acc F (parentTrace d0 g) σ p
    · obtain ⟨p, a, b, c⟩ := h
      exact ⟨p, a, fun p' a' b' c' => P112.acc_unique r.cut r.chart a' a b' b c' c⟩
    · exact ⟨1, norm_one, fun p' a b c => absurd ⟨p', a, b, c⟩ h⟩
  obtain ⟨p, hp, huniq⟩ := hacc
  obtain ⟨δ₁, hδ₁, s₁⟩ := small_im (p := p) h₁ one_pos
  obtain ⟨δ₂, hδ₂, s₂⟩ := small_im (p := p) h₂ one_pos
  obtain ⟨J, hJ, hJc, hJ1, hpJ, hfar⟩ := exists_arc hp (lt_min hδ₁ hδ₂)
  obtain ⟨m, hm, hlate⟩ := late r.cut.cont r.cut.pos r.chart.cont hJ hJ1 fun p' hp' e a =>
    hpJ (huniq p' (hJ1 p' hp') e a ▸ hp')
  obtain ⟨s, -, hs, hlast, -⟩ := r.cut.last r.cut.pos
  refine ⟨max m s, max_lt hm hs, fun u hu => ?_⟩
  have hum : m < u := (le_max_left _ _).trans_lt hu.1
  have hus : s < u := (le_max_right _ _).trans_lt hu.1
  have hG := fun z (hz : z ∈ Metric.ball (0 : ℂ) 1) => r.seen_mem hu.2 hz
  have hbd : ∀ w ∈ J, ∀ 𝒰 : Ultrafilter ℂ, ↑𝒰 ≤ 𝓝[Metric.ball 0 1] w →
      ∃ x : ℝ, x ≠ 0 ∧ Tendsto (seen g u F) 𝒰 (𝓝 (x : ℂ)) := by
    intro w hw 𝒰 h𝒰
    refine r.bdry hu.2 (hJ1 w hw) ?_ (hlate w hw u ⟨hum, hu.2⟩) 𝒰 h𝒰
    rcases r.chart.onRim (P112.trk_compact r.cut.cont σ) r.cut.hU (hJ1 w hw) with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · rcases le_or_gt t u with h | h
      · exact Or.inr ⟨t, ⟨zero_le, h⟩, e⟩
      · rcases ht.2.lt_or_eq with h' | h'
        · exact absurd e.symm (hlate w hw t ⟨hum.trans h, h'⟩)
        · rw [← e, h']; exact P112.pas_mono hus.le hlast
  have hlog : DifferentiableOn ℂ (fun z => Complex.log (seen g u F z)) (Metric.ball 0 1) :=
    (r.seen_diff hu.2).clog fun z hz => Or.inr (hG z hz).ne'
  have harg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (seen g u F z).arg ∧ (seen g u F z).arg ≤ Real.pi := fun z hz =>
    ⟨Complex.arg_nonneg_iff.2 (hG z hz).le, Complex.arg_le_pi _⟩
  have hπ := Real.pi_gt_three
  have b₁ := mem_ball_zero_iff.2 h₁
  have b₂ := mem_ball_zero_iff.2 h₂
  rcases one_sign (r.seen_diff hu.2) hG hJc hJ1 hbd with h | h
  · have pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, (Complex.log (seen g u F w)).im < 1 → ¬ (seen g u F w).re < 0 := by
      intro w hw hlt hre
      rw [Complex.log_im] at hlt
      have := Complex.abs_arg_lt_pi_div_two_iff.1 (by rw [abs_of_nonneg (harg w hw).1]; linarith)
      rcases this with k | k
      · exact lt_asymm k hre
      · rw [k] at hre; simp at hre
    have a₁ := pos w₁ b₁ (s₁ _ hlog (fun z hz => by simpa only [Complex.log_im] using harg z hz)
      fun q hq hd => by simpa only [Complex.log_im] using h q (hfar q hq ((min_le_left _ _).trans hd)))
    have a₂ := pos w₂ b₂ (s₂ _ hlog (fun z hz => by simpa only [Complex.log_im] using harg z hz)
      fun q hq hd => by simpa only [Complex.log_im] using h q (hfar q hq ((min_le_right _ _).trans hd)))
    exact iff_of_false a₁ a₂
  · have him : ∀ z, ((Real.pi : ℂ) * Complex.I - Complex.log (seen g u F z)).im = Real.pi - (seen g u F z).arg := fun z => by
      rw [Complex.sub_im, Complex.log_im]; simp
    have neg : ∀ w ∈ Metric.ball (0 : ℂ) 1, ((Real.pi : ℂ) * Complex.I - Complex.log (seen g u F w)).im < 1 →
        (seen g u F w).re < 0 := by
      intro w hw hlt
      rw [him] at hlt
      by_contra k
      have h6 := Complex.abs_arg_le_pi_div_two_iff.2 (not_lt.1 k)
      rw [abs_of_nonneg (harg w hw).1] at h6
      linarith
    have hdiff := hlog.const_sub ((Real.pi : ℂ) * Complex.I)
    have hr : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ ((Real.pi : ℂ) * Complex.I - Complex.log (seen g u F z)).im ∧
        ((Real.pi : ℂ) * Complex.I - Complex.log (seen g u F z)).im ≤ Real.pi := fun z hz => by
      rw [him]; constructor <;> linarith [(harg z hz).1, (harg z hz).2]
    have a₁ := neg w₁ b₁ (s₁ _ hdiff hr fun q hq hd => by
      simp only [him]; exact h q (hfar q hq ((min_le_left _ _).trans hd)))
    have a₂ := neg w₂ b₂ (s₂ _ hdiff hr fun q hq hd => by
      simp only [him]; exact h q (hfar q hq ((min_le_right _ _).trans hd)))
    exact iff_of_true a₁ a₂

end CriticalFK.P100
#print axioms CriticalFK.P100.Reg.same
