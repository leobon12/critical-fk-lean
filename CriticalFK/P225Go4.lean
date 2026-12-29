import CriticalFK.P225Follow
import CriticalFK.P226Patch
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# P225: two samples at `k = 4` follow each other, without a condition on the argument of the chart

At `k = 4` the coordinate change of the field has no argument term, so `Match4` has no lift of the argument.
`go4`: the conclusion of `localGo` for `Match4`; `follow4`: the version of `follow_exit`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal ENNReal

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol StS Match)

/-- The chart `Φ` of the region `W` with the real points `J`: `g` is `h` in this chart, sides are kept and there are no marks. -/
structure Match4 (w v : Word) (g h : HField) (Φ : ℂ → ℂ) (W : Set ℂ) (J : Set ℝ) : Prop where
  opn : IsOpen W
  up : W ⊆ H
  diff : DifferentiableOn ℂ Φ W
  inj : InjOn Φ (W ∪ Complex.ofReal '' J)
  maps : MapsTo Φ W H
  fld : restrictField (win W) g = pullAdd (win W) Φ (fun _ => 0) h
  nhd : ∀ x ∈ J, ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W ∧ Ioo (x - r) (x + r) ⊆ J
  cont : ContinuousOn Φ (W ∪ Complex.ofReal '' J)
  real : ∀ x ∈ J, (Φ x).im = 0 ∧ (0 < x ↔ 0 < (Φ x).re) ∧ (x < 0 ↔ (Φ x).re < 0)
  marks : ∀ x ∈ J, x ≠ 0 → x ∉ w.marks ∧ (Φ x).re ∉ v.marks

theorem coordField_four {U : Window} (V : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) (h : Fld U) :
    coordField V f a (chi 4) h = pullAdd V f (fun _ => 0) h := by
  unfold coordField
  congr 1
  funext z
  rw [P226.chi_four, neg_zero, zero_mul]

/-- A chart which is real on the line has a positive derivative there. -/
theorem deriv_real_pos {G : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ G (ball (x : ℂ) r)) (hi : InjOn G (ball (x : ℂ) r))
    (h0 : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0) (h1 : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im) :
    (deriv G x).im = 0 ∧ 0 < (deriv G x).re := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hD := (hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hne : deriv G x ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hx
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  have hs : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (G (x + t) - G x)) (𝓝[>] 0) (𝓝 (deriv G x)) := by
    have h2 := hD.tendsto_slope_zero
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t ht
      simpa using ht.1.ne'
  have hv : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • (G (x + t * Complex.I) - G x)) (𝓝[>] 0) (𝓝 (deriv G x)) := by
    have h2 := hD.tendsto_slope_zero
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
        have h3 : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
        simpa using h3.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t ht
      simpa using ht.1.ne'
  have him : (deriv G x).im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hs) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with t ht
    have h3 : ((x : ℂ) + t) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    have h4 := h0 _ h3 (by simp)
    have h5 := h0 _ hx (by simp)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]; simp [h4, h5]
  refine ⟨him, lt_of_le_of_ne ?_ fun e => hne (Complex.ext e.symm him)⟩
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hv) ?_
  filter_upwards [hev] with t ht
  have h3 : ((x : ℂ) + t * Complex.I) ∈ ball (x : ℂ) r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have h4 := h1 _ h3 (by simpa using ht.1)
  have h5 := h0 _ hx (by simp)
  simp only [Function.comp_apply, smul_eq_mul]
  have e : ((t : ℂ) * Complex.I)⁻¹ = ((t⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
    rw [mul_inv, Complex.inv_I, Complex.ofReal_inv]
  rw [e, mul_assoc, Complex.re_ofReal_mul]
  have : (-Complex.I * (G (x + t * Complex.I) - G x)).re = (G (x + t * Complex.I)).im := by simp [h5]
  rw [this]
  exact (mul_pos (inv_pos.2 ht.1) h4).le

/-- Near a real point the argument of the derivative has a lift with the limit `0` at the line. -/
theorem exists_small_lift {Φ : ℂ → ℂ} {W : Set ℂ} {J : Set ℝ} (hd : DifferentiableOn ℂ Φ W)
    (hi : InjOn Φ (W ∪ Complex.ofReal '' J)) (hm : MapsTo Φ W H) (hc : ContinuousOn Φ (W ∪ Complex.ofReal '' J))
    (hre : ∀ x ∈ J, (Φ x).im = 0) {x r : ℝ} (hr : 0 < r) (hW : H ∩ ball (x : ℂ) r ⊆ W) (hJ : Ioo (x - r) (x + r) ⊆ J) :
    ∃ s ∈ Ioc 0 r, ∃ a : ℂ → ℝ, Lift (H ∩ ball (x : ℂ) s) Φ a ∧ ∀ y ∈ Ioo (x - s) (x + s), Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hball : ∀ {y s : ℝ}, (y : ℂ) ∈ ball (x : ℂ) s ↔ y ∈ Ioo (x - s) (x + s) := fun {y s} => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hWr : ball (x : ℂ) r ∩ QuantumZipper.H ⊆ W := fun z hz => hW ⟨hz.2, hz.1⟩
  obtain ⟨G, g1, g2, g3, -, g5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero hr (hd.mono hWr) (fun z hz => hm (hWr hz))
    (hi.mono (hWr.trans subset_union_left)) fun t ht => by
      have h1 : Tendsto (fun z => (Φ z).im) (𝓝[W ∪ Complex.ofReal '' J] (t : ℂ)) (𝓝 (Φ t).im) :=
        (Complex.continuous_im.tendsto _).comp (hc _ (Or.inr ⟨t, hJ ht, rfl⟩))
      rw [hre t (hJ ht)] at h1
      refine h1.mono_left (le_trans (le_of_eq ?_) (nhdsWithin_mono (t : ℂ) (hWr.trans subset_union_left)))
      exact (nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hball.2 ht)))).symm
  have g6 : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im := fun z hz hz' => by
    rw [g2 ⟨hz, hz'⟩]; exact hm (hWr ⟨hz, hz'⟩)
  have hdc : ContinuousOn (deriv G) (ball (x : ℂ) r) := (g1.deriv isOpen_ball).continuousOn
  have hpos : ∀ y ∈ Ioo (x - r) (x + r), (deriv G y).im = 0 ∧ 0 < (deriv G y).re := fun y hy => by
    obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.1 isOpen_ball _ (hball.2 hy)
    exact deriv_real_pos hρ (g1.mono hs) (g5.mono hs) (fun z hz => g3 z (hs hz)) fun z hz => g6 z (hs hz)
  have hxr : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hsl : deriv G x ∈ Complex.slitPlane := Or.inl (hpos x hxr).2
  obtain ⟨s, hs, hsG⟩ := Metric.mem_nhds_iff.1 ((hdc.continuousAt (isOpen_ball.mem_nhds (hball.2 hxr))).preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hsl))
  have hac : ContinuousOn (fun z => (deriv G z).arg) (ball (x : ℂ) (min s r)) := fun z hz =>
    ((Complex.continuousAt_arg (hsG (ball_subset_ball (min_le_left _ _) hz))).comp_continuousWithinAt
      (hdc.mono (ball_subset_ball (min_le_right _ _)) z hz))
  refine ⟨min s r, ⟨lt_min hs hr, min_le_right _ _⟩, fun z => (deriv G z).arg, ⟨hac.mono inter_subset_right, fun z hz => ?_⟩, fun y hy => ?_⟩
  · have hz' : z ∈ ball (x : ℂ) r ∩ QuantumZipper.H := ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩
    have e : deriv G z = deriv Φ z := (g2.eventuallyEq_of_mem ((isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hz')).deriv_eq
    refine ⟨e ▸ QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball g1 g5 hz'.1, ?_⟩
    rw [← e]
    unfold cis
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · have hy' : y ∈ Ioo (x - r) (x + r) := hball.1 (ball_subset_ball (min_le_right _ _) (hball.2 hy))
    have h1 := (hac.continuousAt (isOpen_ball.mem_nhds (hball.2 hy))).tendsto
    have h2 : (deriv G y).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨(hpos y hy').2.le, (hpos y hy').1⟩
    simp only [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- The conclusion of `localGo` for `Match4`. -/
def GoSet4 (E : Set StS) : Prop :=
  ∀ w v X Y g h, (w, (X, g)) ∈ E → (v, (Y, h)) ∈ E → ∀ Φ W J, Match4 w v g h Φ W J →
  ((0 : ℝ) ∈ J → Φ 0 = 0 → openingWord w = openingWord v → ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o)) ∧
  ∀ o ∈ Ioo (0 : ℝ) 1, ∀ o₁ ∈ Ioo (0 : ℝ) o, ∀ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc o₁ o) →
    ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ' (Icc o₁ o₂)

theorem Fol.sub {Φ : ℂ → ℂ} {R R' : Set ℂ} {X Y : Stage} {σ : ℝ → ℝ} {I : Set ℝ} (h : Fol Φ R X Y σ I) (hR : R ⊆ R') : Fol Φ R' X Y σ I :=
  ⟨h.1, h.2.1, h.2.2.1, fun u hu => by obtain ⟨z, hz, h1⟩ := h.2.2.2 u hu; exact ⟨z, hR hz, h1⟩⟩

theorem win_eq {W : Set ℂ} (hW : IsOpen W) : points (win W) = W := hW.interior_eq

variable {w v : Word} {g h : HField} {Φ : ℂ → ℂ} {W : Set ℂ} {J : Set ℝ}

/-- A part of the region with a lift of the argument is a `Match`. -/
theorem Match4.part (M : Match4 w v g h Φ W J) {W' : Set ℂ} {J' : Set ℝ} (hWo : IsOpen W') (hW : W' ⊆ W) (hJ : J' ⊆ J) {a : ℂ → ℝ}
    (ha : Lift W' Φ a) (ha0 : ∀ y ∈ J', Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0))
    (hn : ∀ x ∈ J', ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W' ∧ Ioo (x - r) (x + r) ⊆ J') : Match 4 w v g h Φ a W' J' := by
  have hs : W' ∪ Complex.ofReal '' J' ⊆ W ∪ Complex.ofReal '' J := union_subset_union hW (image_mono hJ)
  refine ⟨hWo, hW.trans M.up, M.diff.mono hW, M.inj.mono hs, M.maps.mono_left hW, ha, ?_, hn, M.cont.mono hs,
    fun x hx => ⟨(M.real x (hJ hx)).1, ha0 x hx, (M.real x (hJ hx)).2⟩, fun x hx => M.marks x (hJ hx)⟩
  rw [coordField_four]
  have hp : points (win W') ⊆ points (win W) := by rw [win_eq hWo, win_eq M.opn]; exact hW
  have h1 : points (win W) ⊆ points hWin := by rw [win_eq M.opn]; exact M.up
  rw [← N21_2.restrictField_trans hp h1, M.fld]
  exact N21_2.restrictField_pullAdd hp (by rw [win_eq M.opn]; exact M.diff) (by rw [win_eq M.opn]; exact M.inj.mono subset_union_left)
    (by rw [win_eq M.opn]; exact M.maps) continuousOn_const h

theorem go4 {E : Set StS} (hE : GoSet 4 E) : GoSet4 E := by
  intro w v X Y g h hX hY Φ W J M
  have hreal : ∀ x ∈ J, ∃ s > 0, H ∩ ball (x : ℂ) s ⊆ W ∧ Ioo (x - s) (x + s) ⊆ J ∧ ∃ a, Match 4 w v g h Φ a (H ∩ ball (x : ℂ) s) (Ioo (x - s) (x + s)) := by
    intro x hx
    obtain ⟨r, hr, h1, h2⟩ := M.nhd x hx
    obtain ⟨s, hs, a, ha, ha0⟩ := exists_small_lift M.diff M.inj M.maps M.cont (fun x hx => (M.real x hx).1) hr h1 h2
    have h3 : H ∩ ball (x : ℂ) s ⊆ W := (inter_subset_inter_right _ (ball_subset_ball hs.2)).trans h1
    have h4 : Ioo (x - s) (x + s) ⊆ J := (Ioo_subset_Ioo (by linarith [hs.2]) (by linarith [hs.2])).trans h2
    refine ⟨s, hs.1, h3, h4, a, M.part (QuantumZipper.isOpen_H.inter isOpen_ball) h3 h4 ha ha0 fun y hy => ?_⟩
    have hyb : (y : ℂ) ∈ ball (x : ℂ) s := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    refine ⟨min (y - (x - s)) (x + s - y), lt_min (by linarith [hy.1]) (by linarith [hy.2]), ?_, ?_⟩
    · refine inter_subset_inter_right _ (ball_subset_ball' ?_)
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rcases le_total 0 (y - x) with h5 | h5
      · rw [abs_of_nonneg h5]; linarith [min_le_right (y - (x - s)) (x + s - y)]
      · rw [abs_of_nonpos h5]; linarith [min_le_left (y - (x - s)) (x + s - y)]
    · exact Ioo_subset_Ioo (by linarith [min_le_left (y - (x - s)) (x + s - y)]) (by linarith [min_le_right (y - (x - s)) (x + s - y)])
  have hin : ∀ z ∈ W, ∃ s > 0, ball z s ⊆ W ∧ ∃ a, Match 4 w v g h Φ a (ball z s) ∅ := by
    intro z hz
    obtain ⟨s, hs, h1⟩ := Metric.isOpen_iff.1 M.opn z hz
    have hd := M.diff.mono h1
    have hi : InjOn Φ (ball z s) := M.inj.mono (h1.trans subset_union_left)
    have hne : ∀ z' ∈ ball z s, deriv Φ z' ≠ 0 := fun z' hz' => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hz'
    obtain ⟨ℓ, l1, l2⟩ := N29_5Fin.exists_log_convex (convex_ball z s) isOpen_ball ⟨z, mem_ball_self hs⟩ (hd.deriv isOpen_ball).continuousOn hne
    have ha : Lift (ball z s) Φ fun z => (ℓ z).im := by
      refine ⟨Complex.continuous_im.comp_continuousOn l1, fun z hz => ⟨hne z hz, ?_⟩⟩
      rw [← l2 z hz, Complex.norm_exp]
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    exact ⟨s, hs, h1, _, M.part isOpen_ball h1 (empty_subset _) ha (fun _ h => h.elim) fun _ h => h.elim⟩
  refine ⟨fun h0 h00 ho => ?_, fun o ho o₁ ho₁ σ hF => ?_⟩
  · obtain ⟨s, hs, h3, h4, a, M'⟩ := hreal 0 h0
    obtain ⟨o, ho, σ, hσ, hF⟩ := (hE w v X Y g h hX hY Φ a _ _ M').1 ⟨by linarith, by linarith⟩ h00 ho
    exact ⟨o, ho, σ, hσ, Fol.sub hF (union_subset_union h3 (image_mono h4))⟩
  · obtain ⟨z, hz, hzX, -⟩ := hF.2.2.2 o ⟨ho₁.2.le, le_rfl⟩
    obtain ⟨W', J', a, M', hWJ, s, hs, hnear⟩ : ∃ W' J' a, Match 4 w v g h Φ a W' J' ∧ W' ∪ Complex.ofReal '' J' ⊆ W ∪ Complex.ofReal '' J ∧
        ∃ s > 0, ∀ z' ∈ W ∪ Complex.ofReal '' J, z' ∈ ball z s → z' ∈ W' ∪ Complex.ofReal '' J' := by
      rcases hz with hz | ⟨x, hx, rfl⟩
      · obtain ⟨s, hs, h1, a, M'⟩ := hin z hz
        exact ⟨_, _, a, M', union_subset (h1.trans subset_union_left) (by simp), s, hs, fun z' _ hz' => Or.inl hz'⟩
      · obtain ⟨s, hs, h3, h4, a, M'⟩ := hreal x hx
        refine ⟨_, _, a, M', union_subset_union h3 (image_mono h4), s, hs, fun z' hz' hz'' => ?_⟩
        rcases hz' with hz' | ⟨y, hy, rfl⟩
        · exact Or.inl ⟨M.up hz', hz''⟩
        · refine Or.inr ⟨y, ?_, rfl⟩
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz''
          exact ⟨by linarith [hz''.1], by linarith [hz''.2]⟩
    obtain ⟨δ, hδ, hδX⟩ := Metric.mem_nhds_iff.1 (((run_cont X.path).continuousAt (x := o)).preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball (x := z) (ε := s))).mem_nhds ⟨z, mem_ball_self hs, hzX.symm⟩))
    set o₃ := max (o - δ / 2) ((o₁ + o) / 2) with ho₃
    have h1 : o₁ < o₃ := lt_of_lt_of_le (by linarith [ho₁.2]) (le_max_right _ _)
    have h2 : o₃ < o := max_lt (by linarith) (by linarith [ho₁.2])
    have hF' : Fol Φ (W' ∪ Complex.ofReal '' J') X Y σ (Icc o₃ o) := by
      have h3 := Fol.mono hF (Icc_subset_Icc h1.le le_rfl)
      refine ⟨h3.1, h3.2.1, h3.2.2.1, fun u hu => ?_⟩
      obtain ⟨z', hz', e1, e2⟩ := h3.2.2.2 u hu
      have h4 : u ∈ ball o δ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2, le_max_left (o - δ / 2) ((o₁ + o) / 2)]
      obtain ⟨z'', hz'', e3⟩ := hδX h4
      have e4 : z'' = z' := OnePoint.coe_injective (e3.trans e1)
      exact ⟨z', hnear z' hz' (e4 ▸ hz''), e1, e2⟩
    obtain ⟨o₂, ho₂, σ₂, he₂, hF₂⟩ := (hE w v X Y g h hX hY Φ a _ _ M').2 o ho o₃ ⟨ho₁.1.trans h1, h2⟩ σ hF'
    refine ⟨o₂, ho₂, _, fun u hu => ?_, Fol.glue h1.le (h2.le.trans ho₂.1.le) (Fol.mono hF (Icc_subset_Icc le_rfl h2.le))
      (Fol.sub hF₂ hWJ) (he₂ ⟨le_rfl, h2.le⟩).symm⟩
    split_ifs with hu'
    · rfl
    · exact he₂ ⟨(not_le.1 hu').le, hu.2⟩

/-- **Two samples follow each other until the first path is outside the region, or ends.** -/
theorem follow4 {E : Set StS} (hE : GoSet4 E) {X Y : Stage}
    (hX : (w, (X, g)) ∈ E) (hYE : (v, (Y, h)) ∈ E) (hY : InjOn Y.path.run (Icc 0 1)) (hY1 : Y.path.run 1 = pole)
    (M : Match4 w v g h Φ W J) (h0 : (0 : ℝ) ∈ J) (h00 : Φ 0 = 0)
    (ho : openingWord w = openingWord v) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Ico 0 r) ∧
      (r = 1 ∨ X.path.run r ∉ pt '' (W ∪ Complex.ofReal '' J)) := by
  classical
  obtain ⟨hstart, hgo⟩ := hE w v X Y g h hX hYE Φ W J M
  obtain ⟨o, ho, σ₀, hσ₀, hF₀⟩ := hstart h0 h00 ho
  let S : Set ℝ := {r | r ∈ Ioo (0 : ℝ) 1 ∧ ∃ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 r)}
  have hoS : o ∈ S := ⟨ho, σ₀, hF₀⟩
  have hbd : BddAbove S := ⟨1, fun r hr => hr.1.2.le⟩
  set r := sSup S with hr
  have hor : o ≤ r := le_csSup hbd hoS
  have hr0 : 0 < r := ho.1.trans_le hor
  have hr1 : r ≤ 1 := csSup_le ⟨o, hoS⟩ fun r hr => hr.1.2.le
  have hex : ∀ u ∈ Ico 0 r, ∃ s ∈ S, u < s := fun u hu => exists_lt_of_lt_csSup ⟨o, hoS⟩ hu.2
  choose! e heS hue using hex
  choose! τ hτ using fun s (hs : s ∈ S) => hs.2
  let σ : ℝ → ℝ := fun u => τ (e u) u
  have hσ : ∀ s ∈ S, EqOn σ (τ s) (Icc 0 s ∩ Ico 0 r) := fun s hs u hu =>
    Fol.unique hY (hτ _ (heS u hu.2)) (hτ s hs) ⟨hu.2.1, (hue u hu.2).le⟩ hu.1
  have hF : Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Ico 0 r) := by
    refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 := (hτ _ (heS u hu)).1 u ⟨hu.1, (hue u hu).le⟩
      have hn : Icc 0 (e u) ∈ 𝓝[Ico 0 r] u :=
        mem_nhdsWithin.2 ⟨Iio (e u), isOpen_Iio, hue u hu, fun v hv => ⟨hv.2.1, le_of_lt hv.1⟩⟩
      refine (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ rfl
      filter_upwards [hn, self_mem_nhdsWithin] with v hv hv' using hσ _ (heS u hu) ⟨hv, hv'⟩
    · have hs := heS v hv
      rw [hσ _ hs ⟨⟨hu.1, huv.le.trans (hue v hv).le⟩, hu⟩, hσ _ hs ⟨⟨hv.1, (hue v hv).le⟩, hv⟩]
      exact (hτ _ hs).2.1 ⟨hu.1, huv.le.trans (hue v hv).le⟩ ⟨hv.1, (hue v hv).le⟩ huv
    · exact (hτ _ (heS u hu)).2.2.1 ⟨hu.1, (hue u hu).le⟩
    · exact (hτ _ (heS u hu)).2.2.2 u ⟨hu.1, (hue u hu).le⟩
  have hσ0 : σ 0 = 0 := (Fol.unique hY hF hF₀ ⟨le_rfl, hr0⟩ ⟨le_rfl, ho.1.le⟩).trans hσ₀
  refine ⟨r, ⟨hr0, hr1⟩, σ, hσ0, hF, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, z, hz, hzX⟩ := hcon
  have hrlt : r < 1 := lt_of_le_of_ne hr1 hne
  obtain ⟨σ₁, he₁, hF₁⟩ := Fol.close hr0 hY1 M.cont hF hz hzX.symm
  have hm : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  obtain ⟨o₂, ho₂, σ₂, he₂, hF₂⟩ := hgo r ⟨hr0, hrlt⟩ (r/2) hm σ₁ (Fol.mono hF₁ (Icc_subset_Icc hm.1.le le_rfl))
  have hF₃ := Fol.glue hm.1.le (hm.2.le.trans ho₂.1.le) (Fol.mono hF₁ (Icc_subset_Icc le_rfl hm.2.le)) hF₂
    (he₂ ⟨le_rfl, hm.2.le⟩).symm
  exact absurd (le_csSup hbd (show o₂ ∈ S from ⟨⟨hr0.trans ho₂.1, ho₂.2⟩, _, hF₃⟩)) (not_le.2 ho₂.1)

end CriticalFK.P225
