import CriticalFK.S44Defs
import MoT.S05M3J
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-! P470, part 8: the winding number of a loop around an inner point is carried by a map which is continuous and injective up to the boundary of a
convex set and conformal at the point; two bounded regions with the same closed curve as frontier are equal. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P470
open S44

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; push_cast; rw [← Complex.exp_add]; congr 1; ring

/-- **The winding number is carried by a chart.** -/
theorem wind_map {K : Set ℂ} (hK : Convex ℝ K) {F : ℂ → ℂ} (hF : ContinuousOn F K) {z : ℂ} (hz : K ∈ 𝓝 z)
    (hd : DifferentiableAt ℂ F z) (hd' : deriv F z ≠ 0) (hinj : ∀ w ∈ K, F w = F z → w = z) {γ : ℝ≥0 → ℂ} {a b : ℝ≥0}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hγK : MapsTo γ (Icc a b) K) (hcl : γ a = γ b) {k : ℤ}
    (hW : Winds γ a b z k) : Winds (fun t => F (γ t)) a b (F z) k := by
  obtain ⟨θ, h1, h2, h3⟩ := hW
  have hzK : z ∈ K := mem_of_mem_nhds hz
  have hG : ContinuousOn (dslope F z) K := (continuousOn_dslope hz).2 ⟨hF, hd⟩
  have hG0 : ∀ w ∈ K, dslope F z w ≠ 0 := fun w hw h => by
    by_cases e : w = z
    · rw [e, dslope_same] at h; exact hd' h
    · rw [dslope_of_ne _ e, slope_def_field, div_eq_zero_iff] at h
      rcases h with h | h
      · exact e (hinj w hw (sub_eq_zero.1 h))
      · exact e (sub_eq_zero.1 h)
  have hin : ∀ (r : I) (t : Icc a b), z + (r : ℝ) • (γ t - z) ∈ K := fun r t => hK.add_smul_sub_mem hzK (hγK t.2) r.2
  have hγ' : Continuous fun t : Icc a b => γ t := continuousOn_iff_continuous_domRestrict.1 hγ
  let H : C(I × Icc a b, {z : ℂ // z ≠ 0}) := ⟨fun p : I × Icc a b => ⟨dslope F z (z + (p.1 : ℝ) • (γ p.2 - z)), hG0 _ (hin p.1 p.2)⟩, by
    refine Continuous.subtype_mk (hG.comp_continuous ?_ fun p : I × Icc a b => hin p.1 p.2) _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul ((hγ'.comp continuous_snd).sub continuous_const))⟩
  have cov := Complex.isCoveringMap_exp
  let f : C(Icc a b, ℂ) := ContinuousMap.const _ (Complex.log (deriv F z))
  have hH0 : ∀ t, H (0, t) = (⟨_, (f t).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := fun t => by
    apply Subtype.ext
    show dslope F z (z + ((0 : I) : ℝ) • (γ t - z)) = Complex.exp (Complex.log (deriv F z))
    rw [Complex.exp_log hd']; simp
  let L := cov.liftHomotopy H f hH0
  have hL : ∀ p, Complex.exp (L p) = dslope F z (z + (p.1 : ℝ) • (γ p.2 - z)) := fun p => by
    have := congrFun (cov.liftHomotopy_lifts H f hH0) p
    exact congrArg Subtype.val this
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hend : L (1, ⟨a, ha⟩) = L (1, ⟨b, hb⟩) := by
    have h : (fun r : I => L (r, ⟨a, ha⟩)) = fun r : I => L (r, ⟨b, hb⟩) := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
      · funext r
        apply Subtype.ext
        show Complex.exp (L (r, ⟨a, ha⟩)) = Complex.exp (L (r, ⟨b, hb⟩))
        rw [hL, hL]; simp only [hcl]
      · show L (0, _) = L (0, _)
        rw [cov.liftHomotopy_zero H f hH0, cov.liftHomotopy_zero H f hH0]; rfl
    exact congrFun h 1
  let ℓ : ℝ≥0 → ℂ := fun t => L (1, projIcc a b hab t)
  have hℓ : Continuous ℓ := L.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hℓ' : ∀ t ∈ Icc a b, Complex.exp (ℓ t) = dslope F z (γ t) := fun t ht => by
    show Complex.exp (L (1, projIcc a b hab t)) = _
    rw [hL, projIcc_of_mem hab ht]; simp
  refine ⟨fun t => θ t + (ℓ t).im, h1.add (Complex.continuous_im.comp hℓ).continuousOn, fun t ht => ?_, ?_⟩
  · obtain ⟨n1, n2⟩ := h2 t ht
    refine ⟨fun e => n1 (hinj _ (hγK ht) e), ?_⟩
    have e1 : F (γ t) - F z = (γ t - z) * Complex.exp (ℓ t) := by
      rw [hℓ' t ht, dslope_of_ne _ n1, slope_def_field]
      field_simp [sub_ne_zero.2 n1]
    have e2 : Complex.exp (ℓ t) = (‖Complex.exp (ℓ t)‖ : ℂ) * cis (ℓ t).im := by
      rw [Complex.norm_exp]
      unfold cis
      push_cast
      rw [← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (ℓ t)]
      try ring
    show F (γ t) - F z = (‖F (γ t) - F z‖ : ℂ) * cis (θ t + (ℓ t).im)
    rw [e1, norm_mul, cis_add]
    conv_lhs => rw [n2, e2]
    push_cast; ring
  · show θ b + (ℓ b).im - (θ a + (ℓ a).im) = _
    have : ℓ a = ℓ b := by
      show L (1, projIcc a b hab a) = L (1, projIcc a b hab b)
      rw [projIcc_of_mem hab ha, projIcc_of_mem hab hb]; exact hend
    rw [this, ← h3]; ring

theorem wind_unique {γ : ℝ≥0 → ℂ} {a b : ℝ≥0} (hab : a ≤ b) {z : ℂ} {k k' : ℤ} (h : Winds γ a b z k) (h' : Winds γ a b z k') : k = k' := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  obtain ⟨θ', h1', h2', h3'⟩ := h'
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn : ∀ t ∈ Icc a b, ∃ n : ℤ, (θ t - θ' t) / (2 * Real.pi) = n := fun t ht => by
    have e := (h2 t ht).2.symm.trans (h2' t ht).2
    have hne : (‖γ t - z‖ : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact sub_ne_zero.2 (h2 t ht).1
    have e' := mul_left_cancel₀ hne e
    unfold cis at e'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [div_eq_iff hp.ne', this]; ring
  have hc : ContinuousOn (fun t => (θ t - θ' t) / (2 * Real.pi)) (Icc a b) := (h1.sub h1').div_const _
  have hpre : IsPreconnected ((fun t => (θ t - θ' t) / (2 * Real.pi)) '' Icc a b) := isPreconnected_Icc.image _ hc
  have hsub : ((fun t => (θ t - θ' t) / (2 * Real.pi)) '' Icc a b) ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨t, ht, rfl⟩; obtain ⟨n, hn⟩ := hn t ht; exact ⟨n, hn.symm⟩
  have hs : ((fun t => (θ t - θ' t) / (2 * Real.pi)) '' Icc a b).Subsingleton :=
    (countable_range _).isTotallyDisconnected _ hsub hpre
  have e := hs (mem_image_of_mem _ ⟨le_rfl, hab⟩) (mem_image_of_mem _ ⟨hab, le_rfl⟩)
  rw [div_left_inj' hp.ne'] at e
  have : (2 * Real.pi) * (k : ℝ) = 2 * Real.pi * k' := by rw [← h3, ← h3']; linarith
  exact_mod_cast mul_left_cancel₀ hp.ne' this

theorem wind_congr {γ γ' : ℝ≥0 → ℂ} {a b : ℝ≥0} {z : ℂ} {k : ℤ} (e : EqOn γ γ' (Icc a b)) (h : Winds γ a b z k) : Winds γ' a b z k := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  exact ⟨θ, h1, fun t ht => by rw [← e ht]; exact h2 t ht, h3⟩

theorem wind_time {γ : ℝ≥0 → ℂ} {φ : ℝ≥0 → ℝ≥0} {a b : ℝ≥0} (hφ : ContinuousOn φ (Icc a b)) (hm : MapsTo φ (Icc a b) (Icc (φ a) (φ b)))
    {z : ℂ} {k : ℤ} (h : Winds γ (φ a) (φ b) z k) : Winds (fun t => γ (φ t)) a b z k := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  exact ⟨fun t => θ (φ t), h1.comp hφ hm, fun t ht => h2 _ (hm ht), h3⟩

/-! ### Regions with the same closed curve as frontier -/

theorem circle_param {γ : ℝ≥0 → ℂ} {a b : ℝ≥0} (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hcl : γ a = γ b) (hi : InjOn γ (Ico a b)) :
    ∃ c : Circle → ℂ, Continuous c ∧ Function.Injective c ∧ range c = γ '' Icc a b := by
  have hab' : (a : ℝ) < b := hab
  have : Fact ((0 : ℝ) < b - a) := ⟨sub_pos.2 hab'⟩
  let f : ℝ → ℂ := fun x => γ x.toNNReal
  have e0 : (a : ℝ) + (b - a) = b := by ring
  have hmem : ∀ x ∈ Icc (a : ℝ) b, x.toNNReal ∈ Icc a b := fun x hx =>
    ⟨NNReal.le_toNNReal_of_coe_le hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
  have hc : ContinuousOn f (Icc (a : ℝ) (a + (b - a))) := by
    rw [e0]; exact hγ.comp continuous_real_toNNReal.continuousOn hmem
  have hper : f a = f (a + (b - a)) := by rw [e0]; simp only [f, Real.toNNReal_coe]; exact hcl
  let g := AddCircle.liftIco (b - a : ℝ) (a : ℝ) f
  have hg : Continuous g := AddCircle.liftIco_continuous hper hc
  have hval : ∀ x ∈ Ico (a : ℝ) b, g (x : AddCircle (b - a : ℝ)) = f x := fun x hx =>
    AddCircle.liftIco_coe_apply (by rwa [e0])
  have hsurj : ∀ y : AddCircle (b - a : ℝ), ∃ x ∈ Ico (a : ℝ) b, (x : AddCircle (b - a : ℝ)) = y := fun y => by
    obtain ⟨x, hx, e⟩ := (AddCircle.coe_image_Ico_eq (b - a : ℝ) (a : ℝ)).symm.subset (mem_univ y)
    exact ⟨x, by rwa [e0] at hx, e⟩
  let e := AddCircle.homeomorphCircle (T := (b - a : ℝ)) (sub_pos.2 hab').ne'
  refine ⟨g ∘ e.symm, hg.comp e.symm.continuous, ?_, ?_⟩
  · refine Function.Injective.comp (fun y y' h => ?_) e.symm.injective
    obtain ⟨x, hx, rfl⟩ := hsurj y
    obtain ⟨x', hx', rfl⟩ := hsurj y'
    rw [hval x hx, hval x' hx'] at h
    have hI : ∀ x ∈ Ico (a : ℝ) b, x.toNNReal ∈ Ico a b := fun x hx =>
      ⟨NNReal.le_toNNReal_of_coe_le hx.1, (Real.toNNReal_lt_iff_lt_coe (a.coe_nonneg.trans hx.1)).2 hx.2⟩
    have h' := congrArg ((↑) : ℝ≥0 → ℝ) (hi (hI x hx) (hI x' hx') h)
    rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hx.1), Real.coe_toNNReal _ (a.coe_nonneg.trans hx'.1)] at h'
    rw [h']
  · rw [range_comp, e.symm.surjective.range_eq, image_univ]
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y
      rw [hval x hx]
      exact ⟨_, hmem x ⟨hx.1, hx.2.le⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h | h
      · exact ⟨((t : ℝ) : AddCircle (b - a : ℝ)), by rw [hval t ⟨ht.1, h⟩]; simp [f]⟩
      · exact ⟨((a : ℝ) : AddCircle (b - a : ℝ)), by rw [hval a ⟨le_rfl, hab'⟩, h, ← hcl]; simp [f]⟩

/-- **Two bounded regions with the same closed curve as frontier are equal.** -/
theorem same_inside {U V : Set ℂ} {γ : ℝ≥0 → ℂ} {a b : ℝ≥0} (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hcl : γ a = γ b)
    (hi : InjOn γ (Ico a b)) (hU : IsOpen U) (cU : IsConnected U) (bU : Bornology.IsBounded U) (fU : frontier U = γ '' Icc a b)
    (hV : IsOpen V) (cV : IsConnected V) (bV : Bornology.IsBounded V) (fV : frontier V = γ '' Icc a b) : U = V := by
  obtain ⟨c, c1, c2, c3⟩ := circle_param hab hγ hcl hi
  have h1 := (S05M3.jordan_inside (Ω := (⟨U, hU⟩ : Window)) (c := c) ⟨c1, c2, cU, bU, fU.trans c3.symm⟩).2
  have h2 := (S05M3.jordan_inside (Ω := (⟨V, hV⟩ : Window)) (c := c) ⟨c1, c2, cV, bV, fV.trans c3.symm⟩).2
  exact h1.trans h2.symm

end CriticalFK.P470
