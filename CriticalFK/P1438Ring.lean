import CriticalFK.P1438Log

/-! P1438. A curve which goes a little more than once around a simple closed curve, close to it, together with a
short transverse curve, separates the inside from the outside. The transverse curve meets both ends of the first
one, and the loop which arises has the winding of the closed curve. -/
noncomputable section
open Set Filter Topology Complex
open QuantumZipper.CA.Topo (HasLogOn exists_lift_exp)
namespace CriticalFK.P1438

/-- A simple closed planar curve of period one, the boundary of an open set of the sphere. -/
structure Ring (g : ℝ → ℂ) (O : Set ST1.Sphere) : Prop where
  cont : Continuous g
  period : ∀ t, g (t + 1) = g t
  inj : InjOn g (Ico 0 1)
  isOpen : IsOpen O
  front : frontier O = IGBlueprint.pt '' range g

variable {g : ℝ → ℂ} {O : Set ST1.Sphere}

theorem Ring.range_eq (h : Ring g O) : range g = g '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have h1 : Function.Periodic g 1 := h.period
  have := h1.int_mul ⌊t⌋ (Int.fract t)
  rw [mul_one, Int.fract_add_floor] at this
  exact this.symm

theorem Ring.compact (h : Ring g O) : IsCompact (range g) := h.range_eq ▸ isCompact_Icc.image h.cont

theorem Ring.off_in (h : Ring g O) {x : ST1.Sphere} (hx : x ∈ O) (t : ℝ) : IGBlueprint.pt (g t) ≠ x := fun e => by
  have : x ∈ frontier O := h.front ▸ ⟨g t, ⟨t, rfl⟩, e⟩
  exact this.2 (h.isOpen.interior_eq.symm ▸ hx)

theorem Ring.off_out (h : Ring g O) {y : ST1.Sphere} (hy : y ∉ closure O) (t : ℝ) : IGBlueprint.pt (g t) ≠ y :=
  fun e => by
    have : y ∈ frontier O := h.front ▸ ⟨g t, ⟨t, rfl⟩, e⟩
    exact hy this.1

/-- A logarithm along the curve, for a little more than one turn on both sides. -/
theorem Ring.exists_lift (h : Ring g O) {x y : ST1.Sphere} (hx : x ∈ O) (hy : y ∉ closure O) :
    ∃ l : ℝ → ℂ, Continuous l ∧ ∀ t ∈ Icc (-1 : ℝ) 2, exp (l t) = cr x y (g t) := by
  have hc : Continuous fun t => cr x y (g t) :=
    ((fac_continuous x).comp h.cont).div ((fac_continuous y).comp h.cont) fun t => fac_ne (h.off_out hy t)
  obtain ⟨L, hL⟩ := exists_lift_exp ⟨fun u : unitInterval => cr x y (g (-1 + 3 * u)),
    hc.comp (by fun_prop)⟩ fun u => cr_ne (h.off_in hx _) (h.off_out hy _)
  refine ⟨fun t => L (projIcc 0 1 zero_le_one ((t + 1) / 3)),
    L.continuous.comp (continuous_projIcc.comp (by fun_prop)), fun t ht => ?_⟩
  have hm : (t + 1) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  beta_reduce
  rw [projIcc_of_mem zero_le_one hm, hL]
  change cr x y (g (-1 + 3 * ((t + 1) / 3))) = _
  congr 2; ring

theorem Ring.log_of_closed (h : Ring g O) {f : ℂ → ℂ} {l : ℝ → ℂ} (hl : Continuous l)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, exp (l t) = f (g t)) (h01 : l 0 = l 1) : HasLogOn f (range g) := by
  have hg1 : g 1 = g 0 := by simpa using h.period 0
  have hresp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = g t → l s = l t := by
    have red : ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Ico (0 : ℝ) 1, g s' = g s ∧ l s' = l s := fun s hs => by
      rcases hs.2.eq_or_lt with e | e
      · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [e, hg1], by rw [e, h01]⟩
      · exact ⟨s, ⟨hs.1, e⟩, rfl, rfl⟩
    intro s hs t ht hst
    obtain ⟨s', a1, a2, a3⟩ := red s hs
    obtain ⟨t', b1, b2, b3⟩ := red t ht
    rw [← a3, ← b3, h.inj a1 b1 (a2.trans (hst.trans b2.symm))]
  have hsur : ∀ z : range g, ∃ t : Icc (0 : ℝ) 1, g t = z := fun z => by
    have hz : (z : ℂ) ∈ g '' Icc 0 1 := by rw [← h.range_eq]; exact z.2
    obtain ⟨t, ht, e⟩ := hz
    exact ⟨⟨t, ht⟩, e⟩
  let q : Icc (0 : ℝ) 1 → range g := fun t => ⟨g t, t, rfl⟩
  have hqc : Continuous q := (h.cont.comp continuous_subtype_val).subtype_mk _
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc fun z =>
    (hsur z).imp fun t e => Subtype.ext e
  choose τ hτ using hsur
  classical
  let L : ℂ → ℂ := fun z => if hz : z ∈ range g then l (τ ⟨z, hz⟩) else 0
  have hLz : ∀ z : range g, L z = l (τ z) := fun z => by
    simp only [L, z.2, dite_true]
  refine ⟨L, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hq.continuous_iff.mpr ?_
    have : (range g).domRestrict L ∘ q = fun t : Icc (0 : ℝ) 1 => l t := by
      funext t
      change L (q t) = l t
      rw [hLz]
      exact hresp _ (τ (q t)).2 _ t.2 (hτ (q t))
    rw [this]
    exact hl.comp continuous_subtype_val
  · have := hLz ⟨z, hz⟩
    change L z = _ at this
    rw [this, he _ (τ ⟨z, hz⟩).2, hτ ⟨z, hz⟩]

/-- One turn changes the logarithm by a fixed number, which is not small. -/
theorem Ring.jump (h : Ring g O) {x y : ST1.Sphere} (hx : x ∈ O) (hy : y ∉ closure O) {l : ℝ → ℂ}
    (hl : Continuous l) (he : ∀ t ∈ Icc (-1 : ℝ) 2, exp (l t) = cr x y (g t)) :
    ∃ N : ℂ, 6 ≤ ‖N‖ ∧ ∀ t ∈ Icc (-1 : ℝ) 1, l (t + 1) = l t + N := by
  have hc : ∀ t ∈ Icc (-1 : ℝ) 1, l (t + 1) - l t = l (0 + 1) - l 0 := fun t ht =>
    P112.log_diff (C := Icc (-1 : ℝ) 1) isPreconnected_Icc (l := fun t => l (t + 1)) (l' := l)
    (hl.comp (continuous_id.add continuous_const)).continuousOn hl.continuousOn (fun t ht => by
      rw [he t ⟨ht.1, by linarith [ht.2]⟩, he (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, h.period])
    ht ⟨by norm_num, by norm_num⟩
  refine ⟨l 1 - l 0, ?_, fun t ht => ?_⟩
  · have h1 : exp (l 1 - l 0) = 1 := by
      have hg1 : g 1 = g 0 := by simpa using h.period 0
      rw [exp_sub, he 1 ⟨by norm_num, by norm_num⟩, he 0 ⟨by norm_num, by norm_num⟩, hg1,
        div_self (cr_ne (h.off_in hx _) (h.off_out hy _))]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
    have hn0 : n ≠ 0 := by
      rintro rfl
      refine no_log h.compact h.isOpen h.front hx hy (h.log_of_closed hl (fun t ht => he t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_)
      have : l 1 - l 0 = 0 := by rw [hn]; simp
      exact (sub_eq_zero.mp this).symm
    rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_gt_three]
  · have := hc t ht
    simp only [zero_add] at this
    linear_combination this

/-- The place of a finite point relative to the curve. -/
def Far (g : ℝ → ℂ) (x : ST1.Sphere) (η : ℝ) : Prop :=
  ∀ c, x = IGBlueprint.pt c → ∀ t, η ≤ ‖g t - c‖

theorem Ring.close_in (h : Ring g O) {x y : ST1.Sphere} (hx : x ∈ O) (hy : y ∉ closure O) {δ : ℝ}
    (h1 : Far g x (8 * δ)) (h2 : Far g y (8 * δ)) {u : ℂ} {t : ℝ} (hu : ‖u - g t‖ ≤ δ) :
    ‖cr x y u / cr x y (g t) - 1‖ ≤ 1 / 2 ∧ cr x y u ≠ 0 ∧ cr x y (g t) ≠ 0 :=
  cr_close hu (fun c hc => ⟨h1 c hc t, fun e => h.off_in hx t (hc ▸ congrArg IGBlueprint.pt e)⟩)
    (fun c hc => ⟨h2 c hc t, fun e => h.off_out hy t (hc ▸ congrArg IGBlueprint.pt e)⟩)

theorem cr_off {x y : ST1.Sphere} {u : ℂ} (h : cr x y u ≠ 0) : fac y u ≠ 0 := fun e => h (by rw [cr, e, div_zero])

/-- The transverse curve meets a strand which is close to the closed curve. -/
theorem Ring.cross (h : Ring g O) {α : ℝ → ℂ} (hα : Continuous α) {a δ ρ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hδ : 0 ≤ δ) (hclose : ∀ t ∈ Icc (-a) a, ‖α t - g t‖ ≤ δ) (T : C(unitInterval, ℂ))
    (hT : ∀ v, ‖T v - g 0‖ < ρ) (hfar : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), a / 2 ≤ |t| → ρ + δ ≤ ‖g t - g 0‖)
    (h0 : IGBlueprint.pt (T 0) ∈ O) (h1 : IGBlueprint.pt (T 1) ∉ closure O)
    (f0 : Far g (IGBlueprint.pt (T 0)) (8 * δ)) (f1 : Far g (IGBlueprint.pt (T 1)) (8 * δ)) :
    ∃ u ∈ Icc (-(a / 2)) (a / 2), ∃ v, α u = T v := by
  by_contra hno
  push Not at hno
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (2 - 2 * |t| / a))
  let β : ℝ → ℂ := fun t => g t + χ t * (α t - g t)
  have hχc : Continuous χ := by unfold χ; fun_prop
  have hβc : Continuous β := by
    have := h.cont
    unfold β; fun_prop
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => le_max_left _ _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hχout : ∀ t, a ≤ |t| → χ t = 0 := fun t ht => by
    have : 2 - 2 * |t| / a ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ ha]; linarith
    exact max_eq_left ((min_le_right _ _).trans this)
  have hχin : ∀ t, |t| ≤ a / 2 → χ t = 1 := fun t ht => by
    have : 1 ≤ 2 - 2 * |t| / a := by
      have : 2 * |t| / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
      linarith
    change max 0 (min 1 _) = 1
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hβ : ∀ t, ‖β t - g t‖ ≤ δ := fun t => by
    have e : β t - g t = χ t * (α t - g t) := by change g t + _ - g t = _; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 t)]
    by_cases ht : a ≤ |t|
    · rw [hχout t ht, zero_mul]; exact hδ
    · have := hclose t ⟨(abs_lt.mp (not_le.mp ht)).1.le, (abs_lt.mp (not_le.mp ht)).2.le⟩
      nlinarith [hχ1 t, hχ0 t, norm_nonneg (α t - g t)]
  let K := β '' Icc (-(1 / 2) : ℝ) (1 / 2)
  have hK : IsCompact K := isCompact_Icc.image hβc
  have havoid : ∀ v, ∀ w ∈ K, IGBlueprint.pt w ≠ IGBlueprint.pt (T v) := by
    rintro v _ ⟨t, ht, rfl⟩ e
    have e' : β t = T v := OnePoint.coe_injective e
    by_cases hc : a / 2 ≤ |t|
    · have h2 := hfar t ht hc
      have h3 := norm_sub_le_norm_sub_add_norm_sub (g t) (β t) (g 0)
      have h4 := hβ t
      have h5 := hT v
      rw [← e'] at h5
      rw [norm_sub_rev] at h4
      linarith
    · have hc' := (not_le.mp hc).le
      refine hno t (abs_le.mp hc') v ?_
      rw [← e']
      change _ = g t + χ t * (α t - g t)
      rw [hχin t hc']; push_cast; ring
  obtain ⟨L, hLc, hL⟩ := log_of_path hK
    ⟨fun v => (IGBlueprint.pt (T v) : ST1.Sphere), OnePoint.continuous_coe.comp T.continuous⟩ havoid
  obtain ⟨l, hl, he⟩ := h.exists_lift h0 h1
  obtain ⟨N, hN, hjump⟩ := h.jump h0 h1 hl he
  have hmem : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), β t ∈ K := fun t ht => mem_image_of_mem _ ht
  have hs := lift_small (C := Icc (-(1 / 2) : ℝ) (1 / 2)) isPreconnected_Icc
    (m := fun t => L (β t) - l t)
    (r := fun t => cr (IGBlueprint.pt (T 0)) (IGBlueprint.pt (T 1)) (β t) /
      cr (IGBlueprint.pt (T 0)) (IGBlueprint.pt (T 1)) (g t)) (c := 1)
    ((hLc.comp hβc.continuousOn hmem).sub hl.continuousOn)
    ((((fac_continuous _).comp hβc).continuousOn.div ((fac_continuous _).comp hβc).continuousOn
        fun t _ => cr_off (h.close_in h0 h1 f0 f1 (hβ t)).2.1).div
      (((fac_continuous _).comp h.cont).continuousOn.div ((fac_continuous _).comp h.cont).continuousOn
        fun t _ => cr_off (h.close_in h0 h1 f0 f1 (hβ t)).2.2)
      fun t _ => (h.close_in h0 h1 f0 f1 (hβ t)).2.2)
    (fun t _ => (h.close_in h0 h1 f0 f1 (hβ t)).1)
    (fun t ht => by
      rw [exp_sub, he t ⟨by linarith [ht.1], by linarith [ht.2]⟩, one_mul]
      exact congrArg (· / _) (hL _ (hmem t ht)))
    (s := -(1 / 2)) (t := 1 / 2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hend : ∀ t : ℝ, |t| = 1 / 2 → β t = g t := fun t ht => by
    change g t + χ t * _ = _
    rw [hχout t (by rw [ht]; exact ha')]; simp
  have b1 := hend (1 / 2) (by norm_num)
  have b2 := hend (-(1 / 2)) (by norm_num)
  have hg : g (1 / 2) = g (-(1 / 2)) := by
    have := h.period (-(1 / 2)); rw [← this]; norm_num
  have hj := hjump (-(1 / 2)) ⟨by norm_num, by norm_num⟩
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at hj
  simp only [b1, b2, hg, hj] at hs
  rw [show L (g (-(1 / 2))) - (l (-(1 / 2)) + N) - (L (g (-(1 / 2))) - l (-(1 / 2))) = -N by ring, norm_neg] at hs
  linarith

/-- **The overlapping turn and the transverse curve separate.** -/
theorem Ring.separates (h : Ring g O) {α : ℝ → ℂ} (hα : Continuous α) {a δ ρ ρ₁ : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / 2) (hδ : 0 ≤ δ) (hclose : ∀ t ∈ Icc (-a) (1 + a), ‖α t - g t‖ ≤ δ) (T : C(unitInterval, ℂ))
    (hT : ∀ v, ‖T v - g 0‖ < ρ) (hfar : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), a / 2 ≤ |t| → ρ + δ ≤ ‖g t - g 0‖)
    (h0 : IGBlueprint.pt (T 0) ∈ O) (h1 : IGBlueprint.pt (T 1) ∉ closure O)
    (f0 : Far g (IGBlueprint.pt (T 0)) (8 * δ)) (f1 : Far g (IGBlueprint.pt (T 1)) (8 * δ))
    (hρ : ρ ≤ ρ₁) (hδρ : δ ≤ ρ₁) (hg : ∀ t ∈ Icc (-a) a, ‖g t - g 0‖ ≤ ρ₁)
    (p : C(unitInterval, ST1.Sphere)) (hp0 : p 0 ∈ O) (hp1 : p 1 ∉ closure O)
    (q0 : Far g (p 0) (8 * ρ₁)) (q1 : Far g (p 1) (8 * ρ₁)) :
    ∃ s, p s ∈ IGBlueprint.pt '' (α '' Icc (-a) (1 + a) ∪ range T) := by
  by_contra hno
  push Not at hno
  obtain ⟨u₁, hu₁, v₁, e₁⟩ := h.cross hα ha ha' hδ (fun t ht => hclose t ⟨ht.1, by linarith [ht.2]⟩) T hT hfar
    h0 h1 f0 f1
  obtain ⟨u₂, hu₂, v₂, e₂⟩ := h.cross (α := fun t => α (t + 1)) (hα.comp (by fun_prop)) ha ha' hδ
    (fun t ht => by
      rw [← h.period t]; exact hclose (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩) T hT hfar h0 h1 f0 f1
  set K := α '' Icc (-a) (1 + a) ∪ range T with hKdef
  have hK : IsCompact K := (isCompact_Icc.image hα).union (isCompact_range T.continuous)
  obtain ⟨L, hLc, hL⟩ := log_of_path hK p fun s w hw e => hno s ⟨w, hw, e⟩
  obtain ⟨l, hl, he⟩ := h.exists_lift hp0 hp1
  obtain ⟨N, hN, hjump⟩ := h.jump hp0 hp1 hl he
  have hsub : ∀ t ∈ Icc u₁ (u₂ + 1), t ∈ Icc (-a) (1 + a) := fun t ht =>
    ⟨by linarith [ht.1, hu₁.1], by linarith [ht.2, hu₂.2]⟩
  have hmα : ∀ t ∈ Icc u₁ (u₂ + 1), α t ∈ K := fun t ht => Or.inl ⟨t, hsub t ht, rfl⟩
  have hmT : ∀ v, T v ∈ K := fun v => Or.inr ⟨v, rfl⟩
  have c1 : ∀ t ∈ Icc u₁ (u₂ + 1), _ := fun t ht => h.close_in hp0 hp1 q0 q1 (u := α t) (t := t)
    ((hclose t (hsub t ht)).trans hδρ)
  have c2 : ∀ v, _ := fun v => h.close_in hp0 hp1 q0 q1 (u := T v) (t := 0) ((hT v).le.trans hρ)
  have c3 : ∀ t ∈ Icc (-a) a, _ := fun t ht => h.close_in hp0 hp1 q0 q1 (u := g t) (t := 0) (hg t ht)
  have fc := fun x => (fac_continuous x)
  have s1 := lift_small (C := Icc u₁ (u₂ + 1)) isPreconnected_Icc (m := fun t => L (α t) - l t)
    (r := fun t => cr (p 0) (p 1) (α t) / cr (p 0) (p 1) (g t)) (c := 1)
    ((hLc.comp hα.continuousOn hmα).sub hl.continuousOn)
    ((((fc _).comp hα).continuousOn.div ((fc _).comp hα).continuousOn fun t ht => cr_off (c1 t ht).2.1).div
      (((fc _).comp h.cont).continuousOn.div ((fc _).comp h.cont).continuousOn fun t ht => cr_off (c1 t ht).2.2)
      fun t ht => (c1 t ht).2.2)
    (fun t ht => (c1 t ht).1)
    (fun t ht => by
      rw [exp_sub, he t ⟨by linarith [(hsub t ht).1], by linarith [(hsub t ht).2]⟩, one_mul, hL _ (hmα t ht)])
    (s := u₁) (t := u₂ + 1) ⟨le_rfl, by linarith [hu₁.2, hu₂.1]⟩ ⟨by linarith [hu₁.2, hu₂.1], le_rfl⟩
  have s2 := lift_small (C := (univ : Set unitInterval)) isPreconnected_univ (m := fun v => L (T v))
    (r := fun v => cr (p 0) (p 1) (T v) / cr (p 0) (p 1) (g 0)) (c := cr (p 0) (p 1) (g 0))
    (hLc.comp T.continuous.continuousOn fun v _ => hmT v)
    ((((fc _).comp T.continuous).continuousOn.div ((fc _).comp T.continuous).continuousOn
      fun v _ => cr_off (c2 v).2.1).div_const _)
    (fun v _ => (c2 v).1)
    (fun v _ => by rw [hL _ (hmT v), mul_div_cancel₀ _ (c2 v).2.2]) (mem_univ v₁) (mem_univ v₂)
  have s3 := lift_small (C := Icc (-a) a) isPreconnected_Icc (m := l)
    (r := fun t => cr (p 0) (p 1) (g t) / cr (p 0) (p 1) (g 0)) (c := cr (p 0) (p 1) (g 0))
    hl.continuousOn
    ((((fc _).comp h.cont).continuousOn.div ((fc _).comp h.cont).continuousOn
      fun t ht => cr_off (c3 t ht).2.1).div_const _)
    (fun t ht => (c3 t ht).1)
    (fun t ht => by
      rw [he t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_div_cancel₀ _ (c3 t ht).2.2])
    (s := u₁) (t := u₂) ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have hj := hjump u₂ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  simp only [e₁, e₂, hj] at s1
  have e : N = -((L (T v₂) - (l u₂ + N)) - (L (T v₁) - l u₁)) + (L (T v₂) - L (T v₁)) - (l u₂ - l u₁) := by ring
  have n1 := norm_sub_le (-((L (T v₂) - (l u₂ + N)) - (L (T v₁) - l u₁)) + (L (T v₂) - L (T v₁))) (l u₂ - l u₁)
  have n2 := norm_add_le (-((L (T v₂) - (l u₂ + N)) - (L (T v₁) - l u₁))) (L (T v₂) - L (T v₁))
  rw [← e] at n1
  rw [norm_neg] at n2
  linarith

end CriticalFK.P1438
