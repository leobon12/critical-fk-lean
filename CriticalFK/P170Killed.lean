import CriticalFK.P170Image
import MoT.Pf.S02_C8bb

/-! P170: the occupation integral of planar Brownian motion killed at the boundary, and its image under a
conformal map. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

variable {ρ : ℂ → ℝ} {c C : ℝ} {Φ φ : ℂ → ℂ} {V D : Set ℂ} {z : ℂ}

/-- The path moved to the start `z`. -/
def tr (z : ℂ) (w : PathC) : PathC := ⟨fun s => z + (w s - w 0), by fun_prop⟩

theorem tr_apply (z : ℂ) (w : PathC) (s : ℝ≥0) : tr z w s = z + (w s - w 0) := rfl
theorem tr_zero (z : ℂ) (w : PathC) : tr z w 0 = z := by simp [tr_apply]

theorem measurable_tr (z : ℂ) : Measurable (tr z) := measurable_path fun s =>
  measurable_const.add ((measurable_evalC s).sub (measurable_evalC 0))

/-- The pieces of the path which stay in `V`, summed over the time. -/
def occT (ρ : ℂ → ℝ) (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) (T : ℝ) (ω : PathC) : ℝ≥0∞ :=
  ∫⁻ b in {b : ℝ | b ∈ Ioo 0 T ∧ Stay V (b.toNNReal, ω)}, ENNReal.ofReal (ρ (ω b.toNNReal)) * H (b.toNNReal, stopC b.toNNReal ω)

theorem measurableSet_stayT (hV : IsOpen V) (T : ℝ) (ω : PathC) :
    MeasurableSet {b : ℝ | b ∈ Ioo 0 T ∧ Stay V (b.toNNReal, ω)} :=
  measurableSet_Ioo.inter (((isOpen_stay hV).preimage (by fun_prop : Continuous fun b : ℝ => (b.toNNReal, ω))).measurableSet)

theorem stopC_joint : Measurable fun p : ℝ≥0 × PathC => stopC p.1 p.2 := measurable_path fun s =>
  measurable_eval2.comp (measurable_snd.prodMk (measurable_const.min measurable_fst))

theorem measurable_occT (hρ : Continuous ρ) (hV : IsOpen V) {H : ℝ≥0 × PathC → ℝ≥0∞} (hH : Measurable H) (T : ℝ) :
    Measurable (occT ρ V H T) := by
  have p1 : Measurable fun q : PathC × ℝ => (q.2.toNNReal, q.1) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have m1 : Measurable fun q : PathC × ℝ => ENNReal.ofReal (ρ (q.1 q.2.toNNReal)) * H (q.2.toNNReal, stopC q.2.toNNReal q.1) :=
    (ENNReal.measurable_ofReal.comp (hρ.measurable.comp (measurable_eval2.comp (measurable_fst.prodMk
      (measurable_real_toNNReal.comp measurable_snd))))).mul
      (hH.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk (stopC_joint.comp p1)))
  let A : Set (PathC × ℝ) := {q | q.2 ∈ Ioo 0 T ∧ Stay V (q.2.toNNReal, q.1)}
  have hA : MeasurableSet A := (measurable_snd measurableSet_Ioo).inter (p1 (measurable_stay hV))
  have e : occT ρ V H T = fun ω => ∫⁻ b, A.indicator (fun q => ENNReal.ofReal (ρ (q.1 q.2.toNNReal)) *
      H (q.2.toNNReal, stopC q.2.toNNReal q.1)) (ω, b) := by
    funext ω
    rw [occT, ← lintegral_indicator (measurableSet_stayT hV T ω)]
    rfl
  rw [e]
  exact (m1.indicator hA).lintegral_prod_right' (ν := volume)

theorem occT_mono (ρ : ℂ → ℝ) (V : Set ℂ) (H : ℝ≥0 × PathC → ℝ≥0∞) (ω : PathC) {T T' : ℝ} (h : T ≤ T') :
    occT ρ V H T ω ≤ occT ρ V H T' ω :=
  lintegral_mono_set fun _ hb => ⟨⟨hb.1.1, hb.1.2.trans_le h⟩, hb.2⟩

/-- **The change of clock on one path.** `Z` is a path which follows the image up to the time `T`. -/
theorem change_clock (h : Weight ρ c C) (hΦ : Continuous Φ) (hV : IsOpen V) (hVD : closure V ⊆ D) (hi : InjOn φ D)
    (hΦφ : ∀ w ∈ closure V, Φ w = φ w) (H : ℝ≥0 × PathC → ℝ≥0∞) {ω Z : PathC} (h0 : ω 0 ∈ V) {T S : ℝ≥0}
    (hST : S ≤ T) (hS1 : ∀ s < S, ω s ∈ V) (hS2 : S < T → ω S ∉ V)
    (hZ : ∀ t ≤ S, Z (ck ρ ω t).toNNReal = Φ (ω t)) :
    occT (fun _ => 1) (φ '' V) H (c * T) Z ≤
        occT ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) T ω ∧
      occT ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) T ω ≤
        occT (fun _ => 1) (φ '' V) H (C * T + 1) Z := by
  -- facts on the time `S`
  have hScl : ω S ∈ closure V := by
    rcases eq_or_ne S 0 with rfl | hS0
    · exact subset_closure h0
    · have ht : Tendsto (fun s : ℝ≥0 => ω s) (𝓝[<] S) (𝓝 (ω S)) := (ω.continuous.tendsto S).mono_left nhdsWithin_le_nhds
      have : NeBot (𝓝[<] S) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hS0⟩
      exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => hS1 s hs)
  have hcl (s : ℝ≥0) (hs : s ≤ S) : ω s ∈ closure V := by
    rcases hs.lt_or_eq with h1 | rfl
    · exact subset_closure (hS1 s h1)
    · exact hScl
  -- before the exit the times correspond
  have hle (b : ℝ≥0) (hb : b < T) (hst : Stay V (b, ω)) : b ≤ S := by
    by_contra hn
    push Not at hn
    exact hS2 (hn.trans hb) (hst S hn.le)
  let θ : ℝ → ℝ := fun b => ck ρ ω b.toNNReal
  let A : Set ℝ := {b : ℝ | b ∈ Ioo 0 (T : ℝ) ∧ Stay V (b.toNNReal, ω)}
  have hA : MeasurableSet A := measurableSet_stayT hV T ω
  have hd (b : ℝ) (hb : b ∈ A) : HasDerivWithinAt θ (ρ (ω b.toNNReal)) A b := by
    have hc := path_cont h.cont ω
    have h1 : HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, ρ (ω r.toNNReal)) (ρ (ω b.toNNReal)) b :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine (h1.hasDerivWithinAt (s := A)).congr (fun x hx => ?_) ?_
    · simp only [θ, ck, Real.coe_toNNReal x hx.1.1.le]
    · simp only [θ, ck, Real.coe_toNNReal b hb.1.1.le]
  have hm : MonotoneOn θ A := fun x _ y _ hxy => (ck_mono h ω).monotone (Real.toNNReal_le_toNNReal hxy)
  have key : occT ρ V (fun p => H ((ck ρ p.2 p.1).toNNReal, im Φ ρ p.2)) T ω =
      ∫⁻ x in θ '' A, H (x.toNNReal, stopC x.toNNReal Z) := by
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hA hd hm]
    refine setLIntegral_congr_fun hA fun b hb => ?_
    have hbT : b.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal b hb.1.1.le]; exact hb.1.2
    have hbS := hle _ hbT hb.2
    beta_reduce
    congr 2
    have e1 : ck ρ (stopC b.toNNReal ω) b.toNNReal = ck ρ ω b.toNNReal :=
      ck_congr fun s hs => by rw [stopC_apply, min_eq_left hs]
    refine Prod.ext (by simp only [e1, θ]) ?_
    simp only [θ]
    rw [im_stop h hΦ]
    refine ContinuousMap.ext fun s => ?_
    rw [stopC_apply, stopC_apply]
    set s' := min s (ck ρ ω b.toNNReal).toNNReal with hs'
    have h2 : (s' : ℝ) ≤ ck ρ ω b.toNNReal := by
      rw [← Real.coe_toNNReal _ (ck_nonneg h ω b.toNNReal)]; exact NNReal.coe_le_coe.2 (min_le_right _ _)
    have h3 : ick ρ ω s' ≤ S := ((ick_le_iff h ω _ _).2 h2).trans hbS
    have h4 := hZ _ h3
    rw [ck_ick h, Real.toNNReal_coe] at h4
    rw [h4, im_apply h hΦ]
  -- the pieces correspond
  have hcT (b : ℝ≥0) : c * b ≤ ck ρ ω b := ck_lower h ω b
  have hCT (b : ℝ≥0) (hb : b ≤ T) : ck ρ ω b ≤ C * T := by
    have hc := path_cont h.cont ω
    have h2 : ∫ r in (0 : ℝ)..b, ρ (ω r.toNNReal) ≤ ∫ _ in (0 : ℝ)..b, C :=
      intervalIntegral.integral_mono_on b.coe_nonneg (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun r _ => (h.mem _).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have hC0 : 0 ≤ C := h.pos.le.trans ((h.mem 0).1.trans (h.mem 0).2)
    have := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hb) hC0
    simp only [ck]; linarith
  have sub1 : θ '' A ⊆ {x : ℝ | x ∈ Ioo 0 (C * T + 1) ∧ Stay (φ '' V) (x.toNNReal, Z)} := by
    rintro _ ⟨b, hb, rfl⟩
    have hbT : b.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal b hb.1.1.le]; exact hb.1.2
    have hbS := hle _ hbT hb.2
    have hb0 : 0 < b.toNNReal := Real.toNNReal_pos.2 hb.1.1
    refine ⟨⟨(mul_pos h.pos (NNReal.coe_pos.2 hb0)).trans_le (hcT _), by
      have := hCT _ hbT.le; simp only [θ]; linarith⟩, fun s hs => ?_⟩
    have h2 : (s : ℝ) ≤ ck ρ ω b.toNNReal := by
      rw [← Real.coe_toNNReal _ (ck_nonneg h ω b.toNNReal)]; exact NNReal.coe_le_coe.2 hs
    have h3 : ick ρ ω s ≤ b.toNNReal := (ick_le_iff h ω _ _).2 h2
    have h4 := hZ _ (h3.trans hbS)
    rw [ck_ick h, Real.toNNReal_coe] at h4
    have h5 := hb.2 _ h3
    simp only
    rw [h4, hΦφ _ (subset_closure h5)]
    exact mem_image_of_mem φ h5
  have sub2 : {x : ℝ | x ∈ Ioo 0 (c * T) ∧ Stay (φ '' V) (x.toNNReal, Z)} ⊆ θ '' A := by
    rintro x ⟨hx, hst⟩
    set b := ick ρ ω x.toNNReal with hb
    have hbx : ck ρ ω b = x := by rw [hb, ck_ick h, Real.coe_toNNReal x hx.1.le]
    have hbT : b < T := by
      rw [← (ck_mono h ω).lt_iff_lt, hbx]; exact hx.2.trans_le (hcT T)
    have hb0 : 0 < b := by
      rw [← (ck_mono h ω).lt_iff_lt, hbx, ck_zero]; exact hx.1
    have hbS : b < S ∨ S = T := by
      by_contra hn
      push Not at hn
      have h1 : S < T := lt_of_le_of_ne hST hn.2
      have h2 : (ck ρ ω S).toNNReal ≤ x.toNNReal := by
        refine Real.toNNReal_le_toNNReal ?_
        rw [← hbx]; exact (ck_mono h ω).monotone hn.1
      obtain ⟨y, hy, hye⟩ := hst _ h2
      simp only at hye
      rw [hZ S le_rfl, hΦφ _ hScl] at hye
      have := hi (hVD (subset_closure hy)) (hVD hScl) hye
      exact hS2 h1 (this ▸ hy)
    have hbS' : b < S := hbS.elim id fun e => e ▸ hbT
    refine ⟨b, ⟨⟨NNReal.coe_pos.2 hb0, NNReal.coe_lt_coe.2 hbT⟩, fun s hs => ?_⟩, ?_⟩
    · simp only [Real.toNNReal_coe] at hs
      exact hS1 s (hs.trans_lt hbS')
    · simp only [θ, Real.toNNReal_coe]; exact hbx
  have hone (T' : ℝ) : occT (fun _ => 1) (φ '' V) H T' Z =
      ∫⁻ x in {x : ℝ | x ∈ Ioo 0 T' ∧ Stay (φ '' V) (x.toNNReal, Z)}, H (x.toNNReal, stopC x.toNNReal Z) := by
    simp only [occT, ENNReal.ofReal_one, one_mul]
  rw [key, hone, hone]
  exact ⟨lintegral_mono_set sub2, lintegral_mono_set sub1⟩

end CriticalFK.P170
