import CriticalFK.P615Outer
import IGBlueprint.Lib.N30_1FinKoebeReflect

/-! P615, charts 3: the outer chart is injective up to the inner circle; the full chart. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49 LQGMetric.JordanMap InteractingSLE.WangWu
open ST3 (Loop loopInterior)

/-- A map of a ring into the disk which sends the inner circle to the unit circle is injective there. -/
theorem injOn_low {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {f : ℂ → ℂ} (fd : DifferentiableOn ℂ f (ring r))
    (fc : ContinuousOn f (cring r)) (fi : InjOn f (ring r)) (fb : ∀ z ∈ ring r, f z ∈ ball (0 : ℂ) 1 \ {0})
    (fl : MapsTo f (sphere 0 r) (sphere 0 1)) : InjOn f (sphere 0 r) := by
  have rne : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hn : ∀ ζ : ℂ, ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := fun ζ => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
  have hq : 1 < r⁻¹ := (one_lt_inv₀ r0).2 r1
  have hm : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < r⁻¹ → (r : ℂ) * ζ ∈ ring r := fun ζ h1 h2 => by
    refine ⟨?_, ?_⟩ <;> rw [hn]
    · nlinarith
    · calc r * ‖ζ‖ < r * r⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ r0.ne'
  set K : Set ℂ := {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r⁻¹} with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  have hmK : MapsTo (fun ζ : ℂ => (r : ℂ) * ζ) K (cring r) := fun ζ h => by
    refine ⟨?_, ?_⟩ <;> show _ <;> rw [hn]
    · nlinarith [h.1]
    · calc r * ‖ζ‖ ≤ r * r⁻¹ := by gcongr; exact h.2
        _ = 1 := mul_inv_cancel₀ r0.ne'
  have hFc : ContinuousOn (fun ζ : ℂ => f (r * ζ)) K := fc.comp (by fun_prop) hmK
  have hu0 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < r⁻¹ → f (r * ζ) ≠ 0 := fun ζ h1 h2 => (fb _ (hm ζ h1 h2)).2
  have hu1 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < r⁻¹ → ‖f (r * ζ)‖ < 1 := fun ζ h1 h2 => by simpa using (fb _ (hm ζ h1 h2)).1
  have hs1 : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖f (r * ζ)‖ = 1 := fun ζ h => by
    have : f (r * ζ) ∈ sphere (0 : ℂ) 1 := fl (by rw [mem_sphere_zero_iff_norm, hn, h, mul_one])
    simpa using this
  obtain ⟨v, hv, hvi, hvu, -⟩ := Lib.N30_1FinKoebe.goalReflect r⁻¹ (fun ζ => (f (r * ζ))⁻¹) 0 1 hq one_pos
    ((fd.comp (by fun_prop) fun ζ h => hm ζ h.1 h.2).inv fun ζ h => hu0 ζ h.1 h.2)
    (fun x hx y hy e => mul_left_cancel₀ rne (fi (hm x hx.1 hx.2) (hm y hy.1 hy.2) (inv_injective e)))
    (fun ζ h => by
      rw [sub_zero, norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 (hu0 ζ h.1 h.2))).2 (hu1 ζ h.1 h.2))
    (fun ε hε => by
      -- uniform continuity of the norm on the compact ring
      by_contra hcon
      push Not at hcon
      have hT : IsCompact (K ∩ {ζ | (1 + ε)⁻¹ ≥ ‖f (r * ζ)‖}) := by
        have h1 := hFc.norm.preimage_isClosed_of_isClosed hKc.isClosed (isClosed_Iic (a := (1 + ε)⁻¹))
        exact hKc.of_isClosed_subset h1 inter_subset_left
      have hne : ∀ s > 1, ∃ ζ ∈ K ∩ {ζ | (1 + ε)⁻¹ ≥ ‖f (r * ζ)‖}, ‖ζ‖ < s := by
        intro s hs
        obtain ⟨ζ, h1, h2⟩ := hcon (min s r⁻¹) (lt_min hs hq)
        have h3 : ‖ζ‖ < r⁻¹ := h1.2.trans_le (min_le_right _ _)
        refine ⟨ζ, ⟨⟨h1.1.le, h3.le⟩, ?_⟩, h1.2.trans_le (min_le_left _ _)⟩
        rw [sub_zero, norm_inv] at h2
        have := inv_anti₀ (by positivity) h2
        rwa [inv_inv] at this
      obtain ⟨ζ₀, h0, -⟩ := hne 2 (by norm_num)
      obtain ⟨w, hw, hmin⟩ := hT.exists_isMinOn ⟨ζ₀, h0⟩ continuous_norm.continuousOn
      have hw1 : ‖w‖ = 1 := by
        refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_) hw.1.1
        obtain ⟨ζ, h1, h2⟩ := hne s hs
        exact (hmin h1).trans h2.le
      have h2 := hw.2
      rw [mem_ofPred_eq, hs1 w hw1] at h2
      exact absurd h2 (not_le.2 (inv_lt_one_of_one_lt₀ (by linarith))))
  -- on the circle the continuation is the inverse of the boundary value
  have key : ∀ ζ : ℂ, ‖ζ‖ = 1 → v ζ = (f (r * ζ))⁻¹ := by
    intro ζ hζ
    have hmem : ζ ∈ closure {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < r⁻¹} := by
      have hc : Continuous fun e : ℝ => ((1 + e : ℝ) : ℂ) * ζ := by fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [add_zero, Complex.ofReal_one, one_mul] at ht
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hq)] with e he
      have h1 : ‖((1 + e : ℝ) : ℂ) * ζ‖ = 1 + e := by
        rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [he.1])]
      exact ⟨by rw [h1]; linarith [he.1], by rw [h1]; linarith [he.2]⟩
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hζK : ζ ∈ K := ⟨hζ.ge, by rw [hζ]; exact hq.le⟩
    have h1 : Tendsto (fun x : ℂ => (f (r * x))⁻¹) (𝓝[{x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < r⁻¹}] ζ) (𝓝 (f (r * ζ))⁻¹) := by
      refine Tendsto.inv₀ ((hFc ζ hζK).mono fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      rw [← norm_pos_iff, hs1 ζ hζ]; exact one_pos
    have hO : ζ ∈ {x : ℂ | r⁻¹⁻¹ < ‖x‖ ∧ ‖x‖ < r⁻¹} := ⟨by rw [inv_inv, hζ]; exact r1, by rw [hζ]; exact hq⟩
    have hOo : IsOpen {x : ℂ | r⁻¹⁻¹ < ‖x‖ ∧ ‖x‖ < r⁻¹} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have h2 : Tendsto v (𝓝[{x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < r⁻¹}] ζ) (𝓝 (v ζ)) :=
      (hv.continuousOn.continuousAt (hOo.mem_nhds hO)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [self_mem_nhdsWithin] with x hx using hvu hx
  intro x hx y hy e
  have hx' : ‖(r : ℂ)⁻¹ * x‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg r0.le, mem_sphere_zero_iff_norm.1 hx, inv_mul_cancel₀ r0.ne']
  have hy' : ‖(r : ℂ)⁻¹ * y‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg r0.le, mem_sphere_zero_iff_norm.1 hy, inv_mul_cancel₀ r0.ne']
  have hin : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ∈ {x : ℂ | r⁻¹⁻¹ < ‖x‖ ∧ ‖x‖ < r⁻¹} := fun ζ h =>
    ⟨by rw [inv_inv, h]; exact r1, by rw [h]; exact hq⟩
  have h1 := hvi (hin _ hx') (hin _ hy') (by rw [key _ hx', key _ hy', mul_inv_cancel_left₀ rne, mul_inv_cancel_left₀ rne, e])
  exact mul_left_cancel₀ (inv_ne_zero rne) h1

/-- **The chart of the outside in the disk.** -/
theorem exists_outer {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) {p : ℂ}
    (hpL : p ∈ flat L.trace) : ∃ r a, FullChart r (outside pWin L) (flat L.trace) p a := by
  have hp : pole ∉ L.trace := fun h => by
    obtain ⟨z, -, e⟩ := hsub h; exact OnePoint.coe_ne_infty _ e
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by rw [← flat_interior hs hp]; exact h0
  have hΓ : P39.planeTrace L ⊆ ball 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hsub hz
    rw [points_ringWin] at hw
    rw [← OnePoint.coe_injective e]; simpa using hw.2
  obtain ⟨r, r0, r1, f, fd, fc, fi, fU, fL, fl⟩ := ring_between hJ h0' hΓ
  have hU : outside pWin L = (ball 0 1 \ {0}) ∩ jordanOut (P39.planeTrace L) := by
    rw [outside, points_ringWin, ring_zero, flat_outer hs hp]
  have fU' : ∀ z ∈ ring r, f z ∈ (ball (0 : ℂ) 1 \ {0}) ∩ jordanOut (P39.planeTrace L) := fun z hz => by
    rw [← fU]; exact mem_image_of_mem f hz
  have hri : InjOn f (sphere 0 r) := injOn_low r0 r1 fd fc (fi.mono subset_union_left)
    (fun z hz => (fU' z hz).1) fl
  -- every point of the unit circle is hit
  have hcr : IsCompact (cring r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  have hon : SurjOn f (sphere 0 r) (sphere 0 1) := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxo : x ∈ jordanOut (P39.planeTrace L) := by
      have hc : IsPreconnected {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = t * x} := by
        have : {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = t * x} = (fun t : ℝ => (t : ℂ) * x) '' Ici 1 := by
          ext z; simp [eq_comm]
        rw [this]; exact isPreconnected_Ici.image _ (by fun_prop)
      have hn : ∀ t : ℝ, 1 ≤ t → ‖(t : ℂ) * x‖ = t := fun t ht => by
        rw [norm_mul, hx1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hd : Disjoint {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = t * x} (P39.planeTrace L) := disjoint_left.2 (by
        rintro _ ⟨t, ht, rfl⟩ h
        have := hΓ h; rw [mem_ball_zero_iff, hn t ht] at this; linarith)
      rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hc hd with h | h
      · exfalso
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 ((JordanSides hJ).2.2.1.subset h)
        have h1 := hC _ ⟨max C 1 + 1, by linarith [le_max_right C 1], rfl⟩
        rw [hn _ (by linarith [le_max_right C 1])] at h1
        linarith [le_max_left C 1]
      · exact h ⟨1, le_rfl, by simp⟩
    have h1 : x ∈ closure (f '' ring r) := by
      rw [fU, inter_comm]
      refine (isOpen_jordanOut hJ).inter_closure ⟨hxo, ?_⟩
      have h2 : x ∈ closure (ring 0) := by
        have hc : Continuous fun e : ℝ => ((1 - e : ℝ) : ℂ) * x := by fun_prop
        have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simp only [sub_zero, Complex.ofReal_one, one_mul] at ht
        refine mem_closure_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with e he
        have h1 : ‖((1 - e : ℝ) : ℂ) * x‖ = 1 - e := by
          rw [norm_mul, hx1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [he.2])]
        exact ⟨by rw [h1]; linarith [he.2], by rw [h1]; linarith [he.1]⟩
      rwa [ring_zero] at h2
    have h2 : closure (f '' ring r) ⊆ f '' cring r :=
      closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩) (hcr.image_of_continuousOn fc).isClosed
    obtain ⟨z, hz, e⟩ := h2 h1
    refine ⟨z, ?_, e⟩
    rw [mem_sphere_zero_iff_norm]
    by_contra hne
    have hz1 : r < ‖z‖ := lt_of_le_of_ne hz.1 (Ne.symm hne)
    rcases eq_or_lt_of_le hz.2 with h | h
    · have := hΓ (fL ▸ mem_image_of_mem f h : f z ∈ _)
      rw [e, mem_ball_zero_iff, hx1] at this; exact lt_irrefl _ this
    · have := (fU' z ⟨hz1, h⟩).1.1
      rw [e, mem_ball_zero_iff, hx1] at this; exact lt_irrefl _ this
  have hsub1 : ring r ∪ S04.boundaryCircle ⊆ cring r := by
    rw [ring_union_circle r1]; exact fun z hz => ⟨hz.1.le, hz.2⟩
  obtain ⟨c, hc, h⟩ := turn_chart ⟨r0.le, r1⟩ fd (fc.mono hsub1) fi (fU.trans hU.symm) fL hpL
  have hcn : ∀ z : ℂ, ‖c * z‖ = ‖z‖ := fun z => by rw [norm_mul, hc, one_mul]
  have hc0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc]; exact one_pos)
  have hrot : BijOn (fun u => c * u) (sphere 0 r) (sphere 0 r) := by
    refine ⟨fun z hz => by rw [mem_sphere_zero_iff_norm, hcn]; simpa using hz, (mul_right_injective₀ hc0).injOn, fun z hz => ⟨c⁻¹ * z, ?_, by field_simp⟩⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hc, inv_one, one_mul]; simpa using hz
  exact ⟨r, _, h, r0, fc.comp (by fun_prop) fun z hz => by
    show r ≤ ‖c * z‖ ∧ ‖c * z‖ ≤ 1; rw [hcn]; exact hz, (BijOn.mk fl hri hon).comp hrot⟩

end CriticalFK.P615
