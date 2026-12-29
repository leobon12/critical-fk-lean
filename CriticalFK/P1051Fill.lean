import CriticalFK.P1051Outer

/-! P1051, 4: every simple loop around 0 in the disk has an inverted chart at each root, and it reads the cut. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P1051
open S49 ST3 P615 P938 LQGMetric.JordanMap InteractingSLE.WangWu

/-- The inverse of a chart, continued as a cone. -/
def cone (r : ℝ) (a : ℂ → ℂ) (u : ℂ) : ℂ := (min (‖u‖ / r) 1 : ℝ) * (a ((max ‖u‖ r / ‖u‖ : ℝ) * u))⁻¹

theorem cone_high {r : ℝ} (r0 : 0 < r) (a : ℂ → ℂ) {u : ℂ} (hu : r ≤ ‖u‖) : cone r a u = (a u)⁻¹ := by
  have h0 : 0 < ‖u‖ := r0.trans_le hu
  rw [cone, max_eq_left hu, div_self h0.ne', min_eq_right ((one_le_div r0).2 hu)]; simp

theorem cone_scale {r : ℝ} (r0 : 0 < r) (a : ℂ → ℂ) (v : ℂ) (s : Icc (0 : ℝ) 1) (hv : ‖v‖ ≤ 1) :
    cone r a ((s : ℝ) * (r * v)) = (s : ℝ) * cone r a (r * v) := by
  obtain ⟨s, hs0, hs1⟩ := s
  show cone r a ((s : ℂ) * (r * v)) = (s : ℂ) * cone r a (r * v)
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [cone, r0.le]
  rcases hs0.eq_or_lt with rfl | hs
  · simp [cone]
  have n0 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have e1 : ‖(r : ℂ) * v‖ = r * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
  have e2 : ‖(s : ℂ) * (r * v)‖ = s * (r * ‖v‖) := by rw [norm_mul, e1, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h1 : r * ‖v‖ ≤ r := mul_le_of_le_one_right r0.le hv
  have h2 : s * (r * ‖v‖) ≤ r := (mul_le_of_le_one_left (by positivity) hs1).trans h1
  have f1 : (r / (s * (r * ‖v‖)) : ℝ) * ((s : ℂ) * (r * v)) = (r / (r * ‖v‖) : ℝ) * (r * v) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
    push_cast; field_simp
  rw [cone, cone, e1, e2, max_eq_right h1, max_eq_right h2, f1, min_eq_left ((div_le_one r0).2 h1), min_eq_left ((div_le_one r0).2 h2)]
  push_cast; ring

section
variable {r : ℝ} {L : Loop} {p : ℂ} {a : ℂ → ℂ}

theorem full_norm (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) {z : ℂ} (h1 : r < ‖z‖) (h2 : ‖z‖ ≤ 1) :
    0 < ‖a z‖ ∧ ‖a z‖ < 1 := by
  have hz : z ∈ ring r ∪ S04.boundaryCircle := (mem_edge H.radius.2).2 ⟨h1, h2⟩
  have : a z ∈ ring 0 := by
    rw [← points_ringWin]
    rcases hz with hz | hz
    · exact (H.image ▸ mem_image_of_mem a hz : a z ∈ outside pWin L).1
    · have hm : a z ∈ flat L.trace := H.edge ▸ mem_image_of_mem a hz
      obtain ⟨w, hw, he⟩ := hsub hm
      rwa [← OnePoint.coe_injective he]
  exact this

theorem full_ne (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) {z : ℂ} (hz : z ∈ cring r) : a z ≠ 0 := by
  rcases hz.1.eq_or_lt with h | h
  · have : ‖a z‖ = 1 := by simpa using H.low.mapsTo (show z ∈ sphere (0 : ℂ) r by simpa using h.symm)
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  · exact norm_pos_iff.1 (full_norm hsub H h hz.2).1

theorem cone_low (H : FullChart r (outside pWin L) (flat L.trace) p a) {u : ℂ} (hu : ‖u‖ ≤ r) : ‖cone r a u‖ = ‖u‖ / r := by
  have r0 := H.pos
  rcases eq_or_ne u 0 with rfl | h0
  · simp [cone, r0.le]
  have n0 : 0 < ‖u‖ := norm_pos_iff.2 h0
  have : ‖a ((max ‖u‖ r / ‖u‖ : ℝ) * u)‖ = 1 := by
    have hm : ((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) * u ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), max_eq_right hu]
      field_simp
    simpa using H.low.mapsTo hm
  rw [cone, norm_mul, norm_inv, this, inv_one, mul_one, Complex.norm_real, min_eq_left ((div_le_one r0).2 hu), Real.norm_of_nonneg (by positivity)]

theorem cone_cont (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) : ContinuousOn (cone r a) Kc := by
  have r0 := H.pos
  intro u hu
  rcases eq_or_ne u 0 with rfl | h0
  · have e0 : cone r a 0 = 0 := by simp [cone, r0.le]
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, e0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun u : ℂ => ‖u‖ / r) (𝓝 0) (𝓝 0) := by
      have : Continuous fun u : ℂ => ‖u‖ / r := by fun_prop
      simpa using this.tendsto 0
    refine h1.congr' ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) r0] with u hu
    exact (cone_low H (mem_ball_zero_iff.1 hu).le).symm
  · have n0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hP : ContinuousAt (fun u : ℂ => ((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) * u) u :=
      (Complex.continuous_ofReal.continuousAt.comp (f := fun u : ℂ => max ‖u‖ r / ‖u‖)
        ((continuous_norm.max continuous_const).continuousAt.div continuous_norm.continuousAt n0)).mul continuousAt_id
    have hM : ∀ w ∈ Kc \ {0}, ((max ‖w‖ r / ‖w‖ : ℝ) : ℂ) * w ∈ cring r := by
      rintro w ⟨hw, hw0⟩
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have e : ‖((max ‖w‖ r / ‖w‖ : ℝ) : ℂ) * w‖ = max ‖w‖ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
      exact ⟨by rw [e]; exact le_max_right _ _, by rw [e]; exact max_le (mem_closedBall_zero_iff.1 hw) H.radius.2.le⟩
    have hw : ContinuousWithinAt (cone r a) (Kc \ {0}) u := by
      have h1 : ContinuousWithinAt (fun u : ℂ => a (((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) * u)) (Kc \ {0}) u :=
        ContinuousWithinAt.comp (t := cring r) (H.full _ (hM u ⟨hu, h0⟩)) hP.continuousWithinAt hM
      have h2 : Continuous fun u : ℂ => ((min (‖u‖ / r) 1 : ℝ) : ℂ) := by fun_prop
      exact h2.continuousWithinAt.mul (h1.inv₀ (full_ne hsub H (hM u ⟨hu, h0⟩)))
    exact hw.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)))

theorem cone_inj (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) : InjOn (cone r a) Kc := by
  have r0 := H.pos
  have hi := P612.full_outer_inj hsub H
  have hb : ∀ u ∈ Kc, r < ‖u‖ → 1 < ‖cone r a u‖ := fun u hu h => by
    rw [cone_high r0 a h.le, norm_inv]
    have := full_norm hsub H h (mem_closedBall_zero_iff.1 hu)
    exact (one_lt_inv₀ this.1).2 this.2
  have hs : ∀ u, ‖u‖ ≤ r → ‖cone r a u‖ ≤ 1 := fun u h => by rw [cone_low H h]; exact (div_le_one r0).2 h
  intro u hu v hv e
  rcases le_or_gt ‖u‖ r with h1 | h1 <;> rcases le_or_gt ‖v‖ r with h2 | h2
  · have hn : ‖u‖ = ‖v‖ := by
      have := congrArg norm e
      rw [cone_low H h1, cone_low H h2] at this
      exact (div_left_inj' r0.ne').1 this
    rcases eq_or_ne u 0 with rfl | h0
    · rw [norm_zero] at hn; exact (norm_eq_zero.1 hn.symm).symm
    · have n0 : 0 < ‖u‖ := norm_pos_iff.2 h0
      rw [cone, cone, ← hn] at e
      have hk : ((min (‖u‖ / r) 1 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < min (‖u‖ / r) 1 := lt_min (by positivity) one_pos
        exact_mod_cast this.ne'
      have hk' : ((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) ≠ 0 := by
        have : 0 < max ‖u‖ r / ‖u‖ := by positivity
        exact_mod_cast this.ne'
      have hm : ∀ w : ℂ, ‖w‖ = ‖u‖ → ((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) * w ∈ cring r := fun w hw => by
        have e : ‖((max ‖u‖ r / ‖u‖ : ℝ) : ℂ) * w‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hw, max_eq_right h1]; field_simp
        exact ⟨e.ge, e.trans_le H.radius.2.le⟩
      exact mul_left_cancel₀ hk' (hi (hm u rfl) (hm v hn.symm) (inv_injective (mul_left_cancel₀ hk e)))
  · exact absurd (hb v hv h2) (not_lt.2 (e ▸ hs u h1))
  · exact absurd (hb u hu h1) (not_lt.2 (e ▸ hs v h2))
  · rw [cone_high r0 a h1.le, cone_high r0 a h2.le] at e
    exact hi ⟨h1.le, mem_closedBall_zero_iff.1 hu⟩ ⟨h2.le, mem_closedBall_zero_iff.1 hv⟩ (inv_injective e)

/-- The inverted chart of a full chart. -/
def coneC (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) : Cmap := ofOn _ (cone_cont hsub H)

theorem ev_cone (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) {z : ℂ} (hz : z ∈ Kc) :
    ev (coneC hsub H) z = cone r a z := by rw [ev_ext _ hz]; exact ext_ofOn _ hz

theorem cone_graph (hsub : L.trace ⊆ pt '' points pWin) (H : FullChart r (outside pWin L) (flat L.trace) p a) {q : ℂ} (hq : ‖q‖ = r) (hq1 : a q = 1) :
    ((P792.flipLoop L, p⁻¹), (q, coneC hsub H)) ∈ graphO := by
  have r0 := H.pos
  have r1 := H.radius.2
  have hK : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ Kc := fun z hz => mem_closedBall_zero_iff.2 hz
  have hrv : ∀ v : ℂ, ‖(r : ℂ) * v‖ = r * ‖v‖ := fun v => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ev (coneC hsub H) z = (a z)⁻¹ ∧ a z ≠ 0 := fun z hz =>
    ⟨by rw [ev_cone hsub H (hK z hz.le), cone_high r0 a (by rw [hz]; exact r1.le)], full_ne hsub H ⟨by rw [hz]; exact r1.le, hz.le⟩⟩
  refine ⟨⟨hq ▸ r0, hq ▸ r1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v e
    exact Subtype.ext (cone_inj hsub H u.2 v.2 e)
  · intro s hs
    change ‖q‖ < s at hs
    rw [hq] at hs
    have hsr : ring s ⊆ ring r := fun z hz => ⟨hs.trans hz.1, hz.2⟩
    refine ((H.hol.mono hsr).inv fun z hz => full_ne hsub H ⟨(hsr hz).1.le, hz.2.le⟩).congr fun z hz => ?_
    exact (ext_ofOn (cone_cont hsub H) (hK z hz.2.le)).trans (cone_high r0 a (hsr hz).1.le)
  · show ev (coneC hsub H) q = 1
    rw [ev_cone hsub H (hK q (hq.trans_le r1.le)), cone_high r0 a hq.ge, hq1, inv_one]
  · show ev (coneC hsub H) 1 = p⁻¹
    rw [(hcirc 1 (by simp)).1, H.root]
  · intro v s hv
    show ev (coneC hsub H) ((s : ℝ) * (‖q‖ * v)) = (s : ℝ) * ev (coneC hsub H) (‖q‖ * v)
    rw [hq]
    have h1 : ‖(r : ℂ) * v‖ ≤ 1 := by rw [hrv]; nlinarith [norm_nonneg v]
    have h2 : ‖((s : ℝ) : ℂ) * (r * v)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans h1
    rw [ev_cone hsub H (hK _ h1), ev_cone hsub H (hK _ h2)]
    exact cone_scale r0 a v s hv
  · intro v hv
    show ‖ev (coneC hsub H) (‖q‖ * v)‖ = 1
    have h1 : ‖(r : ℂ) * v‖ = r := by rw [hrv, hv, mul_one]
    rw [hq, ev_cone hsub H (hK _ (h1.trans_le r1.le)), cone_low H h1.le, h1, div_self r0.ne']
  · intro s hs
    have h1 := hcirc s hs
    rw [ev_mk _ s.2] at h1
    show pt (coneC hsub H s) ∈ (P792.flipLoop L).trace
    rw [show coneC hsub H s = (a s)⁻¹ from h1.1, ← P792.ih_pt h1.2, P792.mem_flip]
    exact (H.edge ▸ mem_image_of_mem a hs : a s ∈ flat L.trace)
  · intro x hx
    rw [← P792.ih_ih x, P792.mem_flip] at hx
    obtain ⟨w, hw, he⟩ := hsub hx
    have hwL : w ∈ flat L.trace := by show pt w ∈ L.trace; rw [he]; exact hx
    rw [← H.edge] at hwL
    obtain ⟨z, hz, rfl⟩ := hwL
    have h1 := hcirc z hz
    refine ⟨⟨z, hK z (show ‖z‖ = 1 from hz).le⟩, hz, ?_⟩
    show pt (coneC hsub H ⟨z, _⟩) = x
    rw [← ev_mk _ (hK z (show ‖z‖ = 1 from hz).le), h1.1, ← P792.ih_pt h1.2, he, P792.ih_ih]

end

/-- **The cut has the inverted chart.** `a` is the chart of the outside, `q` the place of the outer root. -/
theorem outer_read {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) {p q : ℂ} {a : ℂ → ℂ}
    (ha : RingChart ‖q‖ (outside pWin L) (flat L.trace) p a) (hl : Tendsto (fun u => pt (a u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1))) :
    ∃ c : Cmap, ((P792.flipLoop L, p⁻¹), (q, c)) ∈ graphO ∧ ∀ z ∈ ring ‖q‖, ext c z ≠ 0 ∧ a z = (ext c z)⁻¹ := by
  have hpL : p ∈ flat L.trace := root_mem ha
  obtain ⟨r, b, hb⟩ := exists_outer hs hsub h0 hpL
  obtain ⟨hr, he⟩ := chart_unique hb.toRingChart hb.full (P612.full_outer_inj hsub hb) ha
  have hq : q ∈ cring r := ⟨hr.ge, hr.le.trans hb.radius.2.le⟩
  have hq1 : b q = 1 := by
    have : (𝓝[ring ‖q‖] q).NeBot := by
      rw [hr]; exact mem_closure_iff_nhdsWithin_neBot.1 (P612.inner_edge_closure hb.pos hb.radius.2 hr)
    have hct : Tendsto b (𝓝[ring ‖q‖] q) (𝓝 (b q)) :=
      (hb.full q hq).mono (by intro z hz; rw [hr] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    apply OnePoint.coe_injective
    exact tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto (b q)).comp hct) (hl.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact congrArg pt (he (Or.inl hz))))
  refine ⟨coneC hsub hb, cone_graph hsub hb hr hq1, fun z hz => ?_⟩
  have hz' : z ∈ ring r := hr ▸ hz
  have e : ext (coneC hsub hb) z = (b z)⁻¹ :=
    (ext_ofOn _ (mem_closedBall_zero_iff.2 hz.2.le)).trans (cone_high hb.pos b hz'.1.le)
  rw [e, inv_inv]
  exact ⟨inv_ne_zero (full_ne hsub hb ⟨hz'.1.le, hz'.2.le⟩), he (Or.inl hz)⟩

end CriticalFK.P1051
