import CriticalFK.P25JoGeo
import CriticalFK.P210Contact

/-! P25, Jordan cells: the second line in an early pocket. On the far side its pockets do not touch the
part of the boundary behind the target; the pocket on the near side leads back to an arc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib MoT
open CriticalFK.P431 (not_before run_first realPt_inj realPt_ne_pole)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

/-- The points of the closed half-plane. -/
theorem cl_cases (s : Side) {z : Sph} (hz : z ∈ closure half) : z ∈ half ∨ z = pole ∨ z = IGBlueprint.pt 0 ∨
    (∃ x ∈ s.ray, z = realPt x) ∨ ∃ x ∈ s.opp.ray, z = realPt x := by
  induction z using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe w =>
    have h1 : 0 ≤ w.im := im_of_mem hz
    rcases h1.eq_or_lt with h2 | h2
    · have e : (w : ℂ) = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h2])
      rcases lt_trichotomy (s.sign * w.re) 0 with h3 | h3 | h3
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨w.re, ?_, congrArg IGBlueprint.pt e⟩)))
        show 0 < s.opp.sign * w.re
        have : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]
        rw [this]; linarith
      · have h4 : w.re = 0 := (mul_eq_zero.1 h3).resolve_left (by cases s <;> simp [Side.sign])
        exact Or.inr (Or.inr (Or.inl (congrArg IGBlueprint.pt (by rw [e, h4]; simp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w.re, h3, congrArg IGBlueprint.pt e⟩)))
    · exact Or.inl ⟨w, h2, rfl⟩

theorem half_bh {s : Side} {t : ℝ} {z : Sph} (hz : z ∈ half) : z ∉ bh s t := by
  rintro (rfl | ⟨x, -, rfl⟩)
  · exact N17_2Comp.pole_not_mem_half hz
  · exact (N4_5B.realPt_mem_frontier x).2 hz

section First
variable {c : Curve} (h : Gl c) {q : Pocket} (hq : q.ofChord c) (hl : q.last ≤ c.firstTime (bh q.side 1))
include h hq hl

/-- The chart of an early pocket sends the half-plane and the far ray off the part behind the target. -/
theorem off_far {z : Sph} (hz : z ∈ half ∨ ∃ x ∈ q.side.opp.ray, z = realPt x) : q.chart z ∉ bh q.side 1 := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact half_bh ((gd_chart hq).1.maps hz)
  · have e1 : q.chart '' q.side.opp.physicalRay = (q.arc c).openTrace := hq.2.2.2.2.2.2.2.1
    have e2 : (q.arc c).openTrace = c.run '' Ioo q.first q.last := N15_1.openTrace_part' h.g2.1 hq.1 hq.2.1 hq.2.2.1
    have h1 : q.chart (realPt x) ∈ c.run '' Ioo q.first q.last := by rw [← e2, ← e1]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨t, ht, e⟩ := h1
    rw [← e]
    exact not_before (hq.1.trans ht.1.le) (ht.2.trans_le hl)

theorem first_real : ∃ a : ℝ, 0 ≤ q.side.sign * a ∧ q.side.sign * a < 1 ∧ q.chart (IGBlueprint.pt 0) = realPt a := by
  obtain ⟨x, hx, hx1, -⟩ := S12G.base_eq h.g2 hq
  have e : q.chart (IGBlueprint.pt 0) = c.run q.first := hq.2.2.2.2.1.1.2.1
  refine ⟨x, hx, ?_, e.trans hx1⟩
  by_contra hn
  exact not_before hq.1 (hq.2.1.trans_le hl) (by rw [hx1]; exact mem_bh.2 (not_lt.1 hn))

variable {d : Curve} (hd : N5_3Fin.Good d) (hm : Disjoint d.realTrace q.side.ray)
include hd hm

/-- The inner points of the second line. -/
theorem second_pts {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    d.run t ∈ half ∨ ∃ x ∈ q.side.opp.ray, d.run t = realPt x := by
  have hI : t ∈ unitInterval := ⟨ht.le, ht'.le⟩
  rcases cl_cases q.side (hd.2.2.2 (N9_8.run_mem_trace d t)) with a | a | a | ⟨x, hx, a⟩ | a
  · exact Or.inl a
  · exact absurd (hd.1 hI ⟨zero_le_one, le_rfl⟩ (a.trans hd.2.2.1.symm)) ht'.ne
  · exact absurd (hd.1 hI ⟨le_rfl, zero_le_one⟩ (a.trans hd.2.1.symm)) ht.ne'
  · exact (disjoint_left.1 hm (show realPt x ∈ d.trace by rw [← a]; exact N9_8.run_mem_trace d t) hx).elim
  · exact Or.inr a

/-- **The pockets on the far side.** -/
theorem far_off {r : Pocket} (hr : r.ofChord d) (hrs : r.side = q.side.opp) (hn : P210.Near d q.side.opp) :
    Disjoint (q.chart '' closure (onSphere r.dom)) (bh q.side 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  refine off_far h hq hl ?_
  rcases N6_6Region.closed_cases hr hz with a | a | ⟨t, ht, rfl⟩
  · exact Or.inl (N6_6Region.dom_in hr a).1
  · obtain ⟨x, hx, rfl⟩ := hr.2.2.2.2.2.1 a
    rw [hrs] at hx; exact Or.inr ⟨x, hx, rfl⟩
  · obtain ⟨h1, h2⟩ := P210.ends_ne hd hn hr hrs
    exact second_pts h hq hl hd hm (h1.trans_le ht.1) (ht.2.trans_lt h2)

/-- **The pocket on the near side.** -/
theorem near_arc {r : Pocket} (hr : r.ofChord d) (hrs : r.side = q.side) :
    (∀ z ∈ closure half, q.chart (r.chart z) ∉ bh q.side 1) ∨ ∃ t0 : ℝ,
      (∀ z ∈ closure half, q.chart (r.chart z) ∈ bh q.side 1 → z ∈ bh q.side t0) ∧
      ∀ x : ℝ, t0 < q.side.sign * x → ∃ y : ℝ, 1 < q.side.sign * y ∧ q.chart (r.chart (realPt x)) = realPt y := by
  obtain ⟨hr0, hr1, -⟩ := P210.whole_base hd hm hr hrs
  set s := q.side with hs
  have hsq := sign_sq s
  have hG : Gd (q.chart ∘ r.chart) := (gd_chart hq).1.comp (gd_chart hr).1
  set F : SphereMap := q.chart ∘ r.chart with hF
  -- the values on the parts of the boundary
  have f0 : r.chart (IGBlueprint.pt 0) = IGBlueprint.pt 0 := by
    rw [show r.chart (IGBlueprint.pt 0) = d.run r.first from hr.2.2.2.2.1.1.2.1, hr0]; exact hd.2.1
  have f1 : r.chart pole = pole := by
    rw [show r.chart pole = d.run r.last from hr.2.2.2.2.1.1.2.2, hr1]; exact hd.2.2.1
  obtain ⟨a0, ha0, ha1, ha2⟩ := first_real h hq hl
  have F0 : F (IGBlueprint.pt 0) = realPt a0 := by
    show q.chart (r.chart _) = _
    rw [f0]; exact ha2
  have Fray : ∀ x ∈ s.ray, ∃ y ∈ s.ray, F (realPt x) = realPt y ∧ F (realPt x) ∈ q.base := fun x hx => by
    obtain ⟨x', hx', e1⟩ := hr.2.2.2.2.2.1 (show r.chart (realPt x) ∈ r.base from ⟨_, ⟨x, by rw [hrs]; exact hx, rfl⟩, rfl⟩)
    rw [hrs] at hx'
    have h2 : q.chart (realPt x') ∈ q.base := ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    obtain ⟨y, hy, e2⟩ := hq.2.2.2.2.2.1 h2
    have e3 : F (realPt x) = q.chart (realPt x') := congrArg q.chart e1.symm
    exact ⟨y, hy, by rw [e3, e2], by rw [e3]; exact h2⟩
  have Fopp : ∀ x ∈ s.opp.ray, F (realPt x) ∉ bh s 1 := fun x hx => by
    have e1 : r.chart '' r.side.opp.physicalRay = (r.arc d).openTrace := hr.2.2.2.2.2.2.2.1
    have e2 : (r.arc d).openTrace = d.run '' Ioo r.first r.last := N15_1.openTrace_part' hd.1 hr.1 hr.2.1 hr.2.2.1
    have h1 : r.chart (realPt x) ∈ d.run '' Ioo r.first r.last := by
      rw [← e2, ← e1, hrs]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨t, ht, e⟩ := h1
    rw [hr0, hr1] at ht
    show q.chart (r.chart _) ∉ _
    rw [← e]
    exact off_far h hq hl (second_pts h hq hl hd hm ht.1 ht.2)
  have Fhalf : ∀ z ∈ half, F z ∉ bh s 1 := fun z hz => half_bh (hG.maps hz)
  have F0' : F (IGBlueprint.pt 0) ∉ bh s 1 := by rw [F0, mem_bh]; exact not_le.2 ha1
  have Fpole : F pole = c.run q.last := by
    show q.chart (r.chart pole) = _
    rw [f1]; exact hq.2.2.2.2.1.1.2.2
  have hbase := S12G.base_eq h.g2 hq
  have hql := h.ends hq
  obtain ⟨x0, hx0, -, h2 | ⟨-, y0, hxy0, hy0, hB⟩⟩ := hbase
  · exact absurd h2.1 hql.ne
  rw [← hs] at hx0 hxy0 hB
  by_cases hy1 : s.sign * y0 ≤ 1
  · -- the pocket ends before the part behind the target
    have hy2 : s.sign * y0 < 1 := by
      refine lt_of_le_of_ne hy1 fun e => h.one s ?_
      have : y0 = s.sign := by
        have := congrArg (s.sign * ·) e
        simp only [← mul_assoc, hsq, one_mul, mul_one] at this; exact this
      rw [← this, ← hy0]; exact N9_8.run_mem_trace c _
    left
    intro z hz
    rcases cl_cases s hz with a | rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Fhalf z a
    · show F pole ∉ _
      rw [Fpole, hy0, mem_bh]; exact not_le.2 hy2
    · exact F0'
    · obtain ⟨y, -, e1, e2⟩ := Fray x hx
      show F (realPt x) ∉ _
      rw [e1, mem_bh]
      rw [e1, hB] at e2
      obtain ⟨y', hy', e3⟩ := e2
      rw [realPt_inj e3] at hy'
      exact not_le.2 (hy'.2.trans hy2)
    · exact Fopp x hx
  · right
    have hy1 := not_le.1 hy1
    -- the map of the ray
    set g : ℝ → ℂ := fun x => value (F (realPt (s.sign * x))) with hg
    set f : ℝ → ℝ := fun x => s.sign * (g x).re with hf
    have hval : ∀ x, 0 ≤ x → F (realPt (s.sign * x)) = realPt (s.sign * f x) ∧ g x = ((s.sign * f x : ℝ) : ℂ) := by
      intro x hx
      have key : ∀ y : ℝ, F (realPt (s.sign * x)) = realPt y →
          F (realPt (s.sign * x)) = realPt (s.sign * f x) ∧ g x = ((s.sign * f x : ℝ) : ℂ) := fun y hy => by
        have e1 : g x = (y : ℂ) := congrArg value hy
        have e2 : s.sign * f x = y := by
          simp only [hf]; rw [e1, ← mul_assoc, hsq, one_mul]; rfl
        rw [e2]; exact ⟨hy, e1⟩
      rcases hx.eq_or_lt with e | hx'
      · subst e
        refine key a0 ?_
        rw [mul_zero]
        have : realPt 0 = IGBlueprint.pt 0 := congrArg IGBlueprint.pt (by simp)
        rw [this]; exact F0
      · obtain ⟨y, -, e, -⟩ := Fray (s.sign * x) (show 0 < s.sign * (s.sign * x) by rw [← mul_assoc, hsq, one_mul]; exact hx')
        exact key y e
    have hcg : ContinuousOn g (Ici 0) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
      have h1 : ContinuousOn (fun x : ℝ => F (realPt (s.sign * x))) (Ici 0) := by
        refine hG.cont.comp ?_ fun x _ => N9_8.realPt_mem_closure_half _
        exact (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))).continuousOn
      refine h1.congr fun x hx => ?_
      show IGBlueprint.pt (g x) = F (realPt (s.sign * x))
      rw [(hval x hx).2, (hval x hx).1]; rfl
    have hcf : ContinuousOn f (Ici 0) := (Complex.continuous_re.comp_continuousOn hcg).const_mul s.sign
    have hif : InjOn f (Ici 0) := fun x hx y hy e => by
      have h1 : F (realPt (s.sign * x)) = F (realPt (s.sign * y)) := by
        rw [(hval x hx).1, (hval y hy).1, e]
      have h2 := realPt_inj (hG.inj (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h1)
      exact S12G.side_inj (s := s) h2
    have hf0 : f 0 < 1 := by
      have h1 := (hval 0 le_rfl).1
      have h0 : realPt (s.sign * 0) = IGBlueprint.pt 0 := congrArg IGBlueprint.pt (by simp)
      rw [h0, F0] at h1
      have h2 := realPt_inj h1
      have h3 : s.sign * a0 = f 0 := by rw [h2, ← mul_assoc, hsq, one_mul]
      rw [← h3]; exact ha1
    -- a point with a large value
    obtain ⟨N, hN0, hN1⟩ : ∃ N : ℝ, 0 < N ∧ 1 < f N := by
      have hO : IsOpen ((IGBlueprint.pt '' closedBall (0 : ℂ) 1)ᶜ : Set Sph) :=
        ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hout : ∀ y : ℝ, realPt y ∈ ((IGBlueprint.pt '' closedBall (0 : ℂ) 1)ᶜ : Set Sph) ↔ 1 < |y| := fun y => by
        rw [mem_compl_iff, ← not_le, not_iff_not]
        constructor
        · rintro ⟨a, ha, e⟩
          obtain rfl : a = (y : ℂ) := OnePoint.coe_injective e
          rw [mem_closedBall_zero_iff, Complex.norm_real] at ha; exact ha
        · intro ha
          exact ⟨(y : ℂ), by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact ha, rfl⟩
      have hFp : F pole ∈ ((IGBlueprint.pt '' closedBall (0 : ℂ) 1)ᶜ : Set Sph) := by
        rw [Fpole, hy0, hout]
        exact hy1.trans_le ((le_abs_self _).trans (by
          rw [abs_mul]; have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
          rw [this, one_mul]))
      have h1 : F pole ∈ closure (F '' s.physicalRay) :=
        ((hG.cont _ N4_5.pole_mem_closure_half).mono (by
          rintro _ ⟨x, -, rfl⟩; exact N9_8.realPt_mem_closure_half x)).mem_closure_image (ChartChoice.pole_mem_closure_ray s)
      obtain ⟨_, ha, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := mem_closure_iff.1 h1 _ hO hFp
      have hx' : 0 < s.sign * x := hx
      refine ⟨s.sign * x, hx', ?_⟩
      have e1 : s.sign * (s.sign * x) = x := by rw [← mul_assoc, hsq, one_mul]
      obtain ⟨y, hy, e2, -⟩ := Fray x hx
      have h2 := (hval (s.sign * x) hx'.le).1
      rw [e1, e2] at h2
      have h3 : f (s.sign * x) = s.sign * y := by rw [realPt_inj h2, ← mul_assoc, hsq, one_mul]
      rw [e2, hout, S12G.abs_side (s := s) (le_of_lt hy)] at ha
      rw [h3]; exact ha
    obtain ⟨t0, ht0, ht1⟩ := intermediate_value_Icc hN0.le (hcf.mono Icc_subset_Ici_self) ⟨hf0.le, hN1.le⟩
    have hmono : ∀ M, N ≤ M → StrictMonoOn f (Icc 0 M) := fun M hM => by
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (hN0.le.trans hM) (hcf.mono Icc_subset_Ici_self)
        (hif.mono Icc_subset_Ici_self) with h1 | h1
      · exact h1
      · exact absurd (h1 ⟨le_rfl, hN0.le.trans hM⟩ ⟨hN0.le, hM⟩ hN0) (not_lt.2 (hf0.trans hN1).le)
    refine ⟨t0, fun z hz hzb => ?_, fun x hx => ?_⟩
    · rcases cl_cases s hz with a | rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact absurd hzb (Fhalf z a)
      · exact pole_bh s t0
      · exact absurd hzb F0'
      · have hx' : 0 < s.sign * x := hx
        rw [mem_bh]
        by_contra hn
        have hn := not_le.1 hn
        have e1 : s.sign * (s.sign * x) = x := by rw [← mul_assoc, hsq, one_mul]
        have h2 := (hval (s.sign * x) hx'.le).1
        rw [e1] at h2
        have hzb' : F (realPt x) ∈ bh s 1 := hzb
        rw [h2, mem_bh, ← mul_assoc, hsq, one_mul] at hzb'
        have h3 := hmono N le_rfl ⟨hx'.le, hn.le.trans ht0.2⟩ ht0 hn
        rw [ht1] at h3; linarith
      · exact absurd hzb (Fopp x hx)
    · have hx' : 0 ≤ s.sign * x := ht0.1.trans hx.le
      have e1 : s.sign * (s.sign * x) = x := by rw [← mul_assoc, hsq, one_mul]
      have h2 := (hval (s.sign * x) hx').1
      rw [e1] at h2
      refine ⟨s.sign * f (s.sign * x), ?_, h2⟩
      rw [← mul_assoc, hsq, one_mul, ← ht1]
      exact hmono (max N (s.sign * x)) (le_max_left _ _) ⟨ht0.1, ht0.2.trans (le_max_left _ _)⟩
        ⟨hx', le_max_right _ _⟩ hx

end First
end CriticalFK.P25
