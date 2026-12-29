import CriticalFK.P201Lat
import CriticalFK.P25Arg
import CriticalFK.P25Split

/-! P201: closures of the pockets of one level line: two pockets on one side have disjoint closures,
two pockets on opposite sides meet only along the line, the pockets avoid a side which the line does
not touch. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore contacts left_contacts contact_order height_inj shore_cases
  shore_subset height_base left_base left_limits height_not_base)
open IGBlueprint.Lib.N3_2 (heightOf)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in dom_region run_mem base_closure)
open IGBlueprint.Lib.N78_Mbg (Lat later)
open MoT.S12G CriticalFK.P25
namespace CriticalFK.P201

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {c : Curve} {p q : Pocket} {s : Side}

theorem good3 (hG : N4_5I.Good c) : N5_3Fin.Good c := ⟨hG.1, good_chord hG⟩

/-- The closure of a pocket. -/
abbrev Cl (p : Pocket) : Set Sph := closure (onSphere p.dom)

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

theorem half_cases {z : Sph} (hz : z ∈ closure half) (h : z ∉ half) (s : Side) :
    z ∈ shore s ∨ z ∈ shore s.opp := by
  induction z using OnePoint.rec with
  | infty => exact Or.inl (N14_1.pole_mem_closure_ray _)
  | coe w =>
    have h0 : 0 ≤ w.im := im_of_mem hz
    have h1 : w.im = 0 := le_antisymm (not_lt.1 fun h2 => h ⟨w, h2, rfl⟩) h0
    have e : (w : OnePoint ℂ) = realPt w.re := by
      show _ = pt _; congr 1; exact Complex.ext rfl (by simpa using h1)
    rw [e]
    rcases le_total 0 (s.sign * w.re) with h2 | h2
    · exact Or.inl (ray_shore h2)
    · refine Or.inr (ray_shore ?_)
      cases s <;> simp only [Side.sign, Side.opp] at h2 ⊢ <;> linarith

/-- Between its ends the arc of a pocket does not touch the shore of its own side. -/
theorem arc_off (hc : N5_3Fin.Good c) (hp : p.ofChord c) {t : ℝ} (ht : t ∈ Ioo p.first p.last) :
    c.run t ∉ shore p.side := fun h => by
  have h1 : t ∈ contacts p.side c := ⟨⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩, h⟩
  obtain ⟨hf, hl⟩ := left_contacts hp rfl
  refine height_not_base hp rfl h1 ?_
  rw [height_base hc hp rfl]
  exact ⟨contact_order hc hf h1 ht.1, contact_order hc h1 hl ht.2⟩

/-- **Contacts are not isolated**: consecutive pockets of one side do not share an end. -/
theorem last_lt (hG : N4_5I.Good c) (hL : Lat c ∧ Lat (c.map mirror)) (hp : p.ofChord c)
    (hq : q.ofChord c) (hs : p.side = q.side) (h : p.last ≤ q.first) : p.last < q.first := by
  refine lt_of_le_of_ne h fun e => ?_
  have hc := good3 hG
  have h0 : 0 < p.last := hp.1.trans_lt hp.2.1
  have h1 : p.last < 1 := by rw [e]; exact hq.2.1.trans_le hq.2.2.1
  obtain ⟨x, hx, -, h2 | ⟨-, y, hxy, hy, -⟩⟩ := base_eq hc hp
  · exact absurd h2.1 h1.ne
  have hy0 : 0 < p.side.sign * y := hx.trans_lt hxy
  have hyn : y ≠ 0 := by rintro rfl; simp at hy0
  have hcont := N17_2Window.continuous_run c
  have hoff : c.run p.last ∉ shore p.side.opp := fun h3 => by
    rw [hy] at h3
    rcases shore_cases h3 with h4 | ⟨z, hz, h4⟩
    · exact OnePoint.coe_ne_infty _ h4
    · have : y = z := Complex.ofReal_injective (OnePoint.coe_injective h4)
      subst this
      cases hps : p.side <;> rw [hps] at hz hy0 <;> simp only [Side.sign, Side.opp] at hz hy0 <;> linarith
  have hev : ∀ᶠ r in 𝓝[<] p.last, c.run r ∈ half := by
    have h3 : ∀ᶠ r in 𝓝[<] p.last, c.run r ∉ shore p.side.opp :=
      (hcont.tendsto _).eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hoff) |>.filter_mono
        nhdsWithin_le_nhds
    filter_upwards [h3, Ioo_mem_nhdsLT hp.2.1] with r h4 h5
    by_contra h6
    rcases half_cases (hG.2.2.2.1 (N9_8.run_mem_trace c r)) h6 p.side with h7 | h7
    · exact arc_off hc hp h5 h7
    · exact h4 h7
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
  obtain ⟨t, ht, -, y', hy', e'⟩ := later hL.1 hL.2 ⟨h0, h1⟩ hyn hy
    (u := max ((u + p.last) / 2) (p.last / 2)) ⟨(by positivity : (0 : ℝ) ≤ p.last / 2).trans (le_max_right _ _),
      max_lt (by linarith [show u < p.last from hu]) (by linarith)⟩
    (fun r hr => hu' ⟨by linarith [(le_max_left _ _).trans hr.1, show u < p.last from hu], hr.2⟩)
    (q.last - p.last) (by rw [e]; linarith [hq.2.1])
  refine arc_off hc hq (t := t) ⟨e ▸ ht.1, by linarith [ht.2]⟩ ?_
  rw [e', ← hs]
  refine ray_shore ?_
  rcases lt_or_gt_of_ne hyn with h3 | h3 <;> cases hps : p.side <;> rw [hps] at hy0 <;>
    simp only [Side.sign] at hy0 ⊢ <;> nlinarith

theorem dom_disj (hp : p.ofChord c) (hq : q.ofChord c) (hne : p.dom ≠ q.dom) {z : Sph}
    (hz : z ∈ onSphere p.dom) : z ∉ Cl q := fun h => by
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ p.dom.isOpen) hz
  obtain ⟨a, ha, rfl⟩ := hw
  obtain ⟨b, hb, e⟩ := hw'
  rw [OnePoint.coe_injective e] at hb
  exact hne (MoT.S13S2.dom_eq_of_mem hp hq ha hb)

/-- **Two pockets on one side have disjoint closures.** -/
theorem cl_same (hG : N4_5I.Good c) (hL : Lat c ∧ Lat (c.map mirror)) (hp : p.ofChord c)
    (hq : q.ofChord c) (hs : p.side = q.side) (hne : p.dom ≠ q.dom) : Disjoint (Cl p) (Cl q) := by
  wlog h : p.last ≤ q.first generalizing p q
  · rcases apart_pockets (good3 hG) hp hq hs hne with h1 | h1
    · exact absurd h1 h
    · exact (this hq hp hs.symm hne.symm h1).symm
  have hlt := last_lt hG hL hp hq hs h
  have hc := good3 hG
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases closed_cases hp hz with h1 | h1 | ⟨t, ht, rfl⟩
  · exact dom_disj hp hq hne h1 hz'
  · have h2 := base_of_closure hp hq h1 hz'
    have h3 : heightOf z ∈ heightOf '' p.base := ⟨z, h1, rfl⟩
    have h4 : heightOf z ∈ heightOf '' q.base := ⟨z, h2, rfl⟩
    rw [height_base hc hp rfl] at h3
    rw [height_base hc hq hs.symm] at h4
    have h5 := contact_order hc (left_contacts hp rfl).2 (left_contacts hq hs.symm).1 hlt
    exact lt_asymm (h3.2.trans h5) h4.1
  · have h2 := (run_mem hq hc.1 ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩).1 hz'
    linarith [ht.2, h2.1]

/-- A closed pocket is the image of the closed half-plane. -/
theorem cl_image (hp : p.ofChord c) : p.chart '' closure half = Cl p := N6_6Branch.closed_image hp

theorem ray_opp {z : Sph} (h : z ∈ s.physicalRay) : z ∉ shore s.opp := fun h' => by
  obtain ⟨x, hx, rfl⟩ := h
  have hx' : 0 < s.sign * x := hx
  rcases shore_cases h' with h4 | ⟨y, hy, h4⟩
  · exact OnePoint.coe_ne_infty _ h4
  · have : x = y := Complex.ofReal_injective (OnePoint.coe_injective h4)
    subst this
    cases s <;> simp only [Side.sign, Side.opp] at hy hx' <;> linarith

/-- Points of a closed pocket which are neither inside nor on the base are on the new arc. -/
theorem on_arc (hp : p.ofChord c) {z : Sph} (hz : z ∈ Cl p) (h1 : z ∉ half) (h2 : z ∉ p.base) :
    z ∈ p.chart '' shore p.side.opp := by
  rw [← cl_image hp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, ?_, rfl⟩
  have hw' : w ∉ half := fun h => h1 (N9_8.image_half hp ▸ mem_image_of_mem _ h |> fun h3 => (dom_in hp h3).1)
  rcases half_cases hw hw' p.side with h | h
  · rcases shore_cases h with rfl | ⟨x, hx, rfl⟩
    · exact N14_1.pole_mem_closure_ray _
    · rcases hx.eq_or_lt with h3 | h3
      · have : x = 0 := side_inj (s := p.side) (by rw [← h3, mul_zero])
        subst this; exact N14_1.zero_mem_closure_ray _
      · exact absurd ⟨_, ⟨x, h3, rfl⟩, rfl⟩ h2
  · exact h

/-- **Two pockets on opposite sides meet only along the line.** -/
theorem cl_opp (hp : p.ofChord c) (hq : q.ofChord c) (hs : p.side ≠ q.side) {z : Sph}
    (hz : z ∈ Cl p) (hz' : z ∈ Cl q) : z ∈ c.trace ∧ z ∈ p.chart '' shore p.side.opp := by
  have hne : p.dom ≠ q.dom := fun e => by
    obtain ⟨w, hw⟩ := base_nonempty p
    have h1 := base_of_closure hp hq hw (e ▸ base_closure hp hw)
    have h2 : q.side = p.side.opp := by
      revert hs; cases p.side <;> cases q.side <;> simp [Side.opp]
    exact ray_opp (hp.2.2.2.2.2.1 hw) (subset_closure (h2 ▸ hq.2.2.2.2.2.1 h1))
  have h2 : q.side = p.side.opp := by
    revert hs; cases p.side <;> cases q.side <;> simp [Side.opp]
  rcases closed_cases hp hz with h1 | h1 | ⟨t, ht, rfl⟩
  · exact absurd hz' (dom_disj hp hq hne h1)
  · have h3 := base_of_closure hp hq h1 hz'
    exact absurd (subset_closure (h2 ▸ hq.2.2.2.2.2.1 h3)) (ray_opp (hp.2.2.2.2.2.1 h1))
  · refine ⟨N9_8.run_mem_trace c t, ?_⟩
    rw [← cl_image hp] at hz
    obtain ⟨w, hw, e⟩ := hz
    have ht' := N9_8.run_mem_trace c t
    refine ⟨w, ?_, e⟩
    by_cases hw' : w ∈ half
    · have h3 : c.run t ∈ onSphere p.dom := by
        rw [← e, ← N9_8.image_half hp]; exact mem_image_of_mem _ hw'
      exact absurd ht' (dom_in hp h3).2
    · rcases half_cases hw hw' p.side with h | h
      · rcases shore_cases h with rfl | ⟨x, hx, rfl⟩
        · exact N14_1.pole_mem_closure_ray _
        · rcases hx.eq_or_lt with h3 | h3
          · have : x = 0 := side_inj (s := p.side) (by rw [← h3, mul_zero])
            subst this; exact N14_1.zero_mem_closure_ray _
          · exact absurd (e ▸ ht') (disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_, ⟨x, h3, rfl⟩, rfl⟩)
      · exact h

/-- **The pockets avoid a side which the line does not touch.** -/
theorem cl_miss (hG : N4_5I.Good c) (h0 : volume c.realTrace = 0) (hd : Disjoint c.trace s.physicalRay)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.opp.ray, |x| < ε ∧ realPt x ∈ c.trace)
    (hfar : ∀ R : ℝ, ∃ x ∈ s.opp.ray, R < |x| ∧ realPt x ∈ c.trace)
    (hp : p.ofChord c) (hs : p.side = s.opp) : Disjoint (Cl p) (shore s) := by
  have hc := good3 hG
  obtain ⟨h1, h2, -, -⟩ := (side_many hG hc h0 hnear hfar).2 p hp hs
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases closed_cases hp hz with h | h | ⟨t, ht, rfl⟩
  · exact shore_not_half hz' (dom_in hp h).1
  · have h3 := ray_opp (hp.2.2.2.2.2.1 h)
    rw [hs] at h3
    exact h3 (by cases s <;> exact hz')
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩
    rcases shore_cases hz' with h | ⟨x, hx, h⟩
    · have := hc.1 ht' ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.2.1.symm)
      linarith [ht.2]
    · rcases hx.eq_or_lt with h3 | h3
      · have : x = 0 := side_inj (s := s) (by rw [← h3, mul_zero])
        have := (run_eq_zero hc ht' h).2 this
        linarith [ht.1]
      · exact disjoint_left.1 hd (N9_8.run_mem_trace c t) (h ▸ ⟨x, h3, rfl⟩)

/-- A pocket meets the shore of its side only in its base and the ends of the base. -/
theorem cl_own (hG : N4_5I.Good c) (hp : p.ofChord c) {z : Sph} (hz : z ∈ Cl p) (hz' : z ∈ shore p.side) :
    z ∈ p.chart '' shore p.side := by
  have hc := good3 hG
  rw [← cl_image hp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, ?_, rfl⟩
  have hw' : w ∉ half := fun h => shore_not_half hz'
    (dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ h)).1
  rcases half_cases hw hw' p.side with h | h
  · exact h
  by_cases h0 : w = pole
  · rw [h0]; exact N14_1.pole_mem_closure_ray _
  by_cases h1 : w = realPt 0
  · rw [h1]; exact N14_1.zero_mem_closure_ray _
  exfalso
  have h2 : w ∈ p.side.opp.physicalRay := by
    rcases shore_cases h with rfl | ⟨x, hx, rfl⟩
    · exact absurd rfl h0
    · rcases hx.eq_or_lt with h3 | h3
      · have : x = 0 := side_inj (s := p.side.opp) (by rw [← h3, mul_zero])
        exact absurd (by rw [this]) h1
      · exact ⟨x, h3, rfl⟩
  have hcl : p.chart w ∈ Cl p := cl_image hp ▸ mem_image_of_mem _ hw
  rcases closed_cases hp hcl with h3 | h3 | ⟨t, ht, e⟩
  · exact shore_not_half hz' (dom_in hp h3).1
  · obtain ⟨v, hv, e⟩ := h3
    have := (gd_chart hp).1.inj (shore_subset (subset_closure hv)) hw e
    exact ray_opp (this ▸ hv) h
  · have hsc := hp.2.2.2.2.1.1
    have h4 : t = p.first ∨ t = p.last := by
      by_contra! hn
      exact arc_off hc hp ⟨lt_of_le_of_ne ht.1 (Ne.symm hn.1), lt_of_le_of_ne ht.2 hn.2⟩ (e ▸ hz')
    rcases h4 with rfl | rfl
    · refine h1 ((gd_chart hp).1.inj hw (N9_8.realPt_mem_closure_half 0) (e.symm.trans ?_))
      rw [show realPt 0 = pt 0 by simp [realPt]]; exact hsc.2.1.symm
    · exact h0 ((gd_chart hp).1.inj hw N17_2Chart.pole_mem (e.symm.trans hsc.2.2.symm))

end CriticalFK.P201
