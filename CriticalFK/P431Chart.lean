import CriticalFK.P431Geom
import MoT.S08S1B
import MoT.S12E1
import IGBlueprint.Lib.N11_4SsbStg
import IGBlueprint.Lib.N42_1FinFlowP

/-! P431, part 3: the chart of the rest. After the first visit of `[1,∞]` by `Y` the rest of `Y` is the image of a chord of the restarted word under the
chart `zipChart`. Followed by the change of the target, this chart is the chart of the pocket of `-1`, up to a dilation and `viewSphere`; so the
restarted word is that of `viewLaw`, dilated. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology

/-! ## The chart of `viewLaw` -/

theorem view_pole (v : ℝ) : S41.viewSphere v pole = realPt (-v) := by
  show translate (-(v : ℂ)) (atInfinity (fun z => (v : ℂ) * z) (exchange pole)) = _
  rw [N33_1Fin.exchange_pole]
  show pt ((v : ℂ) * 0 + -(v : ℂ)) = pt ((-v : ℝ) : ℂ)
  congr 1; push_cast; ring

theorem view_zero (v : ℝ) : S41.viewSphere v (pt 0) = pole := by
  show translate (-(v : ℂ)) (atInfinity (fun z => (v : ℂ) * z) (exchange (pt 0))) = _
  rw [N33_1Fin.exchange_zero]; rfl

theorem view_pt (v : ℝ) {z : ℂ} (hz : z ≠ 0) : S41.viewSphere v (pt z) = pt (-(v : ℂ) - v / z) := by
  show translate (-(v : ℂ)) (atInfinity (fun z => (v : ℂ) * z) (exchange (pt z))) = _
  rw [N33_1Fin.exchange_pt hz]
  show pt ((v : ℂ) * (-z⁻¹) + -(v : ℂ)) = _
  congr 1; rw [div_eq_mul_inv]; ring

theorem dil_pt (x : ℝ) (z : ℂ) : dilation x (pt z) = pt (x * z) := rfl

/-! ## One mark on each side -/

/-- The word with the marks `y` on the left and `g` on the right, forces -1. -/
def two (y g : ℝ) : Word := ⟨[(y, -1)], [(g, -1)]⟩

theorem cum_two_left (y g r : ℝ) : (two y g).cum .left r = if |y| ≤ r then -1 else 0 := by
  show (∑ i : Fin 1, if |(([(y, -1)] : Marks).get i).1| ≤ r then (([(y, -1)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; rfl

theorem cum_two_right (y g r : ℝ) : (two y g).cum .right r = if |g| ≤ r then -1 else 0 := by
  show (∑ i : Fin 1, if |(([(g, -1)] : Marks).get i).1| ≤ r then (([(g, -1)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; rfl

theorem two_signs {y g : ℝ} (h : (two y g).ordered) : y ≤ 0 ∧ 0 ≤ g := ⟨h.2.1 (0 : Fin 1), h.2.2.2 (0 : Fin 1)⟩

/-- The left mark of the word of the trunk after time `T`. -/
def markL (a : Stage) (T : ℝ≥0) : ℝ := a.toDrive.left trunk (0 : Fin 1) T - a.W T
def markR (a : Stage) (T : ℝ≥0) : ℝ := a.toDrive.right trunk (0 : Fin 1) T - a.W T

theorem reword_two (a : Stage) (T : ℝ≥0) : a.reword trunk T = two (markL a T) (markR a T) := rfl

/-! ## The comparison of the charts -/

section
variable {a : Stage} {X : Curve} {q : Pocket} {v : ℝ} {T : ℝ≥0}

theorem tendsto_real_pole : Tendsto (fun t : ℝ => realPt t) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cocompact ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  rw [← Filter.coclosedCompact_eq_cocompact] at h1
  exact OnePoint.tendsto_coe_infty.comp h1

theorem real_closed (t : ℝ) : realPt t ∈ closure half := N7_3Fin.realPt_mem t

/-- Half-plane charts `G`, `F` of one domain with `G 0 = F ∞`, `G ∞ = F (-v)` differ by `z ↦ -v(1+x/z)`. -/
theorem chart_match {F G : SphereMap} {U : Region} {x₁ y₁ x₂ y₂ : Sph} (hG : ChordChart G U x₁ y₁) (hF : ChordChart F U x₂ y₂) (hU : pole ∉ U)
    (hi : InjOn F (closure half)) (h0 : G (pt 0) = F pole) (h1 : G pole = F (realPt (-v))) (hv : 0 < v) :
    ∃ x : ℝ, 0 < x ∧ ∀ z ∈ closure half, G z = F (S41.viewSphere v (dilation x⁻¹ z)) := by
  obtain ⟨a, b, c, d, hdet, h2, h3⟩ := S13C0.exists_mobius hG hF hU
  have hpole : pole ∈ closure half := N17_2Chart.pole_mem
  have r0 : realPt 0 = pt 0 := by simp [realPt]
  have hd : d = 0 := by
    by_contra hd
    have h4 := h3 0 (by simpa using hd)
    rw [r0, h0] at h4
    exact realPt_ne_pole _ (hi hpole (real_closed _) h4).symm
  subst hd
  have hbc : b * c < 0 := by linarith
  have hc : c ≠ 0 := by rintro rfl; simp at hbc
  have hbc' : b / c < 0 := by
    have : b / c = b * c / c ^ 2 := by field_simp
    rw [this]; exact div_neg_of_neg_of_pos hbc (by positivity)
  have hac : a / c = -v := by
    have l1 : Tendsto (fun t : ℝ => G (realPt t)) atTop (𝓝 (G pole)) :=
      (hG.1.2 _ hpole).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_real_pole, Eventually.of_forall real_closed⟩)
    have l2 : Tendsto (fun t : ℝ => a / c + b / c * t⁻¹) atTop (𝓝 (a / c)) := by
      simpa using (tendsto_const_nhds (x := a / c)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (b / c))
    have l3 : Tendsto (fun t : ℝ => F (realPt (a / c + b / c * t⁻¹))) atTop (𝓝 (F (realPt (a / c)))) := by
      refine (hF.1.2 _ (real_closed _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => real_closed _⟩)
      exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto _).comp l2
    have l4 : G pole = F (realPt (a / c)) := by
      refine tendsto_nhds_unique (l1.congr' ?_) l3
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [h3 t (by simpa using ⟨hc, ht.ne'⟩)]
      congr 2; field_simp; ring
    rw [h1] at l4
    exact (realPt_inj (hi (real_closed _) (real_closed _) l4)).symm
  refine ⟨-(b / c) / v, div_pos (by linarith) hv, fun z hz => ?_⟩
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hb0 : b ≠ 0 := by rintro rfl; simp at hbc
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hac' : (a : ℂ) = -v * c := by
    have : a = -v * c := by rw [← hac]; field_simp
    rw [this]; push_cast; ring
  have form : ∀ w : ℂ, w ≠ 0 → S41.viewSphere v (dilation (-(b / c) / v)⁻¹ (pt w)) = pt ((a * w + b) / (c * w)) := fun w hw => by
    rw [dil_pt, view_pt]
    · congr 1; push_cast; rw [hac']; field_simp; ring
    · refine mul_ne_zero ?_ hw
      have : (-(b / c) / v)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero (by linarith) hv.ne')
      exact_mod_cast this
  induction z using OnePoint.rec with
  | infty =>
    show G pole = F (S41.viewSphere v (dilation _ pole))
    rw [show dilation (-(b / c) / v)⁻¹ pole = pole from rfl, view_pole, h1]
  | coe w =>
    show G (pt w) = F (S41.viewSphere v (dilation _ (pt w)))
    by_cases hw : w = 0
    · subst hw
      rw [dil_pt, mul_zero, view_zero, h0]
    · rw [form w hw]
      rcases (N6_3Fin.closure_half_coe hz).eq_or_lt with h4 | h4
      · have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4.symm)
        have hr : w.re ≠ 0 := fun h => hw (by rw [e, h]; rfl)
        have h5 := h3 w.re (by simpa using ⟨hc, hr⟩)
        rw [realPt, ← e] at h5
        rw [h5, realPt]
        congr 2; rw [e]; push_cast; simp
      · rw [h2 w h4]; congr 2; push_cast; rw [add_zero]

/-- **The chart and the word after the first visit.** -/
theorem chart_main (hr : N42_1Fin.Reg trunk a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) (hc : N5_3Fin.Good X)
    (h0 : volume X.realTrace = 0) (hq : q.ofChord X) (hs : q.side = .left) (hb : realPt (-1) ∈ q.base) (hv : 0 < v)
    (hqv : q.chart (realPt (-v)) = realPt (-1)) (hcut : (a.segment T).map mv = X.part 0 q.last) :
    ∃ x : ℝ, 0 < x ∧ a.reword trunk T = two (-x) 0 ∧
      ∀ z ∈ closure half, mv (a.zipChart T z) = q.chart (S41.viewSphere v (dilation x⁻¹ z)) := by
  have hI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  have hdis := hq.2.2.2.2.2.2.1
  have hch := hq.2.2.2.2.1
  have htr : (X.part 0 q.last).trace = mv '' (a.segment T).trace := by rw [← hcut, N6_3Fin.map_trace_of mv_cont]
  obtain ⟨U, hU, hz⟩ : ∃ U, IsComp (half \ (a.segment T).trace) U ∧ ChordChart (a.zipChart T) U (a.segment T).finish pole := by
    obtain ⟨b, hb, -, -, hbZ, hbs, -⟩ := hr.exists_fine hT hTl
    have := StrongMarkov.zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1 hb.good.2.1 hT
    rwa [hbZ, hbs] at this
  have hUh : U ⊆ half := by
    obtain ⟨z, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hG := S16C3A.chart_comp mv_chart S13C1.pole_notMem_half hz hUh
  have hC1 := mv_comp hU
  rw [← htr] at hC1
  have hoff : realPt (-1) ∉ (X.part 0 q.last).trace := fun h => disjoint_left.1 hdis hb (trace_first hI h)
  have hE : mv '' U = onSphere q.dom := same_comp (N4_1.isCompact_trace _).isClosed hC1 (pocket_comp hc hq) hoff
    (by rw [← mv_pole]; exact hG.2.2 ▸ S12E1.closure_chart hG N17_2Chart.pole_mem) (N6_6Region.base_closure hq hb)
  rw [hE] at hG
  have hp : pole ∉ onSphere q.dom := fun h => S13C1.pole_notMem_half (N6_6Region.dom_in hq h).1
  have hG0 : (mv ∘ a.zipChart T) (pt 0) = q.chart pole := by
    rw [hG.2.1, hch.1.2.2, ← N6_3Fin.map_finish_of mv_cont, hcut, N1_1J.part_finish]
  obtain ⟨x, hx, hform⟩ := chart_match hG hch.1 hp hch.2 hG0 (by rw [hG.2.2, hqv]; rfl) hv
  refine ⟨x, hx, ?_, hform⟩
  -- the real line
  have hreal : ∀ t : ℝ, t ≠ 0 → mv (a.zipChart T (realPt t)) = q.chart (realPt (-v * (1 + x / t))) := fun t ht => by
    have h1 := hform _ (real_closed t)
    rw [realPt, dil_pt, view_pt] at h1
    · refine h1.trans ?_
      rw [realPt]; congr 2
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      push_cast; field_simp; ring
    · have : x⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hx.ne') ht
      exact_mod_cast this
  have onbase : ∀ t : ℝ, t ≠ 0 → 0 < 1 + x / t → a.zipChart T (realPt t) ∉ (a.segment T).trace := fun t ht h h' => by
    have h1 : mv (a.zipChart T (realPt t)) ∈ q.base := by
      rw [hreal t ht]
      show _ ∈ q.chart '' q.side.physicalRay
      rw [hs]
      refine mem_image_of_mem _ ⟨_, left_ray.2 ?_, rfl⟩
      nlinarith
    exact disjoint_left.1 hdis h1 (trace_first hI (htr ▸ mem_image_of_mem _ h'))
  have hread := fun s t ht => N11_4Ssn.reads2 trunk_legal.1 hr hT hTl s (v := t) ht
  have hord : (a.reword trunk T).ordered := by
    obtain ⟨W, -, -, -, -, -, -, h⟩ := hr.alive hT hTl
    exact h trunk_legal.1
  rw [reword_two] at hord hread ⊢
  set y := markL a T
  set g := markR a T
  obtain ⟨hy, hg⟩ := two_signs hord
  have hg0 : g = 0 := by
    by_contra hne
    have hg' : 0 < g := lt_of_le_of_ne hg (Ne.symm hne)
    have h1 := (hread .right (g / 2) (right_ray.2 (by linarith))).1 (onbase _ (by positivity) (by positivity))
    rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg _), cum_two_right, abs_of_pos hg', abs_of_pos (by linarith), ite_eq_right (by linarith)] at h1
    norm_num [Side.select] at h1
  have hyx : -y ≤ x := by
    by_contra hne
    have hne : x < -y := not_le.1 hne
    set t := -(x + -y) / 2 with ht
    have ht0 : t < 0 := by linarith
    have h1 := (hread .left t (left_ray.2 ht0)).1 (onbase t ht0.ne (by
      have : -1 < x / t := by rw [lt_div_iff_of_neg ht0]; linarith
      linarith))
    rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg _), cum_two_left, abs_of_nonpos hy, abs_of_neg ht0, ite_eq_right (by linarith)] at h1
    norm_num [Side.select] at h1
  have hxy : x ≤ -y := by
    by_contra hne
    have hne : -y < x := not_le.1 hne
    -- all of the arc near the end would be real
    set J : Set ℝ := Ioo (-x) y with hJ
    have hJ0 : ∀ t ∈ J, t < 0 := fun t ht => ht.2.trans_le hy
    set G : ℝ → Sph := fun t => mv (a.zipChart T (realPt t)) with hGd
    have hGc : Continuous G := mv_cont.comp (N11_4Ssn.zip_cont hr hT hTl)
    have hGe : ∀ t ∈ J, G t = q.chart (realPt (-v * (1 + x / t))) := fun t ht => hreal t (hJ0 t ht).ne
    have hneg : ∀ t ∈ J, 0 < -v * (1 + x / t) := fun t ht => by
      have : x / t < -1 := by rw [div_lt_iff_of_neg (hJ0 t ht)]; linarith [ht.1]
      nlinarith
    have hGt : ∀ t ∈ J, G t ∈ X.trace ∧ G t ≠ pole := fun t ht => by
      have h1 : G t ∈ bank q.chart q.side.opp := by
        rw [hGe t ht, hs]; exact mem_image_of_mem _ ⟨_, right_ray.2 (hneg t ht), rfl⟩
      rw [hq.2.2.2.2.2.2.2.1, show q.arc X = X.part q.first q.last from rfl, N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1] at h1
      obtain ⟨u, hu, e⟩ := h1
      refine ⟨e ▸ N9_8.run_mem_trace X u, fun h => ?_⟩
      have h2 : X.run u = X.run 1 := by rw [e, h]; exact hc.2.2.1.symm
      exact absurd (hc.1 ⟨hq.1.trans hu.1.le, hu.2.le.trans hq.2.2.1⟩ ⟨zero_le_one, le_rfl⟩ h2) (hu.2.trans_le hq.2.2.1).ne
    have hGr : ∀ t ∈ J, G t = realPt (value (G t)).re := fun t ht => by
      obtain ⟨h1, h2⟩ := hGt t ht
      have h3 : G t ∉ half := fun h => by
        have h4 := (hread .left t (left_ray.2 (hJ0 t ht))).2 (mv_half.1 h)
        rw [cum_two_left, abs_of_nonpos hy, abs_of_neg (hJ0 t ht), ite_eq_left (by linarith [ht.2])] at h4
        norm_num at h4
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h2
      have h5 : 0 ≤ w.im := N6_3Fin.closure_half_coe (by rw [show pt w = G t from hw]; exact hc.2.2.2 h1)
      have h6 : ¬ 0 < w.im := fun h => h3 (hw ▸ ⟨w, h, rfl⟩)
      rw [← hw]
      show pt w = pt ((w.re : ℝ) : ℂ)
      congr 1
      exact Complex.ext rfl (by simpa using le_antisymm (not_lt.1 h6) h5)
    set f : ℝ → ℝ := fun t => (value (G t)).re with hf
    have hfc : ContinuousOn f J := Complex.continuous_re.comp_continuousOn
      ((S08S1.continuousOn_value (A := {z | z ≠ pole}) (fun h => h rfl)).comp hGc.continuousOn fun t ht => (hGt t ht).2)
    have hfi : InjOn f J := fun t ht u hu e => by
      have h1 : G t = G u := by rw [hGr t ht, hGr u hu]; exact congrArg realPt e
      rw [hGe t ht, hGe u hu] at h1
      have h2 := realPt_inj (hch.2 (real_closed _) (real_closed _) h1)
      have h3 : x / t = x / u := by
        have := mul_left_cancel₀ (neg_ne_zero.2 hv.ne') h2
        linarith
      rw [div_eq_div_iff (hJ0 t ht).ne (hJ0 u hu).ne] at h3
      exact (mul_left_cancel₀ hx.ne' h3).symm
    have hfs : f '' J ⊆ X.realTrace := by
      rintro _ ⟨t, ht, rfl⟩
      show realPt (f t) ∈ X.trace
      rw [← hGr t ht]; exact (hGt t ht).1
    have hJn : -x < y := by linarith
    obtain ⟨t, ht⟩ : J.Nonempty := nonempty_Ioo.2 hJn
    obtain ⟨u, hu⟩ : (Ioo t y).Nonempty := nonempty_Ioo.2 ht.2
    have hu' : u ∈ J := ⟨ht.1.trans hu.1, hu.2⟩
    have hne' : f t ≠ f u := fun e => hu.1.ne (hfi ht hu' e)
    have hpc : IsPreconnected (f '' J) := isPreconnected_Ioo.image _ hfc
    have big : ∀ {a b : ℝ}, a ∈ f '' J → b ∈ f '' J → a < b → False := fun {a b} ha hb hab => by
      have h1 := measure_mono_null ((hpc.Icc_subset ha hb).trans hfs) h0
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
      linarith
    rcases hne'.lt_or_gt with h | h
    · exact big (mem_image_of_mem f ht) (mem_image_of_mem f hu') h
    · exact big (mem_image_of_mem f hu') (mem_image_of_mem f ht) h
  rw [hg0, show y = -x by linarith]

end
end CriticalFK.P431
