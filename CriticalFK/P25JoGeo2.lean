import CriticalFK.P25JoGeo

/-! P25, Jordan cells: a cell which can touch the part of the boundary behind the target lies in an early
pocket of exactly one of the two lines. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib MoT
open CriticalFK.P431 (behindL behindR mv mv_real mv_one mv_inj mv_half mv_comp closed_L closed_R not_before
  run_first first_eq pocket_comp same_comp trace_first left_ray right_ray realPt_inj realPt_ne_pole)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

theorem thr_trace (c : Curve) (K : Set Sph) : (c.through K).trace = c.run '' Icc 0 (c.firstTime K) :=
  N49_3Fin.trace_part c (N15_4Fin.ft_mem _ _)

theorem thr_closed (c : Curve) (K : Set Sph) : IsClosed (c.through K).trace := by
  rw [thr_trace]
  exact (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem thr_sub (c : Curve) (K : Set Sph) : (c.through K).trace ⊆ c.trace := by
  rw [thr_trace]
  rintro _ ⟨u, -, rfl⟩
  exact N9_8.run_mem_trace c u

/-- An early pocket is a component off the beginning of the line. -/
theorem early_comp {c : Curve} (h : Gl c) {K : Set Sph} {q : Pocket} (hq : q.ofChord c)
    (hl : q.last ≤ c.firstTime K) : IsComp (half \ (c.through K).trace) (onSphere q.dom) := by
  have hI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  refine comp_sub ?_ (pocket_comp h.g2 hq) fun z hz => ?_
  · rw [thr_trace, N49_3Fin.trace_part c hI]
    exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hl))
  · have h1 := N6_6Region.dom_in hq hz
    exact ⟨h1.1, fun h2 => h1.2 (thr_sub c K h2)⟩

variable {X Y : Curve} (hX : Gl X) (hY : Gl Y)
  (hXY : X.through behindL = (Y.through behindR).map mv)
include hX hY hXY

theorem thr_mv : (X.through behindL).trace = mv '' (Y.through behindR).trace := by
  rw [hXY]; exact N6_3Fin.map_trace_of P431.mv_cont _

/-- **Not both.** -/
theorem not_both {q r : Pocket} (hq : q.ofChord X) (hqs : q.side = .left) (hql : q.last ≤ X.firstTime behindL)
    (hr : r.ofChord Y) (hrs : r.side = .right) (hrl : r.last ≤ Y.firstTime behindR) {z : Sph}
    (h1 : z ∈ onSphere q.dom) (h2 : z ∈ mv '' onSphere r.dom) : False := by
  have c1 := early_comp hX hq hql
  have c2 := mv_comp (early_comp hY hr hrl)
  rw [← thr_mv hX hY hXY] at c2
  have e := comp_eq c1 c2 h1 h2
  have hrI : r.first ∈ unitInterval := ⟨hr.1, hr.2.1.le.trans hr.2.2.1⟩
  -- a point of the base of `r` below one
  obtain ⟨y, hy0, hy1, hyb⟩ : ∃ y : ℝ, 0 < y ∧ y < 1 ∧ realPt y ∈ r.base := by
    obtain ⟨x, hx, hx1, h3 | ⟨-, v, hxv, -, hB⟩⟩ := S12G.base_eq hY.g2 hr
    · exact absurd h3.1 (hY.ends hr).ne
    · rw [hrs] at hx hxv hB
      have hx' : 0 ≤ x := by simpa [Side.sign] using hx
      have hxv' : x < v := by simpa [Side.sign] using hxv
      have hx2 : x < 1 := by
        by_contra hn
        refine not_before hr.1 (hr.2.1.trans_le hrl) ?_
        rw [hx1, ← bh_right, mem_bh]; simpa [Side.sign] using not_lt.1 hn
      obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hx2 hxv')
      refine ⟨y, hx'.trans_lt hy, hy'.trans_le (min_le_left _ _), ?_⟩
      rw [hB]
      exact ⟨y, ⟨by simpa [Side.sign] using hy, by simpa [Side.sign] using hy'.trans_le (min_le_right _ _)⟩, rfl⟩
  have h4 : mv (realPt y) ∈ closure (onSphere q.dom) := by
    rw [e]
    exact image_closure_subset_closure_image P431.mv_cont ⟨_, N6_6Region.base_closure hr hyb, rfl⟩
  have h5 : mv (realPt y) ∉ (X.through behindL).trace := by
    rw [thr_mv hX hY hXY]
    rintro ⟨a, ha, e'⟩
    rw [mv_inj e'] at ha
    exact disjoint_left.1 hr.2.2.2.2.2.2.1 hyb (thr_sub Y _ ha)
  rcases N6_6Region.closed_cases hq h4 with h | h | ⟨t, ht, h⟩
  · have := (N6_6Region.dom_in hq h).1
    rw [mv_half] at this
    exact (N4_5B.realPt_mem_frontier y).2 this
  · have h6 := hq.2.2.2.2.2.1 h
    rw [hqs, mv_real hy1.ne] at h6
    obtain ⟨a, ha, e'⟩ := h6
    have ha' := left_ray.1 ha
    rw [realPt_inj e'] at ha'
    have : 0 < y / (1 - y) := div_pos hy0 (by linarith)
    linarith
  · refine h5 ?_
    rw [thr_trace, ← h]
    exact ⟨t, ⟨hq.1.trans ht.1, ht.2.trans hql⟩, rfl⟩

/-- **At least one**, if the cell can touch the part of the boundary behind the target. -/
theorem at_least {q : Pocket} (hq : q.ofChord X) {z : Sph} (h1 : z ∈ onSphere q.dom) :
    (q.side = .left ∧ q.last ≤ X.firstTime behindL) ∨
      (∃ r : Pocket, r.ofChord Y ∧ r.side = .right ∧ z ∈ mv '' onSphere r.dom ∧
        r.last ≤ Y.firstTime behindR) ∨ Disjoint (closure (onSphere q.dom)) behindL := by
  have hqI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  have hql1 := hX.ends hq
  rcases le_or_gt q.last (X.firstTime behindL) with hl | hl
  · rcases hs : q.side with _ | _
    · exact Or.inl ⟨rfl, hl⟩
    · refine Or.inr (Or.inr (disjoint_left.2 fun a ha hb => ?_))
      have hreal : ∀ x : ℝ, 0 ≤ x → realPt x ∉ behindL := fun x hx h => by
        rw [← bh_left, mem_bh] at h
        have : (1 : ℝ) ≤ -1 * x := h
        linarith
      rcases N6_6Region.closed_cases hq ha with h | h | ⟨t, ht, rfl⟩
      · have h2 := (N6_6Region.dom_in hq h).1
        rcases hb with rfl | ⟨x, -, rfl⟩
        · exact N17_2Comp.pole_not_mem_half h2
        · exact (N4_5B.realPt_mem_frontier x).2 h2
      · have h2 := hq.2.2.2.2.2.1 h
        rw [hs] at h2
        obtain ⟨x, hx, rfl⟩ := h2
        exact hreal x (right_ray.1 hx).le hb
      · have h2 : X.firstTime behindL ≤ t := by
          by_contra hn
          exact not_before (hq.1.trans ht.1) (not_le.1 hn) hb
        have h3 : t = q.last := le_antisymm ht.2 (hl.trans h2)
        obtain ⟨x, hx, -, h4 | ⟨-, y, hxy, hy, -⟩⟩ := S12G.base_eq hX.g2 hq
        · exact hql1.ne h4.1
        · rw [h3, hy] at hb
          rw [hs] at hx hxy
          have hx' : 0 ≤ x := by simpa [Side.sign] using hx
          have hxy' : x < y := by simpa [Side.sign] using hxy
          exact hreal y (hx'.trans hxy'.le) hb
  · refine Or.inr (Or.inl ?_)
    have h1Y : realPt 1 ∉ Y.trace := hY.one .right
    obtain ⟨r, hr, hrs, hrb⟩ := S12G.exists_base (s := .right) hY.g1 (right_ray.2 one_pos) h1Y
    have hrl : Y.firstTime behindR = r.last := by
      have := hY.first hr (by rw [hrs]; exact hrb)
      rwa [hrs, bh_right] at this
    refine ⟨r, hr, hrs, ?_, hrl.ge⟩
    set C := (X.through behindL).trace with hC
    have hCc : IsClosed C := thr_closed X _
    have hCr : C = X.run '' Icc 0 (X.firstTime behindL) := thr_trace X _
    have hW : IsComp (half \ C) (mv '' onSphere r.dom) := by
      have := mv_comp (early_comp hY hr hrl.ge)
      rwa [← thr_mv hX hY hXY] at this
    -- a far contact of the first line
    obtain ⟨x0, hx0, -, h2 | ⟨-, y0, hxy0, -, hB⟩⟩ := S12G.base_eq hY.g2 hr
    · exact absurd h2.1 (hY.ends hr).ne
    rw [hrs] at hx0 hxy0 hB
    have hB' : ∀ y : ℝ, x0 < y → y < y0 → realPt y ∈ r.base := fun y a1 a2 => by
      rw [hB]; exact ⟨y, ⟨by simpa [Side.sign] using a1, by simpa [Side.sign] using a2⟩, rfl⟩
    have h01 : x0 < 1 ∧ 1 < y0 := by
      rw [hB] at hrb
      obtain ⟨u, ⟨a1, a2⟩, e⟩ := hrb
      rw [realPt_inj e] at a1 a2
      exact ⟨by simpa [Side.sign] using a1, by simpa [Side.sign] using a2⟩
    set ε := min (1 - x0) (y0 - 1) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨x, hx, hxR, hxt⟩ := hX.far .left (1 + 1 / ε)
    have hx' := left_ray.1 hx
    rw [abs_of_neg hx'] at hxR
    have hx1 : 1 / ε < -(1 + x) := by linarith
    have hx2 : 0 < -(1 + x) := (by positivity : 0 < 1 / ε).trans hx1
    have hne : 1 + x ≠ 0 := by linarith
    set y := x / (1 + x) with hy
    have hy1 : y - 1 = 1 / -(1 + x) := by rw [hy]; field_simp; ring
    have hy2 : 0 < y - 1 := by rw [hy1]; positivity
    have hy3 : y - 1 < ε := by
      rw [hy1, div_lt_iff₀ hx2]
      have := (div_lt_iff₀ hε0).1 hx1
      linarith
    have hyb : realPt y ∈ r.base := hB' y (by linarith [h01.1]) (by linarith [min_le_right (1 - x0) (y0 - 1)])
    have hmx : mv (realPt y) = realPt x := by
      rw [mv_real (by linarith)]
      congr 1
      have e1 : 1 - y = 1 / (1 + x) := by rw [hy]; field_simp; ring
      rw [e1, hy]; field_simp
    have hxC : realPt x ∉ C := by
      rw [hC, thr_mv hX hY hXY, ← hmx]
      rintro ⟨a, ha, e'⟩
      rw [mv_inj e'] at ha
      exact disjoint_left.1 hr.2.2.2.2.2.2.1 hyb (thr_sub Y _ ha)
    have hxW : realPt x ∈ closure (mv '' onSphere r.dom) := by
      rw [← hmx]
      exact image_closure_subset_closure_image P431.mv_cont ⟨_, N6_6Region.base_closure hr hyb, rfl⟩
    obtain ⟨t, ht, hte⟩ := hxt
    have ht1 : X.firstTime behindL < t := by
      by_contra hn
      exact hxC (by rw [hCr, ← hte]; exact ⟨t, ⟨ht.1, not_lt.1 hn⟩, rfl⟩)
    have ht2 : t < 1 := lt_of_le_of_ne ht.2 fun e => by
      rw [e, show X.run 1 = pole from hX.g2.2.2.1] at hte
      exact realPt_ne_pole x hte.symm
    have hzS : z ∈ half \ C := by
      have h3 := N6_6Region.dom_in hq h1
      exact ⟨h3.1, fun h4 => h3.2 (thr_sub X _ h4)⟩
    have hV : IsComp (half \ C) (connectedComponentIn (half \ C) z) := ⟨z, hzS, rfl⟩
    have hqV : onSphere q.dom ⊆ connectedComponentIn (half \ C) z := by
      obtain ⟨a, -, ea⟩ := pocket_comp hX.g2 hq
      refine IsPreconnected.subset_connectedComponentIn ?_ h1 fun a ha => ?_
      · rw [ea]; exact isPreconnected_connectedComponentIn
      · have h3 := N6_6Region.dom_in hq ha
        exact ⟨h3.1, fun h4 => h3.2 (thr_sub X _ h4)⟩
    have hK := stay (K := X.run '' uIcc q.last t) hCc hV
      ((isPreconnected_uIcc).image _ (N17_2Window.continuous_run X).continuousOn) (by
        rintro _ ⟨u, hu, rfl⟩
        have hu1 : X.firstTime behindL < u := (lt_min hl ht1).trans_le hu.1
        have hu2 : u < 1 := hu.2.trans_lt (max_lt hql1 ht2)
        have hu0 : 0 ≤ u := (N15_4Fin.ft_mem (c := X) behindL).1.trans hu1.le
        refine ⟨?_, fun h => ?_, hX.g2.2.2.2 (N9_8.run_mem_trace X u)⟩
        · rw [hCr]
          rintro ⟨v, hv, e⟩
          have := hX.g2.1 ⟨hv.1, (hv.2.trans hu1.le).trans hu2.le⟩ ⟨hu0, hu2.le⟩ e
          rw [this] at hv
          exact absurd hv.2 (not_le.2 hu1)
        · have h4 : X.run u = X.run 1 := by rw [h]; exact hX.g2.2.2.1.symm
          exact hu2.ne (hX.g2.1 ⟨hu0, hu2.le⟩ ⟨zero_le_one, le_rfl⟩ h4))
      ⟨X.run q.last, ⟨_, left_mem_uIcc, rfl⟩, closure_mono hqV
        ((N6_6Region.run_mem hq hX.g2.1 hqI).2 ⟨hq.2.1.le, le_rfl⟩)⟩
    have hxV : realPt x ∈ closure (connectedComponentIn (half \ C) z) := by
      rw [← hte]; exact hK ⟨t, right_mem_uIcc, rfl⟩
    rw [← same_comp hCc hV hW hxC hxV hxW]
    exact mem_connectedComponentIn hzS

end CriticalFK.P25
