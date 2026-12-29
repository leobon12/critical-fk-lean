import CriticalFK.S41StatementsFirst
import MoT.S12G
import MoT.S13C0
import MoT.S13C1
import MoT.S15O1
import IGBlueprint.Lib.N14_2Adjacent

/-! P289, part 1: `S41.Q5_geometry`. The geometry 12.G of a forced chord holds for `0 < k ≤ 4`: the only input of `MoT.S12G.chord_geometry`
which used `k < 4` is the reversal of the chord, and `N14_2.ordinary_adjacent` has it at 4. The line in the chart of `y'` is
the chord of a legal word with a force point at `-1`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P289
open CriticalFK.S41
open IGBlueprint.Lib.N3_2 (good_adjacent cum_adjacent_side)

theorem ord4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
theorem avoid4 : avoid 4 = 0 := by norm_num [avoid]

theorem force_lt {r : ℝ} (h : Force r) : -2 < r := by rcases h with rfl | rfl <;> norm_num

/-! ## 12.G for `k ≤ 4` -/

attribute [-instance] curveTopology in
theorem measurable_rev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable

section
variable {k l r : ℝ}

theorem ae_miss (ho : ordinary k) (hl : -2 < l) (hr : -2 < r) (s : Side) (hs : avoid k ≤ s.select l r) :
    ∀ᵐ c ∂adjLaw k l r, Disjoint c.trace s.physicalRay := by
  have hJ : OpenReading (Word.adjacent l r) s s.ray (s.select l r) := by
    refine ⟨N3_2.ray_open s, ⟨⟨s.sign, ?_⟩, (N5_3Fin.ray_convex s).isPreconnected⟩, subset_rfl,
      fun x _ => cum_adjacent_side _ _ _ (abs_nonneg x)⟩
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]; exact one_pos
  filter_upwards [n5_1 k (Word.adjacent l r) s s.ray _ ho (N15_7Fin.ready_adj hl hr) hJ hs] with c hc
  refine disjoint_right.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  exact disjoint_left.1 hc h hx

theorem ae_near (ho : ordinary k) (hl : -2 < l) (hr : -2 < r) (s : Side) (hs : s.select l r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace := by
  have h := N6_2Germ.n6_2_full k (Word.adjacent l r) s ho (N15_7Fin.ready_adj hl hr) (by
    rw [cum_adjacent_side _ _ _ le_rfl]; exact hs)
  filter_upwards [h, good_adjacent ho hl hr] with c hc hg δ hδ
  have hcont : ContinuousAt c.run 0 := (N17_2Window.continuous_run c).continuousAt
  have hnb : pt '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (c.run 0) := by
    rw [show c.run 0 = pt 0 from hg.2.1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self hδ, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hcont hnb)
  obtain ⟨t, ht, x, hx, e⟩ := hc ε hε
  obtain ⟨z, hz, hze⟩ := hb (show t ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _))
  have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans e.symm)
  rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact ⟨x, hx, hz, e ▸ N9_8.run_mem_trace c t⟩

theorem ae_far (ho : ordinary k) (hl : -2 < l) (hr : -2 < r) (s : Side) (hs : s.select l r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
  have hrev := (N14_2.ordinary_adjacent ho l r hl hr).2.2
  have hcont : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange
  have hme : Measurable fun c : Curve => c.map antiExchange := N61_1.measurable_cmap hcont
  have hmr : Measurable Curve.rev := measurable_rev
  suffices h : ∀ n : ℕ, ∀ᵐ c ∂adjLaw k l r, ¬ Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|}) by
    filter_upwards [ae_all_iff.2 h] with c hc R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    obtain ⟨x, hx, hxs, hxn⟩ := not_disjoint_iff.1 (hc n)
    exact ⟨x, hxs, hn.trans_lt hxn, hx⟩
  intro n
  have hO : IsOpen (s.ray ∩ {x : ℝ | (n : ℝ) < |x|}) :=
    (N3_2.ray_open s).inter (isOpen_lt continuous_const continuous_abs)
  have hN : MeasurableSet {c : Curve | Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|})} := N5_1.measurableSet_disjoint hO
  rw [← hrev]
  refine (ae_map_iff hme.aemeasurable hN.compl).2 ?_
  refine (ae_map_iff hmr.aemeasurable (hme hN.compl)).2 ?_
  filter_upwards [ae_near ho hl hr s hs] with c hc
  obtain ⟨x, hx, hxn, hxt⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hx
    simp at this
  have hxp : 0 < |x| := abs_pos.2 hx0
  refine not_disjoint_iff.2 ⟨x⁻¹, ?_, ?_, ?_⟩
  · show realPt x⁻¹ ∈ (c.rev.map antiExchange).trace
    rw [N6_3Fin.map_trace_of hcont, N14_1.trace_rev_eq]
    exact ⟨_, hxt, S12G.antiExchange_real hx0⟩
  · show 0 < s.sign * x⁻¹
    have h1 : 0 < s.sign * x := hx
    have : s.sign * x⁻¹ = (s.sign * x) * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact mul_pos h1 (mul_self_pos.2 (inv_ne_zero hx0))
  · show (n : ℝ) < |x⁻¹|
    rw [abs_inv]
    have h1 : |x| * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hxn
    have h2 : |x|⁻¹ * |x| = 1 := inv_mul_cancel₀ hxp.ne'
    nlinarith

/-- **12.G for `0 < k ≤ 4`.** -/
theorem chord_geometry (ho : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, S12G.ChordGeom k (fun s => s.select l r) c := by
  have hw := N7_1.legal_adj hl hr
  have hone : ∀ᵐ c ∂adjLaw k l r, ∀ s : Side, avoid k ≤ s.select l r → Disjoint c.trace s.physicalRay := by
    have h (s : Side) : ∀ᵐ c ∂adjLaw k l r, avoid k ≤ s.select l r → Disjoint c.trace s.physicalRay := by
      by_cases hs : avoid k ≤ s.select l r
      · exact (ae_miss ho hl hr s hs).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hs h).elim
    filter_upwards [h .left, h .right] with c h1 h2 s
    cases s
    exacts [h1, h2]
  have hmany : ∀ᵐ c ∂adjLaw k l r, ∀ s : Side, s.select l r < avoid k →
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace) ∧
        ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
    have h (s : Side) : ∀ᵐ c ∂adjLaw k l r, s.select l r < avoid k →
        (∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace) ∧
          ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
      by_cases hs : s.select l r < avoid k
      · filter_upwards [ae_near ho hl hr s hs, ae_far ho hl hr s hs] with c h1 h2 _
        exact ⟨h1, h2⟩
      · exact ae_of_all _ fun _ h => (hs h).elim
    filter_upwards [h .left, h .right] with c h1 h2 s
    cases s
    exacts [h1, h2]
  filter_upwards [N4_5I.C3a k _ ho (N5_2.ready_of_legal hw) hw, N14_2.ordinary_null ho hw, hone, hmany] with c hG h0 h1 h2
  have hc : N5_3Fin.Good c := ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩
  exact
    { simple := hc.1
      chord := hc.2
      null := h0
      order := S12G.order_contacts hc
      pocket := fun A hA => N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hA
      shape := fun p hp => S12G.pocket_shape hc hp
      same := fun p q hp hq h => S12G.same_pocket hc hp hq h
      apart := fun p q hp hq hs hne => S12G.apart_pockets hc hp hq hs hne
      cover := S12G.cover_ray hG
      one := fun s hs => ⟨h1 s hs, S12G.side_total hG hc (h1 s hs)⟩
      many := fun s hs => by
        obtain ⟨hn, hf⟩ := h2 s hs
        obtain ⟨ha, hb⟩ := S12G.side_many hG hc h0 hn hf
        exact ⟨ha, hb, hn, hf⟩
      small := fun δ hδ => S12G.small_comps hG hc hδ }

end

/-! ## The lists of pieces of one chord -/

theorem raw_eq {p : Cut} {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : p.raw i = some (l, h, c)) :
    i = 0 ∧ p.1 = h ∧ c = fun _ => p.2 := by
  obtain ⟨h0, e'⟩ := S13C0.single_eq e
  obtain ⟨h1, h2⟩ := Prod.mk.inj e'
  exact ⟨h0, h1, h2.symm⟩

/-- The lists of the pieces of a simple chord exist. -/
theorem exists_isCut {c : Curve} (hc : N5_3Fin.Good c) (γ : ℝ) (h : HField) : ∃ d, IsCut γ (Cut.raw (h, c)) d := by
  have h1 := fun s : Side => (S13C0.sector_chain (γ := γ) (r := Cut.raw (h, c)) (S13C0.labelled_single _) (sideOf s)
    fun i l h' c' e => by
      obtain ⟨-, -, rfl⟩ := raw_eq e
      exact S13C0.goodWalls_chord (c := fun _ => c) hc.1 (S13C1.outwards hc) _).1
  choose d hd using h1
  exact ⟨d, hd⟩

/-- Every list contains all components, each once. -/
theorem allPieces {c : Curve} (hc : N5_3Fin.Good c) {γ : ℝ} {h : HField} {d : Side → CutData} (hd : IsCut γ (Cut.raw (h, c)) d) :
    AllPieces (Cut.raw (h, c)) d := by
  intro i l h' c' hi U hU
  obtain ⟨-, -, rfl⟩ := raw_eq hi
  obtain ⟨s, ⟨p, hp, hpU⟩, hs⟩ := S13C1.comp_side hc hU
  obtain ⟨m, hm, hmi, hmU⟩ := (hd s).2.2.1 i l h' _ hi p hp
  refine ⟨(s, m), ⟨hm, hmi, hmU.trans hpU⟩, ?_⟩
  rintro ⟨s', m'⟩ ⟨h1, h2, h3⟩
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨l₂, k₂, c₂, hr, hp', -⟩ := (hd s').1 m' l' g hg
  obtain ⟨-, -, rfl⟩ := raw_eq hr
  obtain rfl : s' = s := hs s' ⟨_, hp', h3⟩
  exact congrArg (Prod.mk s') ((hd s').2.1 m' m h1 hm (h2.trans hmi.symm) (h3.trans (hmU.trans hpU).symm))

/-- The chord of a legal word at `κ = 4` has the good shape. -/
theorem goodShape {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal 4 w, GoodShape c := by
  have hr := N5_2.ready_of_legal hw
  filter_upwards [N4_5I.C3a 4 _ ord4 hr hw, N14_2.ordinary_null ord4 hw, N4_7Meas.conj1 4 ord4 _ hr] with c hG h0 h1
  have hc : N5_3Fin.Good c := ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩
  exact ⟨hc.1, hc.2, S15O1.thin_of_dim (U := hWin) le_rfl h1, h0,
    fun h => ⟨exists_isCut hc 2 h, fun d hd => allPieces hc hd⟩⟩

/-! ## The line in the chart of `y'` -/

def viewWord : Word := ⟨[(-1, -1)], [(0, -1)]⟩

theorem cum_view_left (r : ℝ) : viewWord.cum .left r = if 1 ≤ r then -1 else 0 := by
  show ∑ i : Fin 1, (if |((([(-1, -1)] : List (ℝ × ℝ))).get i).1| ≤ r then ((([(-1, -1)] : List (ℝ × ℝ))).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; simp

theorem cum_view_right {r : ℝ} (hr : 0 ≤ r) : viewWord.cum .right r = -1 := by
  show ∑ i : Fin 1, (if |((([(0, -1)] : List (ℝ × ℝ))).get i).1| ≤ r then ((([(0, -1)] : List (ℝ × ℝ))).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; simp [hr]

theorem view_legal : viewWord.legal := by
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, fun s r hr => ?_⟩
  · exact le_of_eq (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show (-1 : ℝ) ≤ 0
    norm_num
  · exact le_of_eq (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact le_refl (0 : ℝ)
  · cases s
    · rw [cum_view_left]; split_ifs <;> norm_num
    · rw [cum_view_right hr]; norm_num

theorem view_geometry : ∀ᵐ c ∂viewLaw, GoodShape c ∧ Disjoint c.trace (realPt '' Ico (-1) 0) := by
  have hJ : OpenReading viewWord .left (Ioo (-1) 0) 0 := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [hx.2]
    · rw [cum_view_left, ite_eq_right]
      rw [abs_of_neg hx.2]; linarith [hx.1]
  filter_upwards [goodShape view_legal, N14_2.ordinary_polar ord4 view_legal (x := -1) (by norm_num),
    n5_1 4 viewWord .left _ 0 ord4 (N5_2.ready_of_legal view_legal) hJ avoid4.le] with c h1 h2 h3
  refine ⟨h1, disjoint_right.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ h
  rcases hx.1.eq_or_lt with e | e
  · exact h2 (by rw [e]; exact h)
  · exact disjoint_left.1 h3 h ⟨e, hx.2⟩

/-- **`S41.Q5_geometry`**, without hypotheses. -/
theorem Q5_geometry_of : CriticalFK.S41.Q5_geometry := by
  refine ⟨fun ρL ρR hL hR => ?_, view_geometry, StageLaw.isProbabilityMeasure_chordal ord4.1 view_legal.1, fun ρL ρR hL hR =>
    StageLaw.isProbabilityMeasure_chordal ord4.1 (N7_1.legal_adj (force_lt hL) (force_lt hR)).1⟩
  filter_upwards [chord_geometry ord4 (force_lt hL) (force_lt hR), goodShape (N7_1.legal_adj (force_lt hL) (force_lt hR))] with c h1 h2
  exact ⟨h1, h2⟩

end CriticalFK.P289
