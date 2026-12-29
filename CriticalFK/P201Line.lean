import CriticalFK.P201Pockets
import CriticalFK.P25Std
import MoT.S12GC
import IGBlueprint.S07
import IGBlueprint.Lib.N9_5FinCpl

/-! P201: the almost sure geometry of one splitting `std`: closures of the children. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (good_adjacent cum_adjacent_side)
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (antiExchange_real)
open CriticalFK.P25
namespace CriticalFK.P201

variable {l r : ℝ}

theorem ae_miss4 (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : avoid 4 ≤ s.select l r) :
    ∀ᵐ c ∂ln l r, Disjoint c.trace s.physicalRay := by
  have hJ : OpenReading (Word.adjacent l r) s s.ray (s.select l r) := by
    refine ⟨N3_2.ray_open s, ⟨⟨s.sign, ?_⟩, (N5_3Fin.ray_convex s).isPreconnected⟩, subset_rfl,
      fun x _ => cum_adjacent_side _ _ _ (abs_nonneg x)⟩
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]; exact one_pos
  filter_upwards [n5_1 4 (Word.adjacent l r) s s.ray _ ord4 (N15_7Fin.ready_adj hl hr)
    hJ hs] with c hc
  refine disjoint_right.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  exact disjoint_left.1 hc h hx

theorem ae_near4 (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : s.select l r < avoid 4) :
    ∀ᵐ c ∂ln l r, ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace := by
  have h := N6_2Germ.n6_2_full 4 (Word.adjacent l r) s ord4 (N15_7Fin.ready_adj hl hr) (by
    rw [cum_adjacent_side _ _ _ le_rfl]; exact hs)
  filter_upwards [h, good_adjacent ord4 hl hr] with c hc hg δ hδ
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

theorem ae_far4 (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : s.select l r < avoid 4) :
    ∀ᵐ c ∂ln l r, ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
  have hrev := (IGBlueprint.n7_1.1 l r hl hr).2.2
  have hcont : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange
  have hme : Measurable fun c : Curve => c.map antiExchange := N61_1.measurable_cmap hcont
  have hmr : Measurable Curve.rev := by
    have e : Curve.rev = fun c => (changeEnds c).map exchange :=
      funext fun c => (N9_5Fin.exch_exch c.rev).symm
    rw [e]; exact (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp N17_2Rev.measurable_changeEnds
  suffices h : ∀ n : ℕ, ∀ᵐ c ∂ln l r,
      ¬ Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|}) by
    filter_upwards [ae_all_iff.2 h] with c hc R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    obtain ⟨x, hx, hxs, hxn⟩ := not_disjoint_iff.1 (hc n)
    exact ⟨x, hxs, hn.trans_lt hxn, hx⟩
  intro n
  have ho : IsOpen (s.ray ∩ {x : ℝ | (n : ℝ) < |x|}) :=
    (N3_2.ray_open s).inter (isOpen_lt continuous_const continuous_abs)
  have hN : MeasurableSet {c : Curve | Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|})} :=
    N5_1.measurableSet_disjoint ho
  rw [show ln l r = _ from hrev.symm]
  refine (ae_map_iff hme.aemeasurable hN.compl).2 ?_
  refine (ae_map_iff hmr.aemeasurable (hme hN.compl)).2 ?_
  filter_upwards [ae_near4 hl hr s hs] with c hc
  obtain ⟨x, hx, hxn, hxt⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hx
    simp at this
  have hxp : 0 < |x| := abs_pos.2 hx0
  refine not_disjoint_iff.2 ⟨x⁻¹, ?_, ?_, ?_⟩
  · show realPt x⁻¹ ∈ (c.rev.map antiExchange).trace
    rw [N6_3Fin.map_trace_of hcont, N14_1.trace_rev_eq]
    exact ⟨_, hxt, antiExchange_real hx0⟩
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

/-- The geometry of the children of one splitting. -/
structure LG (S : Spl) (c : Curve) : Prop where
  good : N4_5I.Good c
  same : ∀ i j, i ≠ j → c ∈ S.ok i → c ∈ S.ok j → i.1 = j.1 →
    Disjoint (S.kid i c '' closure half) (S.kid j c '' closure half)
  opp : ∀ i j, c ∈ S.ok i → c ∈ S.ok j → i.1 ≠ j.1 → ∀ z ∈ S.kid i c '' closure half,
    z ∈ S.kid j c '' closure half → z ∈ S.kid i c '' shore i.1.opp
  own : ∀ i, c ∈ S.ok i → ∀ z ∈ S.kid i c '' closure half, z ∈ shore i.1 → z ∈ S.kid i c '' shore i.1

/-- The side `t` is not touched by the children on the other side. -/
def Miss (S : Spl) (t : Side) (c : Curve) : Prop :=
  ∀ i, c ∈ S.ok i → i.1 = t.opp → Disjoint (S.kid i c '' closure half) (shore t)

variable {x : ℝ × ℝ} {s σ : ℝ}

theorem ae_LG (h : Fits x s σ) : ∀ᵐ c ∂(std x s σ).law, LG (std x s σ) c := by
  filter_upwards [ln_good h.wl h.wr, ae_lat4 h.wl h.wr] with c hG hL
  have key : ∀ i, c ∈ (std x s σ).ok i → (pk _ _ i.1 i.2 c).ofChord c ∧ (pk _ _ i.1 i.2 c).side = i.1 ∧
      (std x s σ).kid i c = (pk _ _ i.1 i.2 c).chart ∧
      (std x s σ).kid i c '' closure half = Cl (pk (wl x s σ) (wr x s σ) i.1 i.2 c) := fun i hi =>
    ⟨hi.1.1, hi.1.2.1, kd_eq hi, by rw [show (std x s σ).kid i c = _ from kd_eq hi]; exact cl_image hi.1.1⟩
  refine ⟨hG, fun i j hij hi hj hs => ?_, fun i j hi hj hs z hz hz' => ?_, fun i hi z hz hz' => ?_⟩
  · obtain ⟨a1, a2, -, a4⟩ := key i hi
    obtain ⟨b1, b2, -, b4⟩ := key j hj
    rw [a4, b4]
    refine cl_same hG hL a1 b1 (a2.trans (hs.trans b2.symm)) fun e => ?_
    have h1 := kd_disj hij hi hj
    rw [V_kd hi, V_kd hj, e, disjoint_self] at h1
    obtain ⟨w, hw, e'⟩ := b1.2.2.2.1
    have : w ∈ points (pk (wl x s σ) (wr x s σ) j.1 j.2 c).dom := e' ▸ mem_connectedComponentIn hw
    rw [show points (pk (wl x s σ) (wr x s σ) j.1 j.2 c).dom = ∅ from h1] at this
    exact this
  · obtain ⟨a1, a2, a3, a4⟩ := key i hi
    obtain ⟨b1, b2, -, b4⟩ := key j hj
    rw [a4] at hz; rw [b4] at hz'
    have := (cl_opp a1 b1 (by rw [a2, b2]; exact hs) hz hz').2
    rw [a2] at this; rwa [a3]
  · obtain ⟨a1, a2, a3, a4⟩ := key i hi
    rw [a4] at hz
    have := cl_own hG a1 hz (by rw [a2]; exact hz')
    rw [a2] at this; rwa [a3]

theorem ae_Miss (h : Fits x s σ) (t : Side) (h0 : 0 ≤ t.select (wl x s σ) (wr x s σ))
    (h1 : t.opp.select (wl x s σ) (wr x s σ) < 0) : ∀ᵐ c ∂(std x s σ).law, Miss (std x s σ) t c := by
  have ha : avoid 4 = 0 := by unfold avoid; norm_num
  filter_upwards [ln_good h.wl h.wr, ln_null h.wl h.wr, ae_miss4 h.wl h.wr t (ha ▸ h0),
    ae_near4 h.wl h.wr t.opp (ha ▸ h1), ae_far4 h.wl h.wr t.opp (ha ▸ h1)] with c hG hn h2 h3 h4 i hi hit
  rw [show (std x s σ).kid i c = _ from kd_eq hi, cl_image hi.1.1]
  exact cl_miss hG hn h2 h3 h4 hi.1.1 (hi.1.2.1.trans hit)

end CriticalFK.P201
