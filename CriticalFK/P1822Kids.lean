import CriticalFK.P1822Defs
import CriticalFK.P1692
import CriticalFK.P1379
import CriticalFK.P1159

/-! P1822: almost surely every node of the limit tree has a positive child: its path has an upward jump, by the clock. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1822
open S48 S07 I01 P1153 P1160

/-- The path of the node has an upward jump. -/
def Rise (e : ℝ × Part) : Prop := ∃ τ : ℝ≥0, 0 < G e.2.2.2 τ

theorem rise_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Rise e} μ := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ≥0 => G q.1.2.2.2 q.2 :=
    P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)
  exact MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (measurableSet_lt measurable_const hG)

/-- The clock counts upward jumps, so there is one. -/
theorem rise_exists {v : CornerPath} (hv : CornerRegular v) (hI : IntrinsicClock v) :
    ∃ t : ℝ≥0, 0 < sideJump v .left t ∧ IsJump v (t, .left) := by
  obtain ⟨H, h0, h1⟩ := exists_between hv.1
  have hH : H ≠ ⊤ := (h1.trans hv.2.1).ne
  lift H to ℝ≥0 using hH
  have h0' : (0 : ℝ) < H := by exact_mod_cast h0
  obtain ⟨n, hn⟩ := ((hI H h1 .left).2 H h0').exists
  have h2 := hn H le_rfl
  have hne : positiveCount v .left ((1 / 2 : ℝ) ^ n) H ≠ 0 := fun h => by
    rw [h, mul_zero, zero_sub, abs_neg, abs_of_pos h0'] at h2
    exact lt_irrefl _ h2
  unfold positiveCount at hne
  have hne' : {m | ∃ j, jumpEnumeration v m = some j ∧ j.2 = .left ∧ j.1 ≤ H ∧ (1 / 2 : ℝ) ^ n < sideJump v .left j.1}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hne (by rw [h]; simp)
  obtain ⟨m, ⟨t, b⟩, hj, hb, -, hs⟩ := hne'
  cases hb
  exact ⟨t, (by positivity : (0:ℝ) < (1 / 2) ^ n).trans hs, ((P142.isJumpEnumeration.2 v).1 _).2 ⟨m, hj⟩⟩

/-- The scaled path rises there. -/
theorem rise_scaled {v : CornerPath} (hv : CornerRegular v) {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : 0 < sideJump v .left t)
    (hb : IsJump v (t, .left)) : ∃ τ, 0 < G (P661.limPath v L) τ := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  refine ⟨c⁻¹ * t, ?_⟩
  set τ := c⁻¹ * t with hτd
  have hτt : c * τ = t := by rw [hτd, mul_inv_cancel_left₀ hc0.ne']
  have hτ : 0 < τ := mul_pos (inv_pos.2 hc0) hb.1
  have hl : ∀ t, tot (P661.limPath v L) t = L * sidePath v .left (c * t) + L * sidePath v .right (c * t) := fun t => by
    unfold tot; rw [P661.limPath_apply]; rfl
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  have hm : Tendsto (fun t : ℝ≥0 => c * t) (𝓝[<] τ) (𝓝[<] (c * τ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ≥0 => c * t := by fun_prop
      exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_lt_mul_of_pos_left ht hc0
  have hs : ∀ a, Tendsto (fun t => sidePath v a (c * t)) (𝓝[<] τ) (𝓝 (sideLeft v a (c * τ))) := fun a =>
    ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim _).comp hm
  have h1 : Tendsto (tot (P661.limPath v L)) (𝓝[<] τ)
      (𝓝 (L * sideLeft v .left (c * τ) + L * sideLeft v .right (c * τ))) :=
    (((hs .left).const_mul L).add ((hs .right).const_mul L)).congr fun t => (hl t).symm
  have h2 : G (P661.limPath v L) τ = L * (sideJump v .left (c * τ) + sideJump v .right (c * τ)) := by
    unfold G
    rw [tendsto_nhds_unique (tot_left _ τ) h1, hl]
    unfold sideJump; ring
  rw [h2, hτt, (hv.2.2.2.2.2.2 t).resolve_left ht.ne', add_zero]
  exact mul_pos hL ht

theorem fanHas_rise : P1159.FanHas Rise := by
  intro Ω Z _ _ T Φ q hq hr s a n d
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  obtain ⟨t, h1, h2⟩ := rise_exists hreg (hq.clock s a)
  exact rise_scaled hreg hL h1 h2

theorem rise_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : P560.Kind p) : ∀ᵐ ω ∂p.law, ∀ a, Rise (val (p.limit ω) a) := by
  rcases hp with h | ⟨n, h⟩
  · exact P1159.raw_has fanHas_rise rise_null h1 h3 h
  · exact P1159.exact_has fanHas_rise rise_null h1 h3 h

theorem detached_positive {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) : (detachedCaller x c e).positive = isFace e.step := by
  unfold detachedCaller
  cases h : e.step with
  | face s r => rfl
  | bridge s j => dsimp only; split_ifs <;> rfl

/-- **Every node has a positive child**, almost surely, for both kinds of surfaces. -/
theorem positive_kid (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : P560.Kind p) : ∀ᵐ ω ∂p.law, ∀ a, ∃ n w,
      (p.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true := by
  filter_upwards [P1692.base_ae hp h1 h3, rise_ae h1 h3 hp] with ω ⟨g, hG⟩ hR a
  obtain ⟨v, hv⟩ := P1160.present_all hG a
  obtain ⟨τ, hτ⟩ : ∃ τ, 0 < G (path v) τ := by
    have h := hR a
    unfold val at h
    rw [hv] at h
    exact h
  have hlast : (τ : ℝ) < (life v).toReal := (node_good hG hv).last τ hτ.ne'
  obtain ⟨I, n, hI, hk⟩ := P1374.jump_kid g hv (τ := τ) (by
    rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]; linarith) hτ.ne'
  obtain ⟨w, hw⟩ := P1160.present_all hG (P873.child a n)
  refine ⟨n, w, hw, ?_⟩
  -- the finite children are positive
  have hpos : ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) (P873.child a n) = some d ∧ d.positive = true := by
    obtain ⟨ε₀, h0, hI⟩ := hI
    have hm := lt_min h0 (half_pos hτ)
    filter_upwards [hI _ (min_le_left ε₀ (G (path v) τ / 2)), P1374.base_ev g hv hm, hk] with j q1 ⟨R, M⟩ ⟨e, c', r1, r2, r3⟩
    refine ⟨_, r3, ?_⟩
    rw [detached_positive, M.kind (q1 R M) r1 ((min_le_right _ _).trans_lt (by rw [abs_of_pos hτ]; linarith))]
    exact decide_eq_true hτ
  have ht := g.node (P873.child a n)
  rw [hw] at ht
  have hO : IsOpen (Sum.inr '' {u : S12.PrimaryNode | u.2.1 = w.2.1} : Set (Unit ⊕ S12.PrimaryNode)) :=
    isOpenMap_inr _ ((isOpen_discrete {w.2.1}).preimage (continuous_fst.comp continuous_snd))
  have hmem := ht.eventually (hO.mem_nhds (mem_image_of_mem Sum.inr (show w ∈ {u : S12.PrimaryNode | u.2.1 = w.2.1} from rfl)))
  obtain ⟨j, h4, d, hd, hd'⟩ := (hmem.and hpos).exists
  obtain ⟨u, hu, hu'⟩ := h4
  simp only [finitePrimary, hd, Sum.inr.injEq] at hu'
  have h5 : u.2.1 = d.positive := by rw [hu']; rfl
  exact (show u.2.1 = w.2.1 from hu).symm.trans (h5.trans hd')

end CriticalFK.P1822
#print axioms CriticalFK.P1822.positive_kid
