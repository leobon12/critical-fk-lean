import CriticalFK.P1567Neg
import CriticalFK.P1806Law
import CriticalFK.P1822Kids

/-! P2110: almost surely the limit path of every node has upward jumps and downward jumps arbitrarily close to time 0, for both kinds of surfaces. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2110
open S48 S07 I01 P1153 P1160

/-- Jumps of both signs in every short interval after 0. -/
def Busy (e : ℝ × Part) : Prop := ∀ m : ℕ, (∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ 0 < G e.2.2.2 τ) ∧ ∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ G e.2.2.2 τ < 0

theorem busy_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Busy e} μ := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ≥0 => G q.1.2.2.2 q.2 := P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)
  have hτ : ∀ m : ℕ, MeasurableSet {q : (ℝ × Part) × ℝ≥0 | (q.2 : ℝ) < 1 / ((m : ℝ) + 1)} := fun m => measurableSet_lt (measurable_snd.coe_nnreal_real) measurable_const
  have e : {e : ℝ × Part | Busy e} = ⋂ m : ℕ, ({e | ∃ τ : ℝ≥0, (e,τ) ∈ {q : (ℝ × Part) × ℝ≥0 | (q.2 : ℝ) < 1 / ((m : ℝ) + 1)} ∩ {q | 0 < G q.1.2.2.2 q.2}} ∩
      {e | ∃ τ : ℝ≥0, (e,τ) ∈ {q : (ℝ × Part) × ℝ≥0 | (q.2 : ℝ) < 1 / ((m : ℝ) + 1)} ∩ {q | G q.1.2.2.2 q.2 < 0}}) := by
    ext e; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, Busy]
  rw [e]
  exact .iInter fun m => (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ((hτ m).inter (measurableSet_lt measurable_const hG))).inter
    (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ((hτ m).inter (measurableSet_lt hG measurable_const)))

/-- As `P1822.rise_exists`, before a given time. -/
theorem rise_early {v : CornerPath} (hv : CornerRegular v) (hI : IntrinsicClock v) {H₀ : ℝ≥0} (h : 0 < H₀) : ∃ t : ℝ≥0, t ≤ H₀ ∧ 0 < sideJump v .left t ∧ IsJump v (t, .left) := by
  obtain ⟨H, h0, h1⟩ := exists_between (lt_min hv.1 (ENNReal.coe_pos.2 h))
  have hH : H ≠ ⊤ := ((h1.trans_le (min_le_left _ _)).trans hv.2.1).ne
  lift H to ℝ≥0 using hH
  have h0' : (0 : ℝ) < H := by exact_mod_cast h0
  obtain ⟨n, hn⟩ := ((hI H (h1.trans_le (min_le_left _ _)) .left).2 H h0').exists
  have h2 := hn H le_rfl
  have hne : positiveCount v .left ((1 / 2 : ℝ) ^ n) H ≠ 0 := fun h => by
    rw [h, mul_zero, zero_sub, abs_neg, abs_of_pos h0'] at h2
    exact lt_irrefl _ h2
  unfold positiveCount at hne
  have hne' : {m | ∃ j, jumpEnumeration v m = some j ∧ j.2 = .left ∧ j.1 ≤ H ∧ (1 / 2 : ℝ) ^ n < sideJump v .left j.1}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hne (by rw [h]; simp)
  obtain ⟨m, ⟨t, b⟩, hj, hb, hle, hs⟩ := hne'
  cases hb
  have h3 : H ≤ H₀ := ENNReal.coe_le_coe.1 (h1.le.trans (min_le_right _ _))
  exact ⟨t, hle.trans h3, (by positivity : (0:ℝ) < (1 / 2) ^ n).trans hs, ((P142.isJumpEnumeration.2 v).1 _).2 ⟨m, hj⟩⟩

/-- The jump of the scaled path. -/
theorem jump_scaled (v : CornerPath) {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : 0 < t) :
    G (P661.limPath v L) ((Real.toNNReal L⁻¹)⁻¹ * t) = L * (sideJump v .left t + sideJump v .right t) := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  set τ := c⁻¹ * t with hτd
  have hτt : c * τ = t := by rw [hτd, mul_inv_cancel_left₀ hc0.ne']
  have hτ : 0 < τ := mul_pos (inv_pos.2 hc0) ht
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
  have h1 : Tendsto (tot (P661.limPath v L)) (𝓝[<] τ) (𝓝 (L * sideLeft v .left (c * τ) + L * sideLeft v .right (c * τ))) :=
    (((hs .left).const_mul L).add ((hs .right).const_mul L)).congr fun t => (hl t).symm
  unfold G
  rw [tendsto_nhds_unique (tot_left _ τ) h1, hl, hτt]
  unfold sideJump; ring

theorem fan_busy : P1806.FanAe Busy := by
  intro Ω Z _ _ _ _ T Φ h
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hneg : ∀ᵐ q ∂pairFanLaw Φ, ∀ s a, P1567.NegDense (Φ.path (q.2 s) a) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (P1567.fan_neg h))
  filter_upwards [hneg, P1376.typical_ae h] with q hN hq hr s a n d m
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  set L := q.1 * Φ.size (q.2 s) a
  set v := Φ.path (q.2 s) a
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hm : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  obtain ⟨H, H0, H1⟩ := exists_between (Real.toNNReal_pos.2 hm)
  have small : ∀ t ≤ c * H, ((c⁻¹ * t : ℝ≥0) : ℝ) < 1 / ((m:ℝ) + 1) := fun t ht => by
    have h1 : c⁻¹ * t ≤ H := by rw [inv_mul_le_iff₀ hc0]; exact ht
    exact (NNReal.coe_le_coe.2 h1).trans_lt (by rw [← Real.coe_toNNReal _ hm.le]; exact_mod_cast H1)
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := rise_early hreg (hq.clock s a) (mul_pos hc0 H0)
    refine ⟨c⁻¹ * t, small t h1, ?_⟩
    change 0 < G (P661.limPath v L) (c⁻¹ * t)
    rw [jump_scaled v hL h3.1, (hreg.2.2.2.2.2.2 t).resolve_left h2.ne', add_zero]
    exact mul_pos hL h2
  · obtain ⟨r, r0, r1⟩ : ∃ r : ℚ≥0, 0 < r ∧ ((r : ℝ≥0) : ℝ≥0∞) < min v.1 ((c * H : ℝ≥0) : ℝ≥0∞) := by
      obtain ⟨z, z0, z1⟩ := exists_between (lt_min hreg.1 (ENNReal.coe_pos.2 (mul_pos hc0 H0)))
      lift z to ℝ≥0 using (z1.trans_le (min_le_right _ _)).ne_top
      obtain ⟨r, r0, r1⟩ := exists_rat_btwn (show (0:ℝ) < z by exact_mod_cast z0)
      have r2 : (0:ℚ) < r := by exact_mod_cast r0
      refine ⟨⟨r, r2.le⟩, by exact_mod_cast r2, lt_trans ?_ z1⟩
      refine ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ?_)
      exact r1
    obtain ⟨k, ⟨j', hj', hlt⟩, a', j, hj, -, hju⟩ := hN s a 0 r r0 (r1.trans_le (min_le_left _ _))
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    obtain ⟨t, b⟩ := j
    have t0 : 0 < t := by simpa using hju.1
    have t1 : t ≤ c * H := hju.2.trans (ENNReal.coe_le_coe.1 (r1.le.trans (min_le_right _ _)))
    refine ⟨c⁻¹ * t, small t t1, ?_⟩
    change G (P661.limPath v L) (c⁻¹ * t) < 0
    rw [jump_scaled v hL t0]
    refine mul_neg_of_pos_of_neg hL ?_
    have h2 := hreg.2.2.2.2.2.2 t
    cases b
    · change sideJump v .left t < 0 at hlt
      rcases h2 with h0 | h0 <;> linarith
    · change sideJump v .right t < 0 at hlt
      rcases h2 with h0 | h0 <;> linarith

/-- **Jumps of both signs right after 0.** -/
theorem busy_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : P560.Kind p) : ∀ᵐ ω ∂p.law, ∀ a, Busy (val (p.limit ω) a) := by
  rcases hp with h | ⟨n, h⟩
  · exact P1806.raw_has fan_busy busy_null h1 h3 h
  · exact P1806.exact_has fan_busy busy_null h1 h3 h

end CriticalFK.P2110
#print axioms CriticalFK.P2110.busy_ae
