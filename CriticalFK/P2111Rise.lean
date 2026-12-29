import CriticalFK.P1822Kids
import CriticalFK.P1567Law
import CriticalFK.P1621Pairs
import CriticalFK.P1806Law

/-! P2111, part 2: in the life of every node of the limit tree upward jumps are dense, almost surely (downward ones: `P1567.falling_ae`). The clock counts upward jumps. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2111
open S48 S07 I01 P1153 P1160

/-- Upward jumps between any two rational times of the life. -/
def Rises (e : ℝ × Part) : Prop := ∀ q r : ℚ, 0 ≤ q → q < r → (r : ℝ) ≤ e.2.1.toReal → ∃ σ : ℝ≥0, ((q : ℝ) < σ ∧ (σ : ℝ) < r) ∧ 0 < G e.2.2.2 σ

theorem rises_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Rises e} μ := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ≥0 => G q.1.2.2.2 q.2 := P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)
  have ht : Measurable fun q : (ℝ × Part) × ℝ≥0 => (q.2 : ℝ) := measurable_snd.coe_nnreal_real
  have e : {e | Rises e} = ⋂ i : {i : ℚ × ℚ // 0 ≤ i.1 ∧ i.1 < i.2}, ({e : ℝ × Part | (i.1.2 : ℝ) ≤ e.2.1.toReal}ᶜ ∪
        {e | ∃ τ : ℝ≥0, (e, τ) ∈ {q : (ℝ × Part) × ℝ≥0 | ((i.1.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < i.1.2) ∧ 0 < G q.1.2.2.2 q.2}}) := by
    ext e
    simp only [Rises, mem_ofPred_eq, mem_iInter, mem_compl_iff, Subtype.forall, mem_union, Prod.forall]
    constructor
    · intro h q r hq
      by_cases h1 : (r : ℝ) ≤ e.2.1.toReal
      · exact .inr (h q r hq.1 hq.2 h1)
      · exact .inl h1
    · exact fun h q r hq hr h1 => (h q r ⟨hq, hr⟩).resolve_left (not_not.2 h1)
  rw [e]
  refine .iInter fun i => .union (MeasurableSet.nullMeasurableSet ?_) (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_)
  · exact (measurableSet_le measurable_const measurable_snd.fst.ennreal_toReal).compl
  · exact ((measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)).inter (measurableSet_lt measurable_const hG)

/-- Upward jumps of a side are dense: `P472.jumps_dense` with the sign. -/
theorem up_dense {v : CornerPath} (hI : IntrinsicClock v) (a : Side) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < v.1) :
    ∃ u ∈ Ioo s t, IsJump v (u, a) ∧ 0 < sideJump v a u := by
  obtain ⟨t', h1, h2⟩ := exists_between hst
  have ht' : (t' : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 h2).trans ht
  by_contra k
  push Not at k
  have hgap : (0 : ℝ) < (t' : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 h1)
  obtain ⟨n, hn⟩ := ((hI t' ht' a).2 (((t' : ℝ) - s) / 2) (by linarith)).exists
  have h3 := hn s h1.le
  have h4 := hn t' le_rfl
  have e : positiveCount v a ((1 / 2 : ℝ) ^ n) s = positiveCount v a ((1 / 2 : ℝ) ^ n) t' := by
    unfold positiveCount
    congr 2
    ext m
    refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun ha => ⟨fun h => ⟨h.1.trans h1.le, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra c
    refine absurd (k j.1 ⟨not_le.1 c, h.1.trans_lt h2⟩ ?_) (not_le.2 ((by positivity : (0:ℝ) < (1 / 2) ^ n).trans h.2))
    have := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨m, hj⟩
    rw [← ha]; exact this
  rw [e] at h3
  rw [abs_lt] at h3 h4
  linarith [h3.1, h3.2, h4.1, h4.2]

theorem fanHas_rises : P1159.FanHas Rises := by
  intro Ω Z _ _ T Φ q hq hr s a n d
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  have hlife : (ENNReal.ofReal (q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal)).toReal = q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hL.le ENNReal.toReal_nonneg)
  set l := q.1 * Φ.size (q.2 s) a with hl
  have hc : 0 < Real.toNNReal l⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal l⁻¹ * Real.toNNReal l = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  intro i r hi hir hrl
  change (r : ℝ) ≤ (ENNReal.ofReal (l * (Φ.path (q.2 s) a).1.toReal)).toReal at hrl
  rw [hlife] at hrl
  change ∃ σ : ℝ≥0, _ ∧ 0 < G (P661.limPath (Φ.path (q.2 s) a) l) σ
  have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
  have hir' : (i:ℝ) < r := by exact_mod_cast hir
  obtain ⟨m, h1, h2⟩ := exists_between hir'
  let u : ℝ≥0 := ⟨i, hi'⟩
  let τ' : ℝ≥0 := ⟨m, hi'.trans h1.le⟩
  have ht : ((Real.toNNReal l⁻¹ * τ' : ℝ≥0) : ℝ≥0∞) < (Φ.path (q.2 s) a).1 := by
    rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
    exact h2.trans_le hrl
  have hu : u < τ' := h1
  obtain ⟨w, ⟨h3, h4⟩, h5, h6⟩ := up_dense (hq.clock s a) .left (mul_lt_mul_of_pos_left hu hc) ht
  have hw : Real.toNNReal l⁻¹ * (Real.toNNReal l * w) = w := by rw [← mul_assoc, hcL, one_mul]
  have w0 : 0 < w := zero_le.trans_lt h3
  refine ⟨Real.toNNReal l * w, ⟨?_, ?_⟩, ?_⟩
  · rw [← hw] at h3; exact NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_left h3 zero_le)
  · rw [← hw] at h4; exact (NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_left h4 zero_le)).trans h2
  · rw [P1567.jump_signed hL (mul_pos (Real.toNNReal_pos.2 hL) w0), hw, (hreg.2.2.2.2.2.2 w).resolve_left h6.ne', add_zero]
    exact mul_pos hL h6

/-- Downward jumps between the times of a dense sequence (`P1567.Falls`). -/
def Drops (e : ℝ × Part) : Prop := ∀ m n : ℕ, denseSeq ℝ≥0 m < denseSeq ℝ≥0 n → (denseSeq ℝ≥0 n : ℝ) ≤ e.2.1.toReal →
  ∃ σ : ℝ≥0, σ ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧ G e.2.2.2 σ < 0

theorem drops_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Drops e} μ := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ≥0 => G q.1.2.2.2 q.2 := P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)
  have e : {e | Drops e} = ⋂ m : ℕ, ⋂ n : ℕ, ({e : ℝ × Part | denseSeq ℝ≥0 m < denseSeq ℝ≥0 n ∧ (denseSeq ℝ≥0 n : ℝ) ≤ e.2.1.toReal}ᶜ ∪
        {e | ∃ τ : ℝ≥0, (e, τ) ∈ {q : (ℝ × Part) × ℝ≥0 | q.2 ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧ G q.1.2.2.2 q.2 < 0}}) := by
    ext e
    simp only [Drops, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_union]
    constructor
    · intro h m n
      by_cases h1 : denseSeq ℝ≥0 m < denseSeq ℝ≥0 n ∧ (denseSeq ℝ≥0 n : ℝ) ≤ e.2.1.toReal
      · exact .inr (h m n h1.1 h1.2)
      · exact .inl h1
    · exact fun h m n h1 h2 => (h m n).resolve_left (not_not.2 ⟨h1, h2⟩)
  rw [e]
  refine .iInter fun m => .iInter fun n => .union (MeasurableSet.nullMeasurableSet ?_) (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_)
  · exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const measurable_snd.fst.ennreal_toReal)).compl
  · exact (measurable_snd measurableSet_Ioo).inter (measurableSet_lt hG measurable_const)

theorem fan_drops : P1806.FanAe Drops := by
  intro Ω Z _ _ _ _ T Φ h
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hneg : ∀ᵐ q ∂pairFanLaw Φ, ∀ s a, P1567.NegDense (Φ.path (q.2 s) a) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (P1567.fan_neg h))
  filter_upwards [hneg, P1376.typical_ae h] with q hN hq hr s a n d
  have hL : 0 ≤ q.1 * Φ.size (q.2 s) a := (mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])).le
  exact P1567.falls_scaled ((hq.pair s).1.regular a) (hN s a) hL (v := P661.nodeLim Φ n q.1 d (q.2 s) a) rfl rfl

/-- Jumps of both signs are dense in the life of every node. -/
def Both {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ (f : Bool) (u w : ℝ≥0), u < w → (w : ℝ) ≤ (life v).toReal → ∃ σ ∈ Ioo u w, G (path v) σ ≠ 0 ∧ decide (0 < G (path v) σ) = f

theorem both_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Both x.primary ω := by
  have hr : ∀ᵐ ω ∂x.primary.law, ∀ a, Rises (val (x.primary.limit ω) a) := by
    rcases P1621.kind_of_surface hx with h | ⟨n, h⟩
    · exact P1159.raw_has fanHas_rises rises_null h1 h3 h
    · exact P1159.exact_has fanHas_rises rises_null h1 h3 h
  have hd : ∀ᵐ ω ∂x.primary.law, ∀ a, Drops (val (x.primary.limit ω) a) := by
    rcases P1621.kind_of_surface hx with h | ⟨n, h⟩
    · exact P1806.raw_has fan_drops drops_null h1 h3 h
    · exact P1806.exact_has fan_drops drops_null h1 h3 h
  filter_upwards [hr, hd] with ω a1 a2 a v hv f u w huw hw
  cases f with
  | false =>
    have h := a2 a
    unfold val at h
    rw [hv] at h
    obtain ⟨σ, h4, h5⟩ := P1567.Falls.dense (v := v) (fun m n => h m n) huw hw
    exact ⟨σ, h4, h5.ne, decide_eq_false (not_lt.2 h5.le)⟩
  | true =>
    have h := a1 a
    unfold val at h
    rw [hv] at h
    obtain ⟨r, h5, h6⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 huw)
    obtain ⟨q, h7, h8⟩ := exists_rat_btwn h5
    have hq : (0 : ℝ) < q := u.2.trans_lt h7
    obtain ⟨σ, ⟨h9, h10⟩, h11⟩ := h q r (by exact_mod_cast hq.le) (by exact_mod_cast h8) (h6.le.trans hw)
    exact ⟨σ, ⟨NNReal.coe_lt_coe.1 (h7.trans h9), NNReal.coe_lt_coe.1 (h10.trans h6)⟩, h11.ne', decide_eq_true h11⟩

end CriticalFK.P2111
