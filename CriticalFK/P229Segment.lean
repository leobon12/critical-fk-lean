import CriticalFK.P229Grid
import CriticalFK.P229Mix
import CriticalFK.P229Recovery
import CriticalFK.P230Readout

/-! P229: full recovery for corner paths with a random split and for rescaled paths; matched
jumps give equal increments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P229
open S07 P151 S11

theorem fullRecovery_congr {f g : ℝ≥0 → ℝ} {T : ℝ≥0} {c : ℝ} (hv : ∀ u ≤ T, g u = c + f u)
    (hj : ∀ u ≤ T, MoT.Lev.jump f u = MoT.Lev.jump g u) (hf : FullRecovery f T) :
    FullRecovery g T := by
  intro η hη
  filter_upwards [hf η hη] with δ hn t ht
  have hs : largeSum f δ t = largeSum g δ t := by
    have h1 : largeJumps f δ t = largeJumps g δ t := by
      ext u
      refine and_congr_right fun hu => ?_
      rw [hj u (hu.2.trans ht)]
    unfold largeSum
    rw [h1]
    exact finsum_mem_congr rfl fun u hu => hj u (hu.1.2.trans ht)
  rw [hv t ht, hv 0 (zero_le (a := T)), ← hs, add_sub_add_left_eq_sub]
  exact hn t ht

/-- Both sides, before every time of the life. -/
def PathRecovery (v : CornerPath) : Prop :=
  ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a, FullRecovery (sidePath v a) T

theorem mix_recovery (h51 : L5_1) {α : Type} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] [StandardBorelSpace α] {z : α → ℝ × ℝ} (hz : Measurable z)
    (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)), PathRecovery v := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)),
      ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
        ∀ a, FullRecovery (fun t => coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine mix_of_raw h51 hz hq q (Φ := fun y => ∀ a,
      FullRecovery (fun t => coordinate a (y.val t)) q) ?_
    filter_upwards [raw_full] with w hw x a
    refine fullRecovery_congr (c := coordinate a x) (fun u hu => ?_) (fun u hu => ?_) (hw a q)
    · change coordinate a (x + w.val (min u q)) = _
      rw [min_eq_left hu, P164.coordinate_add]
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag x w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (coordinate a x) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a x (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv T hT a η hη
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
  have h4 : FullRecovery (sidePath v a) q :=
    fullRecovery_congr (c := 0) (fun u hu => by
      show coordinate a (v.2.val u) = 0 + coordinate a (v.2.val (min u q))
      rw [min_eq_left hu, zero_add])
      (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3
  exact (h4 η hη).mono fun n hn t ht => hn t (ht.trans hq1.le)

theorem rescaled_sum {b : ℝ≥0} (hb : 0 < b) {v w : CornerPath} (h : P230.Rescaled b v w)
    (a : Side) (δ : ℝ) (t : ℝ≥0) :
    largeSum (sidePath w a) δ (b * t) = b * largeSum (sidePath v a) (δ / b) t := by
  have hb' : (0 : ℝ) < b := hb
  have hj : ∀ u, MoT.Lev.jump (sidePath w a) (b * u) = b * MoT.Lev.jump (sidePath v a) u :=
    fun u => h.jump hb a u
  have e : largeJumps (sidePath w a) δ (b * t) =
      (fun u => b * u) '' largeJumps (sidePath v a) (δ / b) t := by
    ext u
    obtain ⟨u, rfl⟩ : ∃ u', u = b * u' := ⟨b⁻¹ * u, (mul_inv_cancel_left₀ hb.ne' u).symm⟩
    rw [(mul_right_injective₀ hb.ne').mem_set_image]
    unfold largeJumps
    simp only [mem_ofPred_eq, mem_Ioc, hj, abs_mul, abs_of_pos hb', div_lt_iff₀ hb', mul_comm (b : ℝ)]
    rw [mul_pos_iff_of_pos_left hb, mul_le_mul_iff_right₀ hb]
  unfold largeSum
  rw [e, finsum_mem_image (mul_right_injective₀ hb.ne').injOn, mul_finsum_mem]
  exact finsum_mem_congr rfl fun u _ => hj u

theorem rescaled_recovery {b : ℝ≥0} (hb : 0 < b) {v w : CornerPath} (h : P230.Rescaled b v w)
    (hv : PathRecovery v) : PathRecovery w := by
  have hb' : (0 : ℝ) < b := hb
  intro T hT a η hη
  have eT : b * (b⁻¹ * T) = T := mul_inv_cancel_left₀ hb.ne' T
  have h1 := hv (b⁻¹ * T) ((h.lt_life hb _).1 (by rwa [eT])) a (η / b) (div_pos hη hb')
  have h2 : Tendsto (fun δ : ℝ => δ / b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => δ / b) (𝓝 0) (𝓝 (0 / b)) := tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using div_pos hδ hb'
  filter_upwards [h2.eventually h1] with δ hδ t ht
  obtain ⟨t, rfl⟩ : ∃ u', t = b * u' := ⟨b⁻¹ * t, (mul_inv_cancel_left₀ hb.ne' t).symm⟩
  have ht' : t ≤ b⁻¹ * T := by
    rw [← eT] at ht; exact (mul_le_mul_iff_right₀ hb).1 ht
  have h3 := hδ t ht'
  have h0 : sidePath w a 0 = b * sidePath v a 0 := by
    have := h.side a 0; rwa [mul_zero] at this
  rw [rescaled_sum hb h, h.side, h0]
  have e : (b : ℝ) * sidePath v a t - b * sidePath v a 0 - b * largeSum (sidePath v a) (δ / b) t =
      b * (sidePath v a t - sidePath v a 0 - largeSum (sidePath v a) (δ / b) t) := by ring
  rw [e, abs_mul, abs_of_pos hb', mul_comm, ← lt_div_iff₀ hb']
  exact h3

/-- Times of the jumps in (s,t] with size above δ, off the designated set. -/
def keep (v : CornerPath) (a : Side) (s t : ℝ≥0) (F : Finset (ℝ≥0 × Side)) (δ : ℝ) : Set ℝ≥0 :=
  {u | u ∈ Ioc s t ∧ δ < |sideJump v a u| ∧ (u, a) ∉ F}

/-- **The increment off a finite set of jumps is the limit of the sums of the others.** -/
theorem increment_limit {v : CornerPath} (hv : PathRecovery v) (a : Side) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < v.1) (F : Finset (ℝ≥0 × Side)) :
    Tendsto (fun δ => ∑ᶠ u ∈ keep v a s t F δ, sideJump v a u) (𝓝[>] 0)
      (𝓝 (localIncrement v a s t F)) := by
  have hc := P164.coord_cadlag a v.2
  have h1 : ∀ r ≤ t, Tendsto (fun δ => largeSum (sidePath v a) δ r) (𝓝[>] 0)
      (𝓝 (sidePath v a r - sidePath v a 0)) := fun r hr => by
    refine Metric.tendsto_nhds.2 fun η hη => (hv t ht a η hη).mono fun δ hδ => ?_
    rw [dist_comm, Real.dist_eq]; exact hδ r hr
  have h2 : Tendsto (fun δ : ℝ => ∑ j ∈ F, if j.2 = a ∧ j.1 ∈ Ioc s t ∧ δ < |sideJump v a j.1|
      then sideJump v a j.1 else 0) (𝓝[>] 0)
      (𝓝 (∑ j ∈ F, if j.2 = a ∧ j.1 ∈ Ioc s t then sideJump v a j.1 else 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine tendsto_const_nhds.congr' ?_
    rcases eq_or_ne (sideJump v a j.1) 0 with h0 | h0
    · exact Eventually.of_forall fun δ => by rw [h0]; simp
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 h0)] with δ hδ
      simp only [hδ.2, and_true]
  have h3 := ((h1 t le_rfl).sub (h1 s hst)).sub h2
  have e : sidePath v a t - sidePath v a 0 - (sidePath v a s - sidePath v a 0) -
      (∑ j ∈ F, if j.2 = a ∧ j.1 ∈ Ioc s t then sideJump v a j.1 else 0) =
      localIncrement v a s t F := by unfold localIncrement; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have ft := finite_largeJumps hc hδ t
  have hsub : largeJumps (sidePath v a) δ s ⊆ largeJumps (sidePath v a) δ t :=
    fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hst⟩, hu.2⟩
  have e1 : largeSum (sidePath v a) δ t - largeSum (sidePath v a) δ s =
      ∑ᶠ u ∈ largeJumps (sidePath v a) δ t \ largeJumps (sidePath v a) δ s, sideJump v a u := by
    unfold largeSum
    rw [← finsum_mem_inter_add_sdiff (s := largeJumps (sidePath v a) δ t)
      (largeJumps (sidePath v a) δ s) ft, inter_eq_right.2 hsub, add_sub_cancel_left]
    rfl
  set S := largeJumps (sidePath v a) δ t \ largeJumps (sidePath v a) δ s with hS
  have fS : S.Finite := ft.subset sdiff_subset
  have eS : ∀ u, u ∈ S ↔ u ∈ Ioc s t ∧ δ < |sideJump v a u| := by
    intro u
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      exact ⟨⟨not_le.1 fun h => h6 ⟨⟨h4.1, h⟩, h5⟩, h4.2⟩, h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨⟨⟨zero_le.trans_lt h4.1, h4.2⟩, h5⟩, fun h => h4.1.not_ge h.1.2⟩
  rw [e1, ← finsum_mem_inter_add_sdiff (s := S) {u | (u, a) ∈ F} fS]
  have e2 : S \ {u | (u, a) ∈ F} = keep v a s t F δ := by
    ext u
    rw [Set.mem_sdiff, eS]
    exact and_assoc
  have e3 : ∑ᶠ u ∈ S ∩ {u | (u, a) ∈ F}, sideJump v a u =
      ∑ j ∈ F, if j.2 = a ∧ j.1 ∈ Ioc s t ∧ δ < |sideJump v a j.1| then sideJump v a j.1 else 0 := by
    have fI := fS.subset (inter_subset_left (t := {u | (u, a) ∈ F}))
    rw [finsum_mem_eq_finite_toFinset_sum _ fI, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun u _ => (u, a)) (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨h4, h5⟩ := fI.mem_toFinset.1 hu
      exact Finset.mem_filter.2 ⟨h5, rfl, (eS u).1 h4⟩
    · rintro ⟨u, a'⟩ hj
      obtain ⟨h4, rfl, h5⟩ := Finset.mem_filter.1 hj
      exact fI.mem_toFinset.2 ⟨(eS u).2 h5, h4⟩
    · intro u _; rfl
    · rintro ⟨u, a'⟩ hj
      obtain ⟨h4, rfl, h5⟩ := Finset.mem_filter.1 hj
      rfl
    · intro u _; rfl
  rw [e2, e3, add_sub_cancel_left]

end CriticalFK.P229
