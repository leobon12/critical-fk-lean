import CriticalFK.P229Segment
import CriticalFK.P1645Equal
import CriticalFK.P1376Free
import CriticalFK.P1881Limit
import CriticalFK.P1160Conv
import CriticalFK.P1644Corner

/-! P1772: the corner path of a typical step has the clock of its positive jumps and the compensated sums of its jumps for real
cutoffs, before every time of its life; both are kept when the path is scaled. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open P229 P151 S07 S48

/-- Clock and compensated sum of a side of a path up to the time T. -/
def Clean (f : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop := FullRecovery f T ∧ SideClock f T

/-- Both sides, before every time of the life. -/
structure CleanCorner (v : CornerPath) : Prop where
  clean : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a, Clean (sidePath v a) T
  one : ∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0

theorem mix_clock (h51 : L5_1) {α : Type} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] [StandardBorelSpace α] {z : α → ℝ × ℝ} (hz : Measurable z)
    (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)), ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a, SideClock (sidePath v a) T := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)),
      ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
        ∀ a, SideClock (fun t => coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine mix_of_raw h51 hz hq q (Φ := fun y => ∀ a,
      SideClock (fun t => coordinate a (y.val t)) q) ?_
    filter_upwards [raw_clock] with w hw x a
    refine sideClock_congr (fun u hu => ?_) (hw a q)
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag x w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (coordinate a x) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a x (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv T hT a
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
  exact (sideClock_congr (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3).mono
    (Iic_subset_Iic.mpr hq1.le)

instance unit_probability : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

theorem split_one : ∀ᵐ v ∂uniformSplitLaw 1, ∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0 := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  have m : Measurable fun v : CornerPath => (F04.Jumps.leftPath v.2, F04.Jumps.rightPath v.2) :=
    (F04.Jumps.measurable_leftPath.comp measurable_snd).prodMk (F04.Jumps.measurable_rightPath.comp measurable_snd)
  have e : {v : CornerPath | ∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0} =
      ((fun v : CornerPath => (F04.Jumps.leftPath v.2, F04.Jumps.rightPath v.2)) ⁻¹' F04.Jumps.commonJumps)ᶜ := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, F04.Jumps.commonJumps, not_exists, not_and_or, not_not]
    refine forall_congr' fun t => or_congr ?_ ?_
    · exact sub_eq_zero.trans eq_comm
    · exact sub_eq_zero.trans eq_comm
  refine P1644.ae_mix hk.aemeasurable ?_ ?_
  · rw [e]
    exact ((F04.Jumps.nullMeasurable_commonJumps ((uniformSplitLaw 1).map _)).preimage ⟨m, Measure.AbsolutelyContinuous.rfl⟩).compl
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    exact ((P149.L5_1_of.2 _ hz).2.1).mono fun v hv => hv.2.2.2.2.2.2

theorem split_clean : ∀ᵐ v ∂uniformSplitLaw 1, CleanCorner v := by
  have hz : Measurable fun u : ℝ => (1 * u, 1 * (1 - u)) := by fun_prop
  have hq : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    constructor
    · simpa using hu.1
    · simpa using hu.2
  filter_upwards [mix_recovery P149.L5_1_of hz hq, mix_clock P149.L5_1_of hz hq, split_one] with v h1 h2 h3 using
    ⟨fun T hT a => ⟨h1 T hT a, h2 T hT a⟩, h3⟩

/-- A Borel set of clean corner paths, of full measure. -/
theorem clean_set : ∃ S : Set CornerPath, MeasurableSet S ∧ (∀ v ∈ S, CleanCorner v) ∧ ∀ᵐ v ∂uniformSplitLaw 1, v ∈ S := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 split_clean)
  exact ⟨Nᶜ, hNm.compl, fun v hv => by by_contra h; exact hv (hN h), measure_eq_zero_iff_ae_notMem.1 h0⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- All paths of a typical pair of fans are in the set. -/
theorem fan_in {S : Set CornerPath} (hS : ∀ᵐ v ∂uniformSplitLaw 1, v ∈ S) {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ q ∂pairFanLaw Φ, ∀ (s : Bool) a, Φ.path (q.2 s) a ∈ S := by
  have h1 := hS
  rw [← (P488.path_law h.1).map_eq] at h1
  have h2 : ∀ᵐ z ∂Φ.law, ∀ a, Φ.path z a ∈ S := ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  exact ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h2)

/-! ### Scaling -/

theorem scaled_jump {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) {L : ℝ} {b : ℝ≥0} (hb : 0 < b) (h : ∀ t, g (b * t) = L * f t) (t : ℝ≥0) :
    MoT.Lev.jump g (b * t) = L * MoT.Lev.jump f t := by
  have e : g = fun s => L * f (b⁻¹ * s) := by
    funext s; rw [← h, mul_inv_cancel_left₀ hb.ne']
  unfold MoT.Lev.jump
  rw [h, mul_sub]
  congr 1
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [mul_zero, leftLim_eq_of_eq_bot _ h0, leftLim_eq_of_eq_bot _ h0, ← h, mul_zero]
  have ht : 0 < t := pos_iff_ne_zero.2 ht
  have hbt : 0 < b * t := mul_pos hb ht
  have : (𝓝[<] (b * t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hbt⟩
  refine leftLim_eq_of_tendsto ?_
  rw [e]
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
  have h1 : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := tendsto_leftLim_of_tendsto ⟨l, hl⟩
  have h2 : Tendsto (fun s : ℝ≥0 => b⁻¹ * s) (𝓝[<] (b * t)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ≥0 => b⁻¹ * s) (𝓝 (b * t)) (𝓝 (b⁻¹ * (b * t))) := by
        exact (continuous_const.mul continuous_id).tendsto _
      rw [inv_mul_cancel_left₀ hb.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s < b * t at hs
      change b⁻¹ * s < t
      rwa [inv_mul_lt_iff₀ hb]
  exact (h1.comp h2).const_mul L

theorem scaled_clean {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) {L : ℝ} (hL : 0 < L) (h : ∀ t, g (L.toNNReal * t) = L * f t) {T : ℝ≥0}
    (hc : Clean f T) : Clean g (L.toNNReal * T) := by
  set b := L.toNNReal with hbd
  have hb : 0 < b := Real.toNNReal_pos.2 hL
  have hbL : (b : ℝ) = L := Real.coe_toNNReal _ hL.le
  have hj := scaled_jump hf hb h
  have hle : ∀ {t}, t ≤ b * T → ∃ u ≤ T, t = b * u := fun {t} ht =>
    ⟨b⁻¹ * t, by rwa [inv_mul_le_iff₀ hb], (mul_inv_cancel_left₀ hb.ne' t).symm⟩
  have h2 : Tendsto (fun δ : ℝ => δ / L) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => δ / L) (𝓝 0) (𝓝 (0 / L)) := tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using div_pos hδ hL
  constructor
  · intro η hη
    filter_upwards [h2.eventually (hc.1 (η / L) (div_pos hη hL))] with δ hδ t ht
    obtain ⟨u, hu, rfl⟩ := hle ht
    have e : largeJumps g δ (b * u) = (fun s => b * s) '' largeJumps f (δ / L) u := by
      ext s
      obtain ⟨s, rfl⟩ : ∃ s', s = b * s' := ⟨b⁻¹ * s, (mul_inv_cancel_left₀ hb.ne' s).symm⟩
      rw [(mul_right_injective₀ hb.ne').mem_set_image]
      unfold largeJumps
      simp only [mem_ofPred_eq, mem_Ioc, hj, abs_mul, abs_of_pos hL, div_lt_iff₀ hL, mul_comm L]
      rw [mul_pos_iff_of_pos_left hb, mul_le_mul_iff_right₀ hb]
    have e2 : largeSum g δ (b * u) = L * largeSum f (δ / L) u := by
      unfold largeSum
      rw [e, finsum_mem_image (mul_right_injective₀ hb.ne').injOn, mul_finsum_mem]
      exact finsum_mem_congr rfl fun u _ => hj u
    have h0 : g 0 = L * f 0 := by have := h 0; rwa [mul_zero] at this
    rw [e2, h, h0, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos hL, mul_comm, ← lt_div_iff₀ hL]
    exact hδ u hu
  · unfold SideClock
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [h2.eventually (Metric.tendstoUniformlyOn_iff.1 hc.2 (η / L) (div_pos hη hL))] with δ hδ t ht
    obtain ⟨u, hu, rfl⟩ := hle ht
    have e : bigJumps g δ (b * u) = (fun s => b * s) '' bigJumps f (δ / L) u := by
      ext s
      obtain ⟨s, rfl⟩ : ∃ s', s = b * s' := ⟨b⁻¹ * s, (mul_inv_cancel_left₀ hb.ne' s).symm⟩
      rw [(mul_right_injective₀ hb.ne').mem_set_image]
      unfold bigJumps
      simp only [mem_ofPred_eq, mem_Ioc, hj, div_lt_iff₀ hL, mul_comm L]
      rw [mul_pos_iff_of_pos_left hb, mul_le_mul_iff_right₀ hb]
    have h3 := hδ u hu
    rw [e, ncard_image_of_injective _ (mul_right_injective₀ hb.ne'), Real.dist_eq]
    rw [Real.dist_eq, lt_div_iff₀ hL] at h3
    rw [NNReal.coe_mul, hbL]
    have h4 : L * (u : ℝ) - 2 * δ * ((bigJumps f (δ / L) u).ncard : ℝ) = (u - 2 * (δ / L) * ((bigJumps f (δ / L) u).ncard : ℝ)) * L := by
      field_simp
    rw [h4, abs_mul, abs_of_pos hL]
    exact h3

theorem coord_cadlag (w : S12.SidePath) (a : Fin 2) : IsCadlag fun t => w t a :=
  w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u a) (by fun_prop)

theorem lim_coord (v : CornerPath) {L : ℝ} (hL : 0 < L) (t : ℝ≥0) (a : Fin 2) :
    P661.limPath v L (L.toNNReal * t) a = L * sidePath v (P1881.sideOf a) t := by
  have h : Real.toNNReal L⁻¹ * (L.toNNReal * t) = t := by
    rw [← mul_assoc, ← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one, one_mul]
  rw [P661.limPath_apply, h]
  fin_cases a <;> rfl

/-- What is used of the path w of a node with the life ℓ. -/
structure Route (w : S12.SidePath) (ℓ : ℝ≥0∞) : Prop where
  clean : ∀ T : ℝ≥0, (T : ℝ≥0∞) < ℓ → ∀ a : Fin 2, Clean (fun t => w t a) T
  one : ∀ t, MoT.Lev.jump (fun t => w t 0) t = 0 ∨ MoT.Lev.jump (fun t => w t 1) t = 0

theorem route_lim {v : CornerPath} (hc : CleanCorner v) {L : ℝ} (hL : 0 < L) :
    Route (P661.limPath v L) (ENNReal.ofReal (L * v.1.toReal)) := by
  have hb : 0 < L.toNNReal := Real.toNNReal_pos.2 hL
  constructor
  · intro T hT a
    have hv : v.1 ≠ ⊤ := by rintro h; simp [h] at hT
    obtain ⟨u, rfl⟩ : ∃ u, T = L.toNNReal * u := ⟨L.toNNReal⁻¹ * T, (mul_inv_cancel_left₀ hb.ne' T).symm⟩
    refine scaled_clean (P164.coord_cadlag (P1881.sideOf a) v.2) hL (fun t => lim_coord v hL t a) (hc.clean u ?_ _)
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal, NNReal.coe_mul, Real.coe_toNNReal _ hL.le,
      mul_lt_mul_iff_right₀ hL] at hT
    rwa [← ENNReal.ofReal_toReal hv, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal]
  · intro t
    obtain ⟨u, rfl⟩ : ∃ u, t = L.toNNReal * u := ⟨L.toNNReal⁻¹ * t, (mul_inv_cancel_left₀ hb.ne' t).symm⟩
    rw [scaled_jump (P164.coord_cadlag (P1881.sideOf 0) v.2) hb (fun t => lim_coord v hL t 0),
      scaled_jump (P164.coord_cadlag (P1881.sideOf 1) v.2) hb (fun t => lim_coord v hL t 1)]
    rcases hc.one u with h | h
    · left; exact mul_eq_zero_of_right _ h
    · right; exact mul_eq_zero_of_right _ h

end CriticalFK.P1772
