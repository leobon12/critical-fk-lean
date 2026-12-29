import CriticalFK.P2185Plan

/-! P2229: the way to a landing has a density (`P2185.Gap1` = `JumpLaw`).
For one raw symmetric Cauchy path: past and future of a rational time q before the jump are independent, the value at q has a density and the jump values of the future are countably many. Then to the corner path before its end, to the split by a mixture, to `limPath` by scaling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2229
open S08 S07 I01 P1645 P143 P1644 P2185 F04 ProbabilityTheory
open P1153 (path tot)

variable {μ : Measure SP}

/-! ## One raw path -/

/-- The value at a positive time has a density. -/
theorem value_null (hμ : IsC μ) {q : ℝ≥0} (hq : 0 < q) {Z : Set ℝ} (hZ : MeasurableSet Z) (h0 : volume Z = 0) : ∀ᵐ w ∂μ, w.val q ∉ Z := by
  have hne := SmallBall.scale_ne_zero hq
  have h : cauchyMeasure 0 (cauchyTimeScale q) ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero _ hne]
    exact withDensity_absolutelyContinuous _ _
  exact measure_eq_zero_iff_ae_notMem.1 (((hμ.law q).measure_eq hZ).trans (h h0))

/-- The first path at q and a jump value of the second path add up to a point of Z. -/
def Sum2 (q : ℝ≥0) (Z : Set ℝ) : Set (SP × SP) := {x | ∃ t : ℝ≥0, J x.2.val t ∧ x.1.val q + x.2.val t ∈ Z}

theorem sum_null (q : ℝ≥0) {Z : Set ℝ} (hZ : MeasurableSet Z) (ν : Measure (SP × SP)) [SFinite ν] : NullMeasurableSet (Sum2 q Z) ν := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν (E := {x : (SP × SP) × ℝ≥0 | J x.1.2.val x.2 ∧ x.1.1.val q + x.1.2.val x.2 ∈ Z}) ?_
  exact (meas_J measurable_fst.snd measurable_snd).inter ((((measurable_eval q).comp measurable_fst.fst).add (meas_val measurable_fst.snd measurable_snd)) hZ)

theorem raw_one (hμ : IsC μ) {Z : Set ℝ} (hZ : MeasurableSet Z) (h0 : volume Z = 0) : ∀ᵐ w ∂μ, ∀ t, J w.val t → w.val t - w.val 0 ∉ Z := by
  have := hμ.prob
  have key : ∀ q : ℝ≥0, 0 < q → ∀ᵐ w ∂μ, (stopS q w, shift q w) ∉ Sum2 q Z := fun q hq => by
    refine split_ae hμ q (fun ν _ => sum_null q hZ ν) ?_
    have h1 : ∀ᵐ x ∂μ.prod μ, x ∉ (Prod.swap ⁻¹' Sum2 q Z : Set (SP × SP)) := by
      refine ae_swap ((sum_null q hZ ((μ.prod μ).map Prod.swap)).preimage ⟨measurable_swap, Measure.AbsolutelyContinuous.rfl⟩) (.of_forall fun v => ?_)
      have hc : {t | J v.val t}.Countable := MoT.S32L4.countable_jumps v.property
      have h2 : ∀ᵐ w ∂μ, ∀ t ∈ {t | J v.val t}, w.val q ∉ (fun y => y + v.val t) ⁻¹' Z := (ae_ball_iff hc).2 fun t _ =>
        value_null hμ hq (measurable_add_const _ hZ) ((measure_preimage_add_right volume _ _).trans h0)
      filter_upwards [h2] with w hw
      rintro ⟨t, h3, h4⟩
      exact hw t h3 h4
    have h2 : ∀ᵐ x ∂μ.prod μ, x ∉ Sum2 q Z := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with w hw
    filter_upwards [hw] with v hv
    rintro ⟨t, h3, h4⟩
    refine hv ⟨t, h3, ?_⟩
    rwa [stopS_val, min_self] at h4
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun h : 0 < TopologicalSpace.denseSeq ℝ≥0 n => key _ h, hμ.levy.zero] with w hw hz t ht hv
  obtain ⟨q, ⟨h1, h2⟩, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (P1676.jump_pos ht)) |>.elim fun n h => (⟨_, h, n, rfl⟩ : ∃ q, q ∈ Ioo 0 t ∧ ∃ n, TopologicalSpace.denseSeq ℝ≥0 n = q)
  refine hw n h1 ⟨t - TopologicalSpace.denseSeq ℝ≥0 n, ?_, ?_⟩
  · change Function.leftLim _ _ ≠ _
    rw [P1676.shift_left h2, P1676.shift_at h2]
    exact fun e => ht (sub_left_injective e)
  · change w.val (min _ _) + _ ∈ Z
    rw [min_self, P1676.shift_at h2, add_sub_cancel]
    have hz' : w.val 0 = 0 := hz
    rwa [hz', sub_zero] at hv

/-! ## The pair before the end -/

/-- A way to a landing before H lies in Z. -/
def Near (Z : Set ℝ) (H : ℝ≥0) (w : RawPath) : Prop := ∃ t : ℝ≥0, t < H ∧ ∃ i, J (two w i).val t ∧ (two w i).val t - (two w i).val 0 ∈ Z

theorem near_null {Z : Set ℝ} (hZ : MeasurableSet Z) (H : ℝ≥0) (μ : Measure RawPath) [SFinite μ] : NullMeasurableSet {w | Near Z H w} μ := by
  have hk : ∀ i, Measurable fun q : RawPath × ℝ≥0 => two q.1 i := fun i => (measurable_pi_apply i).comp (measurable_two.comp measurable_fst)
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : RawPath × ℝ≥0 | q.2 < H ∧ ∃ i, J (two q.1 i).val q.2 ∧ (two q.1 i).val q.2 - (two q.1 i).val 0 ∈ Z}) ?_
  refine (measurableSet_lt measurable_snd measurable_const).inter ?_
  change MeasurableSet {q : RawPath × ℝ≥0 | ∃ i, J (two q.1 i).val q.2 ∧ (two q.1 i).val q.2 - (two q.1 i).val 0 ∈ Z}
  simp only [ofPred_exists]
  exact .iUnion fun i => (meas_J (hk i) measurable_snd).inter (((meas_val (hk i) measurable_snd).sub (meas_val (hk i) measurable_const)) hZ)

/-- `Near` does not change under a translation, and reads the path only before H. -/
theorem near_sh {Z : Set ℝ} {H : ℝ≥0} {c : ℝ × ℝ} {w w' : RawPath} (h : ∀ r < H, w'.val r = c + w.val r) (hn : Near Z H w) : Near Z H w' := by
  obtain ⟨t, h1, i, h2, h3⟩ := hn
  have S := sh_two h i
  refine ⟨t, h1, i, S.jump (two w i).property h1 h2, ?_⟩
  rw [S t h1, S 0 (zero_le.trans_lt h1), add_sub_add_left_eq_sub]
  exact h3

theorem raw_pair_miss {P : Measure RawPath} (hP : IsRawCauchyLaw P) {Z : Set ℝ} (hZ : MeasurableSet Z) (h0 : volume Z = 0) : ∀ᵐ w ∂P, ∀ H, ¬ Near Z H w := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have one := raw_one hμ hZ h0
  filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae one), hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae one)] with w h1 h2 H
  rintro ⟨t, -, i, h3, h4⟩
  fin_cases i
  · exact h1 t h3 h4
  · exact h2 t h3 h4

theorem corner_way {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {Z : Set ℝ} (hZ : MeasurableSet Z) (h0 : volume Z = 0) :
    ∀ᵐ v ∂cornerLaw z, ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ i, J (two v.2 i).val t → (two v.2 i).val t - (two v.2 i).val 0 ∉ Z := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ n : ℕ, (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) < v.1 → P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) v.2 ∉ {w : RawPath | Near Z (TopologicalSpace.denseSeq ℝ≥0 n) w} := by
    refine ae_all_iff.2 fun n => P149.corner_prefix_avoids hQ _ (fun μ _ => near_null hZ _ μ) ?_
    filter_upwards [raw_pair_miss hP hZ h0] with w hw hn
    refine hw _ (near_sh (c := -z) (fun r hr => ?_) hn)
    have e : (P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) (P145.shiftPath z w)).val r = z + w.val r := by
      change z + w.val (min r _) = _; rw [min_eq_left hr.le]
    rw [e, neg_add_cancel_left]
  filter_upwards [h1] with v hv t ht i h4 h5
  obtain ⟨n, h2, h3⟩ := exists_dn ht
  refine hv n h3 (near_sh (c := 0) (w := v.2) (fun r hr => ?_) ⟨t, h2, i, h4, h5⟩)
  rw [zero_add]; change v.2.val (min r _) = _; rw [min_eq_left hr.le]

/-! ## The split -/

/-- What must not happen: a start in Z, or a way to a landing in Z. -/
def Hit (Z : Set ℝ) (w : S12.SidePath) : Prop := ∃ τ : ℝ≥0, ∃ s, sideVal w s 0 ∈ Z ∨ (0 < tot w τ ∧ J (sideVal w s) τ ∧ sideVal w s τ - sideVal w s 0 ∈ Z)

theorem hit_null {Z : Set ℝ} (hZ : MeasurableSet Z) (μ : Measure S12.SidePath) [SFinite μ] : NullMeasurableSet {w | Hit Z w} μ := by
  have m : Measurable fun w : S12.SidePath => ((), w) := measurable_const.prodMk measurable_id
  exact (land_null (X := Unit) (A := Prod.snd ⁻¹' Z) (measurable_snd hZ) (μ.map fun w => ((), w))).preimage ⟨m, Measure.AbsolutelyContinuous.rfl⟩

theorem Gap1_of : CriticalFK.P2185.Gap1 := by
  intro L hL Z hZ h0
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf := split_finite
  have hn : NullMeasurableSet {v | ¬ Hit Z (P661.limPath v L)} (uniformSplitLaw 1) :=
    ((hit_null hZ ((uniformSplitLaw 1).map fun v => P661.limPath v L)).preimage ⟨P1677.measurable_lim L, Measure.AbsolutelyContinuous.rfl⟩).compl
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => L * x) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left hL.ne']
    exact Measure.smul_absolutelyContinuous
  have hm : MeasurableSet ((fun x : ℝ => L * x) ⁻¹' Z) := hq.measurable hZ
  have hz0 : volume ((fun x : ℝ => L * x) ⁻¹' Z) = 0 := hq.preimage_null h0
  have hr1 : ∀ᵐ u : ℝ, L * u ∉ Z := measure_eq_zero_iff_ae_notMem.1 hz0
  have hr2 : ∀ᵐ u : ℝ, L * (1 - u) ∉ Z := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).quasiMeasurePreserving.ae hr1
  have main : ∀ᵐ v ∂uniformSplitLaw 1, ¬ Hit Z (P661.limPath v L) := by
    refine ae_mix hk.aemeasurable hn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hr1, ae_restrict_of_ae hr2] with u hu u1 u2
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    filter_upwards [corner_way hz hm hz0, (P149.L5_1_of.2 _ hz).2.1, (P149.L5_1_of.2 _ hz).1.2.2.1] with v h1 hr hs
    rintro ⟨t, s, h2 | ⟨h2, h3, h4⟩⟩
    · have e : v.2.val (P1677.fac L * 0) = (1 * u, 1 * (1 - u)) := by rw [mul_zero]; exact hs.1
      cases s
      · have e1 : sideVal (P661.limPath v L) .left 0 = L * u := by
          change L * (v.2.val (P1677.fac L * 0)).1 = _; rw [e, one_mul]
        exact u1 (e1 ▸ h2)
      · have e1 : sideVal (P661.limPath v L) .right 0 = L * (1 - u) := by
          change L * (v.2.val (P1677.fac L * 0)).2 = _; rw [e]; simp only [one_mul]
        exact u2 (e1 ▸ h2)
    · rw [P1677.tot_limPath] at h2
      have h5 : ((P1677.fac L * t : ℝ≥0) : ℝ≥0∞) < v.1 := by
        by_contra hn
        rw [hr.2.2.2.2.2.1 _ (not_lt.1 hn)] at h2
        simp at h2
      have D : Dil L (P1677.fac L) (two v.2 (ix s)).val (sideVal (P661.limPath v L) s) :=
        ⟨hL, P1677.fac_pos hL, fun t => by cases s <;> rfl, (two v.2 (ix s)).property⟩
      refine h1 _ h5 (ix s) (D.jump h3) ?_
      rw [D.eq, D.eq, mul_zero, ← mul_sub] at h4
      exact h4
  filter_upwards [main] with v hv s
  exact ⟨fun h => hv ⟨0, s, .inl h⟩, fun τ h1 h2 h3 => hv ⟨τ, s, .inr ⟨h1, h2, h3⟩⟩⟩

end CriticalFK.P2229
