import CriticalFK.P32MinimumAvoidance
import CriticalFK.F04DisjointJumps
import CriticalFK.P1311Jump

/-! P1806: just before a jump of the pair no side is at a running minimum. For the side which jumps this is `P32.RecordPath.Good.noLeftMin`;
the other side is independent of the jump times, and a fixed time is almost surely not a record. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1806
open F04 S07 P662

/-- Just before `t` the path is strictly below its left limit at `t`. -/
def Dip (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := ∀ u < t, ∃ σ, u < σ ∧ σ < t ∧ x σ < Function.leftLim x t

/-- The countable form. -/
theorem dip_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) : Dip x t ↔
    ∀ n, denseSeq ℝ≥0 n < t → ∃ m, denseSeq ℝ≥0 n < denseSeq ℝ≥0 m ∧ denseSeq ℝ≥0 m < t ∧ x (denseSeq ℝ≥0 m) < Function.leftLim x t := by
  constructor
  · intro h n hn
    obtain ⟨σ, h1, h2, h3⟩ := h _ hn
    have h4 : ∀ᶠ r in 𝓝[>] σ, x r < Function.leftLim x t := (hx.isRightContinuous σ).eventually_lt_const h3
    obtain ⟨b, hb, h5⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h4
    obtain ⟨m, hm⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_min (show σ < b from hb) h2))
    exact ⟨m, h1.trans hm.1, hm.2.trans_le (min_le_right _ _), h5 ⟨hm.1, hm.2.trans_le (min_le_left _ _)⟩⟩
  · intro h u hu
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
    obtain ⟨m, h1, h2, h3⟩ := h n hn.2
    exact ⟨_, hn.1.trans h1, h2, h3⟩

theorem dip_measurable {A : Type*} [MeasurableSpace A] {X : A → ℝ≥0 → ℝ} (hm : ∀ t, Measurable fun a => X a t) (hc : ∀ a, IsCadlag (X a)) :
    MeasurableSet {p : A × ℝ≥0 | Dip (X p.1) p.2} := by
  have hl : Measurable fun p : A × ℝ≥0 => Function.leftLim (X p.1) p.2 := MoT.S27F4.measurable_joint_left (X := fun t a => X a t) hm hc
  have e : {p : A × ℝ≥0 | Dip (X p.1) p.2} = ⋂ n, ({p | denseSeq ℝ≥0 n < p.2}ᶜ ∪ ⋃ m, ({p | denseSeq ℝ≥0 n < denseSeq ℝ≥0 m} ∩
      ({p | denseSeq ℝ≥0 m < p.2} ∩ {p | X p.1 (denseSeq ℝ≥0 m) < Function.leftLim (X p.1) p.2}))) := by
    ext p
    simp only [mem_ofPred_eq, dip_iff (hc p.1), mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, ← imp_iff_not_or]
  rw [e]
  exact .iInter fun n => (measurableSet_lt measurable_const measurable_snd).compl.union (.iUnion fun m => (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt ((hm _).comp measurable_fst) hl)))

/-- Two paths which differ by a constant before `t`. -/
theorem Dip.congr {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) {t : ℝ≥0} (ht : 0 < t) {c : ℝ} (h : ∀ r < t, y r = c + x r)
    (hd : Dip x t) : Dip y t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have e : Function.leftLim y t = c + Function.leftLim x t := by
    refine tendsto_nhds_unique (hy.tendsto_nhdsLT_leftLim t) (((hx.tendsto_nhdsLT_leftLim t).const_add c).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using (h r hr).symm
  intro u hu
  obtain ⟨σ, h1, h2, h3⟩ := hd u hu
  exact ⟨σ, h1, h2, by rw [h σ h2, e]; linarith⟩

/-- A fixed time. -/
theorem dip_fixed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : P32.CauchyProcess X P)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, Dip (MoT.Lev.path X ω) t := by
  have h1 : ∀ᵐ ω ∂P, ∀ n, denseSeq ℝ≥0 n < t →
      t - denseSeq ℝ≥0 n ∉ MoT.Lev.infSet (P32.Splice.after (denseSeq ℝ≥0 n) (MoT.Lev.path X ω)) := ae_all_iff.2 fun n => by
    by_cases hn : denseSeq ℝ≥0 n < t
    · have h := hX.after (denseSeq ℝ≥0 n)
      exact (P32.CauchyRecords.not_record_at h.levy h.meas h.law (tsub_pos_of_lt hn)).mono fun ω h _ => h
    · exact .of_forall fun ω h => absurd h hn
  filter_upwards [h1, F04.Jumps.no_fixed_jump hX.levy t] with ω h2 h3 u hu
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
  have h4 := h2 n hn.2
  rw [P32.RecordPath.mem_infSet_iff (x := P32.Splice.after (denseSeq ℝ≥0 n) (MoT.Lev.path X ω)) ((hX.after (denseSeq ℝ≥0 n)).cadlag ω)] at h4
  push Not at h4
  obtain ⟨s, h5, h6⟩ := h4
  have e : denseSeq ℝ≥0 n + (t - denseSeq ℝ≥0 n) = t := add_tsub_cancel_of_le hn.2.le
  simp only [P32.Splice.after, e] at h6
  have h7 : X (denseSeq ℝ≥0 n + s) ω < X t ω := lt_of_not_ge fun h9 => absurd h6 (not_lt.2 (sub_le_sub_right h9 _))
  have h8 : denseSeq ℝ≥0 n + s ≤ t := (add_le_add le_rfl h5).trans_eq e
  refine ⟨_, hn.1.trans_le le_self_add, h8.lt_of_ne fun he => ?_, h7.trans_eq h3.symm⟩
  rw [he] at h7
  exact lt_irrefl _ h7

/-- The first path jumps, and the second one is at a running minimum. -/
def cross : Set (Jumps.ScalarPath × Jumps.ScalarPath) :=
  {p | ∃ t, 0 < t ∧ Function.leftLim p.1.val t ≠ p.1.val t ∧ ¬ Dip p.2.val t}

theorem scalar_eval (t : ℝ≥0) : Measurable fun w : Jumps.ScalarPath => w.val t := (measurable_pi_apply t).comp measurable_subtype_coe

theorem cross_null (Q R : Measure Jumps.ScalarPath) [SFinite Q] [SFinite R] (hR : ∀ t, 0 < t → ∀ᵐ w ∂ R, Dip w.val t) : Q.prod R cross = 0 := by
  have hn : NullMeasurableSet cross (Q.prod R) := by
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) (Q.prod R)
      (E := {q | 0 < q.2 ∧ Function.leftLim q.1.1.val q.2 ≠ q.1.1.val q.2 ∧ ¬ Dip q.1.2.val q.2}) ?_
    have hL : Measurable (fun q : (Jumps.ScalarPath × Jumps.ScalarPath) × ℝ≥0 => (q.1.1, q.2)) := measurable_fst.fst.prodMk measurable_snd
    have hR : Measurable (fun q : (Jumps.ScalarPath × Jumps.ScalarPath) × ℝ≥0 => (q.1.2, q.2)) := measurable_fst.snd.prodMk measurable_snd
    exact (measurableSet_lt measurable_const measurable_snd).inter ((measurableSet_eq_fun (MoT.S32L5.measurable_cadLeft.comp hL)
      (MoT.Lev.measurable_cadEval.comp hL)).compl.inter (hR (dip_measurable (X := fun w : Jumps.ScalarPath => w.val) scalar_eval fun w => w.2)).compl)
  rw [Measure.prod_apply₀ hn]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => ?_)
  have hc := MoT.S32L4.countable_jumps w.property
  have h : ∀ᵐ v ∂ R, ∀ t ∈ {t | Function.leftLim w.val t ≠ w.val t}, 0 < t → Dip v.val t :=
    (ae_ball_iff hc).2 fun t _ => by
      by_cases ht : 0 < t
      · exact (hR t ht).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h ht
  exact measure_eq_zero_iff_ae_notMem.2 (h.mono fun v hv ⟨t, h0, h1, h2⟩ => h2 (hv t h1 h0))

/-- The two sides, as scalar paths. -/
def sideOf (a : Side) (w : RawPath) : Jumps.ScalarPath := ⟨sidePath (0, w) a, P142.cadlag_side (0, w) a⟩

theorem sideOf_measurable (a : Side) : Measurable (sideOf a) :=
  (Measurable.of_eval fun t => (P142.measurable_side a t).comp (measurable_const.prodMk measurable_id)).subtype_mk

theorem raw_cauchy {P : Measure RawPath} (hP : IsRawCauchyLaw P) (a : Side) : P32.CauchyProcess (fun t w => sidePath (0, w) a t) P := by
  cases a
  exacts [P32.CauchyProcess.coordinate hP false, P32.CauchyProcess.coordinate hP true]

theorem raw_cross {P : Measure RawPath} (hP : IsRawCauchyLaw P) {a b : Side} (hi : IndepFun (sideOf a) (sideOf b) P) :
    ∀ᵐ w ∂P, ∀ t, 0 < t → sideJump (0, w) a t ≠ 0 → Dip (sidePath (0, w) b) t := by
  have := hP.1
  have : IsProbabilityMeasure (P.map (sideOf a)) := (Measure.isProbabilityMeasure_map_iff (sideOf_measurable a).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (sideOf b)) := (Measure.isProbabilityMeasure_map_iff (sideOf_measurable b).aemeasurable).2 inferInstance
  have hR : ∀ t, 0 < t → ∀ᵐ w ∂P.map (sideOf b), Dip w.val t := fun t _ => by
    refine (ae_map_iff (sideOf_measurable b).aemeasurable ?_).2 (dip_fixed (raw_cauchy hP b) t)
    exact measurable_prodMk_right (dip_measurable (X := fun w : Jumps.ScalarPath => w.val) scalar_eval fun w => w.2)
  have hp : MeasurePreserving (fun w => (sideOf a w, sideOf b w)) P ((P.map (sideOf a)).prod (P.map (sideOf b))) :=
    ⟨(sideOf_measurable a).prodMk (sideOf_measurable b),
      (indepFun_iff_map_prod_eq_prod_map_map (sideOf_measurable a).aemeasurable (sideOf_measurable b).aemeasurable).1 hi⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 (cross_null _ _ hR))] with w hw t ht hj
  by_contra h
  exact hw ⟨t, ht, fun he => hj (sub_eq_zero.2 he.symm), h⟩

theorem raw_indep {P : Measure RawPath} (hP : IsRawCauchyLaw P) : IndepFun (sideOf .left) (sideOf .right) P := by
  change Indep (MeasurableSpace.comap (sideOf .left) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi))
    (MeasurableSpace.comap (sideOf .right) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) P
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact hP.2.2.2.1

/-- Before each jump both sides dip. -/
def Low (v : CornerPath) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < v.1 → ∀ b, sideJump v b t ≠ 0 → ∀ a, Dip (sidePath v a) t

/-- **The free pair.** -/
theorem raw_low {P : Measure RawPath} (hP : IsRawCauchyLaw P) : ∀ᵐ w ∂P, Low (⊤, w) := by
  have := hP.1
  have own : ∀ a, ∀ᵐ w ∂P, ∀ t, 0 < t → sideJump (0, w) a t ≠ 0 → Dip (sidePath (0, w) a) t := fun a => by
    filter_upwards [(raw_cauchy hP a).good] with w hw t ht hj u hu
    obtain ⟨σ, h1, h2⟩ := hw.noLeftMin u t hu _ (hw.cadlag.tendsto_nhdsLT_leftLim t) (sub_ne_zero.1 hj)
    exact ⟨σ, h1.1, h1.2, h2⟩
  filter_upwards [own .left, own .right, raw_cross hP (raw_indep hP), raw_cross hP (raw_indep hP).symm] with w h1 h2 h3 h4 t ht _ b hb a
  cases a <;> cases b
  exacts [h1 t ht hb, h4 t ht hb, h3 t ht hb, h2 t ht hb]

theorem low_null (H : ℝ≥0∞) (μ : Measure RawPath) [SFinite μ] : NullMeasurableSet {w | Low (H, w)} μ := by
  have hp : Measurable (fun p : RawPath × ℝ≥0 => (((0 : ℝ≥0∞), p.1), p.2)) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h : ∀ b a, NullMeasurableSet {w : RawPath | ∃ t : ℝ≥0, (w, t) ∈ {p : RawPath × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < H ∧ sideJump (0, p.1) b p.2 ≠ 0 ∧
      ¬ Dip (sidePath (0, p.1) a) p.2}} μ := fun b a => by
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter ((measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_const).inter
      ((measurableSet_eq_fun ((P145.measurable_sideJump_joint b).comp hp) measurable_const).compl.inter
        (dip_measurable (X := fun w : RawPath => sidePath (0, w) a) (fun t => (P142.measurable_side a t).comp (measurable_const.prodMk measurable_id))
          fun w => P142.cadlag_side (0, w) a).compl))
  have e : {w | Low (H, w)} = ⋂ b, ⋂ a, {w : RawPath | ∃ t : ℝ≥0, (w, t) ∈ {p : RawPath × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < H ∧ sideJump (0, p.1) b p.2 ≠ 0 ∧
      ¬ Dip (sidePath (0, p.1) a) p.2}}ᶜ := by
    ext w
    simp only [Low, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, not_and, not_not]
    exact ⟨fun h b a t h1 h2 h3 => h t h1 h2 b h3 a, fun h t h1 h2 b h3 a => h b a t h1 h2 h3⟩
  rw [e]
  have : Countable Side := ⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩
  exact .iInter fun b => .iInter fun a => (h b a).compl

/-- **The conditioned pair.** -/
theorem corner_low {P : Measure RawPath} (hP : IsRawCauchyLaw P) {Q : Measure CornerPath} {z : ℝ × ℝ} (hQ : S07.IsCornerTransform P z Q) :
    ∀ᵐ v ∂Q, Low v := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → Low (H, P145.stopPath H v.2) := by
    have h := P149.corner_prefix_avoids hQ H (B := {w | Low (H, w)}ᶜ) (fun μ _ => (low_null H μ).compl)
      ((raw_low hP).mono fun w hw => not_not.mpr fun t ht htH b hb a => by
        have htH : t < H := ENNReal.coe_lt_coe.1 htH
        have hb : sideJump (0, P145.stopPath H (P145.shiftPath z w)) b t ≠ 0 := hb
        rw [P149.jump_shiftstop htH] at hb
        refine (hw t ht ENNReal.coe_lt_top b hb a).congr (c := coordinate a z) (P142.cadlag_side _ a) (P142.cadlag_side _ a) ht fun r hr => ?_
        cases a <;> simp [sidePath, coordinate, P145.stopPath, P145.shiftPath, F04.stoppedPrefix, F04.translatedPath, min_eq_left (hr.trans htH).le])
    simpa only [Set.mem_compl_iff, mem_ofPred_eq, not_not] using h
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (denseSeq ℝ≥0 n)), hQ.2.2.1] with v hvD hv t ht htv b hb a
  have ht' : t < v.1.toNNReal := ENNReal.coe_lt_coe.1 (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using htv)
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht')
  have hkT : (denseSeq ℝ≥0 k : ℝ≥0∞) < v.1 := by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ENNReal.coe_lt_coe.2 hk.2
  have hj : sideJump (denseSeq ℝ≥0 k, P145.stopPath (denseSeq ℝ≥0 k) v.2) b t ≠ 0 := by
    change jump (P145.stopPath (denseSeq ℝ≥0 k) v.2) b t ≠ 0
    rw [jump_stop hk.1]; exact hb
  refine (hvD k hkT t ht (ENNReal.coe_lt_coe.2 hk.1) b hj a).congr (c := 0) (P142.cadlag_side _ a) (P142.cadlag_side _ a) ht fun r hr => ?_
  cases a <;> simp [sidePath, coordinate, P145.stopPath, F04.stoppedPrefix, min_eq_left (hr.trans hk.1).le]

theorem low_null' (μ : Measure CornerPath) [SFinite μ] : NullMeasurableSet {v | Low v} μ := by
  have h : ∀ b a, NullMeasurableSet {v : CornerPath | ∃ t : ℝ≥0, (v, t) ∈ {p : CornerPath × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < p.1.1 ∧ sideJump p.1 b p.2 ≠ 0 ∧
      ¬ Dip (sidePath p.1 a) p.2}} μ := fun b a => by
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter ((measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_fst.fst).inter
      ((measurableSet_eq_fun (P145.measurable_sideJump_joint b) measurable_const).compl.inter
        (dip_measurable (X := fun w : CornerPath => sidePath w a) (P142.measurable_side a) fun w => P142.cadlag_side w a).compl))
  have e : {v | Low v} = ⋂ b, ⋂ a, {v : CornerPath | ∃ t : ℝ≥0, (v, t) ∈ {p : CornerPath × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < p.1.1 ∧ sideJump p.1 b p.2 ≠ 0 ∧
      ¬ Dip (sidePath p.1 a) p.2}}ᶜ := by
    ext w
    simp only [Low, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, not_and, not_not]
    exact ⟨fun h b a t h1 h2 h3 => h t h1 h2 b h3 a, fun h t h1 h2 b h3 a => h b a t h1 h2 h3⟩
  rw [e]
  have : Countable Side := ⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩
  exact .iInter fun b => .iInter fun a => (h b a).compl

end CriticalFK.P1806
#print axioms CriticalFK.P1806.corner_low
