import CriticalFK.P1806

/-! P1844: three jump times of the corner path (the first may be the start) have no rational ratio. For the free pair: a rational time q
separates the last two of the three times; the last one is a function of the two others, so it lies in a countable set which is known at q; the
increments after q are independent of the path before q and have almost surely no jump at a fixed time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1844
open F04 S07 P662

/-- A jump of one of the sides. -/
def J (w : RawPath) (t : ℝ≥0) : Prop := sideJump (0, w) .left t ≠ 0 ∨ sideJump (0, w) .right t ≠ 0

/-- The start or a jump. -/
def J0 (w : RawPath) (t : ℝ≥0) : Prop := t = 0 ∨ J w t

/-- Before H the start or a jump, a jump, and a third jump with the ratio r. -/
def Ratio (r : ℝ) (H : ℝ≥0∞) (w : RawPath) : Prop :=
  ∃ p : ℝ≥0 × ℝ≥0 × ℝ≥0, (J0 w p.1 ∧ J w p.2.1 ∧ J w p.2.2) ∧ (p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ (p.2.2 : ℝ≥0∞) < H) ∧
    (p.2.1 : ℝ) = p.1 + r * (p.2.2 - p.1)

theorem J_measurable : MeasurableSet {p : RawPath × ℝ≥0 | J p.1 p.2} := by
  have hp : Measurable (fun p : RawPath × ℝ≥0 => (((0 : ℝ≥0∞), p.1), p.2)) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (((P145.measurable_sideJump_joint .left).comp hp) (measurableSet_singleton 0)).compl.union
    (((P145.measurable_sideJump_joint .right).comp hp) (measurableSet_singleton 0)).compl

theorem J0_measurable : MeasurableSet {p : RawPath × ℝ≥0 | J0 p.1 p.2} :=
  (measurable_snd (measurableSet_singleton 0)).union J_measurable

/-- The set of the paths with such times, for a horizon which may depend on the path. -/
theorem ratio_null {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (r : ℝ) {H : X → ℝ≥0∞} (hH : Measurable H) {W : X → RawPath}
    (hW : Measurable W) : NullMeasurableSet {x | Ratio r (H x) (W x)} μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0 × ℝ≥0 × ℝ≥0) (E := {q | (J0 (W q.1) q.2.1 ∧ J (W q.1) q.2.2.1 ∧ J (W q.1) q.2.2.2) ∧
    (q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ (q.2.2.2 : ℝ≥0∞) < H q.1) ∧ (q.2.2.1 : ℝ) = q.2.1 + r * (q.2.2.2 - q.2.1)}) ?_
  have mW : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => W q.1 := hW.comp measurable_fst
  have m1 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.1 := measurable_snd.fst
  have m2 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.2.1 := measurable_snd.snd.fst
  have m3 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.2.2 := measurable_snd.snd.snd
  exact (((mW.prodMk m1) J0_measurable).inter (((mW.prodMk m2) J_measurable).inter ((mW.prodMk m3) J_measurable))).inter
    (((measurableSet_lt m1 m2).inter ((measurableSet_lt m2 m3).inter (measurableSet_lt m3.coe_nnreal_ennreal (hH.comp measurable_fst)))).inter
      (measurableSet_eq_fun m2.coe_nnreal_real (m1.coe_nnreal_real.add ((m3.coe_nnreal_real.sub m1.coe_nnreal_real).const_mul r))))

theorem J_countable (w : RawPath) : {t | J w t}.Countable := by
  have h : ∀ a, {t | sideJump (0, w) a t ≠ 0}.Countable := fun a =>
    (MoT.S32L4.countable_jumps (P142.cadlag_side (0, w) a)).mono fun t (ht : _ ≠ _) (he : Function.leftLim (sidePath (0, w) a) t = _) =>
      ht (sub_eq_zero.2 he.symm)
  exact (h .left).union (h .right)

/-! The increments after a time. -/

theorem shift_cadlag {x : ℝ≥0 → ℝ × ℝ} (hx : IsCadlag x) (q : ℝ≥0) : IsCadlag fun u => x (q + u) - x q := by
  have h : IsCadlag fun u : ℝ≥0 => x (q + u) := hx.comp_of_monotone_of_continuous (fun s t h => add_le_add le_rfl h) (by fun_prop)
  exact h.continuous_comp (g := fun z => z - x q) (by fun_prop)

def after (q : ℝ≥0) (w : RawPath) : RawPath := ⟨fun u => w.val (q + u) - w.val q, shift_cadlag w.2 q⟩

theorem after_measurable (q : ℝ≥0) : Measurable (after q) :=
  (Measurable.of_eval fun u => ((measurable_pi_apply (q + u)).comp measurable_subtype_coe).sub
    ((measurable_pi_apply q).comp measurable_subtype_coe)).subtype_mk

theorem after_side (q : ℝ≥0) (w : RawPath) (a : Side) (u : ℝ≥0) :
    sidePath (0, after q w) a u = sidePath (0, w) a (q + u) - sidePath (0, w) a q := by cases a <;> rfl

theorem after_jump {q t : ℝ≥0} (h : q < t) (w : RawPath) (a : Side) : sideJump (0, after q w) a (t - q) = sideJump (0, w) a t := by
  have hqt : q + (t - q) = t := add_tsub_cancel_of_le h.le
  have : (𝓝[<] (t - q)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, tsub_pos_of_lt h⟩
  have h5 : Tendsto (fun u => q + u) (𝓝[<] (t - q)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h8 := (show Continuous fun u : ℝ≥0 => q + u by fun_prop).tendsto (t - q)
      rw [hqt] at h8
      exact h8.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact lt_tsub_iff_left.1 (show u < t - q from hu)
  have h6 := (((P142.cadlag_side (0, w) a).tendsto_nhdsLT_leftLim t).comp h5).sub_const (sidePath (0, w) a q)
  have h7 : sideLeft (0, after q w) a (t - q) = sideLeft (0, w) a t - sidePath (0, w) a q :=
    tendsto_nhds_unique ((P142.cadlag_side (0, after q w) a).tendsto_nhdsLT_leftLim (t - q)) (h6.congr fun u => (after_side q w a u).symm)
  unfold sideJump
  rw [h7, after_side, hqt]
  ring

theorem after_J {q t : ℝ≥0} (h : q < t) {w : RawPath} (hJ : J w t) : J (after q w) (t - q) := by
  unfold J; rwa [after_jump h, after_jump h]

theorem stop_J {q t : ℝ≥0} (h : t < q) (w : RawPath) : J (P145.stopPath q w) t ↔ J w t := by
  have e : ∀ a, sideJump (0, P145.stopPath q w) a t = sideJump (0, w) a t := fun a => jump_stop h w a
  unfold J; rw [e, e]

variable {P : Measure RawPath}

/-- No jump of the increments at a fixed time. -/
theorem after_fixed (hP : IsRawCauchyLaw P) (q t : ℝ≥0) : ∀ᵐ w ∂P, ¬ J (after q w) t := by
  have := hP.1
  filter_upwards [Jumps.no_fixed_jump (Markov.isLevy_after hP.2.1 q) t, Jumps.no_fixed_jump (Markov.isLevy_after hP.2.2.1 q) t] with w h1 h2 h
  exact h.elim (fun h => h (sub_eq_zero.2 h1.symm)) (fun h => h (sub_eq_zero.2 h2.symm))

theorem stop_after_indep (hP : IsRawCauchyLaw P) (q : ℝ≥0) : IndepFun (P145.stopPath q) (after q) P := by
  have h := (Markov.raw_past_future hP q).comp (φ := fun (y : Iic q → ℝ × ℝ) (s : ℝ≥0) => y ⟨min s q, min_le_right s q⟩) (ψ := id)
    (Measurable.of_eval fun s => measurable_pi_apply _) measurable_id
  change Indep (MeasurableSpace.comap (P145.stopPath q) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi))
    (MeasurableSpace.comap (after q) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) P
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact h

/-- Path before q and increments after q: the jump after q is at the time which two times before q fix. -/
def Hit (r : ℝ) (q : ℝ≥0) : Set (RawPath × RawPath) :=
  {z | ∃ p : ℝ≥0 × ℝ≥0 × ℝ≥0, (J0 z.1 p.1 ∧ J z.1 p.2.1 ∧ J z.2 p.2.2) ∧ (p.2.1 : ℝ) = p.1 + r * ((q + p.2.2 : ℝ) - p.1)}

theorem hit_null (μ : Measure (RawPath × RawPath)) [SFinite μ] (r : ℝ) (q : ℝ≥0) : NullMeasurableSet (Hit r q) μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0 × ℝ≥0 × ℝ≥0) (E := {x | (J0 x.1.1 x.2.1 ∧ J x.1.1 x.2.2.1 ∧ J x.1.2 x.2.2.2) ∧
    (x.2.2.1 : ℝ) = x.2.1 + r * ((q + x.2.2.2 : ℝ) - x.2.1)}) ?_
  have m1 : Measurable fun x : (RawPath × RawPath) × ℝ≥0 × ℝ≥0 × ℝ≥0 => x.2.1 := measurable_snd.fst
  have m2 : Measurable fun x : (RawPath × RawPath) × ℝ≥0 × ℝ≥0 × ℝ≥0 => x.2.2.1 := measurable_snd.snd.fst
  have m3 : Measurable fun x : (RawPath × RawPath) × ℝ≥0 × ℝ≥0 × ℝ≥0 => x.2.2.2 := measurable_snd.snd.snd
  exact (((measurable_fst.fst.prodMk m1) J0_measurable).inter (((measurable_fst.fst.prodMk m2) J_measurable).inter
    ((measurable_fst.snd.prodMk m3) J_measurable))).inter
      (measurableSet_eq_fun m2.coe_nnreal_real (m1.coe_nnreal_real.add
        (((m3.coe_nnreal_real.const_add (q : ℝ)).sub m1.coe_nnreal_real).const_mul r)))

theorem hit_ae (hP : IsRawCauchyLaw P) {r : ℝ} (hr : r ≠ 0) (q : ℝ≥0) : ∀ᵐ w ∂P, (P145.stopPath q w, after q w) ∉ Hit r q := by
  have := hP.1
  have mS := P145.measurable_stopPath q
  have mA := after_measurable q
  have : IsProbabilityMeasure (P.map (P145.stopPath q)) := (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (after q)) := (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  have hp : MeasurePreserving (fun w => (P145.stopPath q w, after q w)) P ((P.map (P145.stopPath q)).prod (P.map (after q))) :=
    ⟨mS.prodMk mA, (indepFun_iff_map_prod_eq_prod_map_map mS.aemeasurable mA.aemeasurable).1 (stop_after_indep hP q)⟩
  refine hp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 ?_)
  rw [Measure.prod_apply₀ (hit_null _ r q)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => measure_eq_zero_iff_ae_notMem.2 ?_)
  have hc : ((fun p : ℝ≥0 × ℝ≥0 => (((p.2 : ℝ) - p.1) / r + p.1 - q).toNNReal) '' ({t | J0 w t} ×ˢ {t | J w t})).Countable :=
    ((((countable_singleton 0).union (J_countable w)).prod (J_countable w))).image _
  have h1 : ∀ t, ∀ᵐ v ∂P.map (after q), ¬ J v t := fun t =>
    (ae_map_iff mA.aemeasurable (measurable_prodMk_right J_measurable).compl).2 (after_fixed hP q t)
  filter_upwards [(ae_ball_iff hc).2 fun t _ => h1 t] with v hv
  rintro ⟨⟨θ, σ, τ⟩, ⟨a1, a2, a3⟩, a4⟩
  refine hv _ ⟨(θ, σ), ⟨a1, a2⟩, rfl⟩ ?_
  have e : ((σ : ℝ) - θ) / r + θ - q = τ := by
    dsimp only at a4
    rw [a4]; field_simp; ring
  dsimp only
  rw [e, Real.toNNReal_coe]
  exact a3

/-- **The free pair.** -/
theorem raw_ratio (hP : IsRawCauchyLaw P) {r : ℝ} (hr : r ≠ 0) : ∀ᵐ w ∂P, ¬ Ratio r ⊤ w := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => hit_ae hP hr (denseSeq ℝ≥0 n)] with w hw
  rintro ⟨⟨θ, σ, τ⟩, ⟨a1, a2, a3⟩, ⟨b1, b2, -⟩, c⟩
  dsimp only at a1 a2 a3 b1 b2 c
  obtain ⟨n, h1, h2⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 b2)
  refine hw n ⟨(θ, σ, τ - denseSeq ℝ≥0 n), ⟨a1.imp_right (stop_J (b1.trans h1) w).2, (stop_J h1 w).2 a2, after_J h2 a3⟩, ?_⟩
  dsimp only
  rw [NNReal.coe_sub h2.le, add_sub_cancel]
  exact c

/-- **The conditioned pair.** -/
theorem corner_ratio (hP : IsRawCauchyLaw P) {Q : Measure CornerPath} {z : ℝ × ℝ} (hQ : S07.IsCornerTransform P z Q) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ v ∂Q, ¬ Ratio r v.1 v.2 := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → ¬ Ratio r H (P145.stopPath H v.2) := by
    refine P149.corner_prefix_avoids hQ H (B := {w | Ratio r H w}) (fun μ _ => ratio_null μ r measurable_const measurable_id) ?_
    filter_upwards [raw_ratio hP hr] with w hw
    rintro ⟨⟨θ, σ, τ⟩, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c⟩
    have hτ : τ < H := ENNReal.coe_lt_coe.1 b3
    have e : ∀ t < H, J (P145.stopPath H (P145.shiftPath z w)) t → J w t := fun t ht h => by
      unfold J at h ⊢; rwa [P149.jump_shiftstop ht, P149.jump_shiftstop ht] at h
    exact hw ⟨(θ, σ, τ), ⟨a1.imp_right (e _ (b1.trans (b2.trans hτ))), e _ (b2.trans hτ) a2, e _ hτ a3⟩, ⟨b1, b2, ENNReal.coe_lt_top⟩, c⟩
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (denseSeq ℝ≥0 n)), hQ.2.2.1] with v hvD hv
  rintro ⟨⟨θ, σ, τ⟩, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c⟩
  dsimp only at a1 a2 a3 b1 b2 b3 c
  have ht' : τ < v.1.toNNReal := ENNReal.coe_lt_coe.1 (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using b3)
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht')
  have hkT : (denseSeq ℝ≥0 k : ℝ≥0∞) < v.1 := by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ENNReal.coe_lt_coe.2 hk.2
  exact hvD k hkT ⟨(θ, σ, τ), ⟨a1.imp_right (stop_J (b1.trans (b2.trans hk.1)) _).2, (stop_J (b2.trans hk.1) _).2 a2, (stop_J hk.1 _).2 a3⟩,
    ⟨b1, b2, ENNReal.coe_lt_coe.2 hk.1⟩, c⟩

/-- The path of a typical step. -/
theorem split_ratio [IsProbabilityMeasure (uniformSplitLaw 1)] {r : ℝ} (hr : r ≠ 0) : ∀ᵐ v ∂uniformSplitLaw 1, ¬ Ratio r v.1 v.2 := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  refine P1806.ae_bind (S := {v | ¬ Ratio r v.1 v.2}) hk.aemeasurable (ratio_null (uniformSplitLaw 1) r measurable_fst measurable_snd).compl ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun u hu => ?_)
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  exact corner_ratio P149.L5_1_of.1 (P149.L5_1_of.2 _ hz).1 hr

end CriticalFK.P1844
#print axioms CriticalFK.P1844.split_ratio
