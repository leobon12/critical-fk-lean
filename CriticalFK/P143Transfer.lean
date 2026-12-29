import CriticalFK.P143Joint
import CriticalFK.P143OwnJump
import CriticalFK.F04ProcessFacts

/-! # P143, part 20. From the raw pair to the killed corner path -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 F04.Jumps MoT.Lev

/-- What must not happen at a time `t` (and an earlier time `s`). -/
def PairBad (f g : ℝ≥0 → ℝ) (s t : ℝ≥0) : Prop :=
  (LinkAt f s t ∨ LinkAt g s t) ∨ (Loc f t ∧ Loc g t) ∨
  (Function.leftLim f t ≠ f t ∧
    ((FwdAt f t (f t) ∨ BackAt f t (Function.leftLim f t)) ∨ Loc g t)) ∨
  (Function.leftLim g t ≠ g t ∧
    ((FwdAt g t (g t) ∨ BackAt g t (Function.leftLim g t)) ∨ Loc f t))

theorem ae_pair_good {μ : Measure SP} (hμ : IsC μ) :
    ∀ᵐ p ∂μ.prod μ, ∀ s t, ¬ PairBad p.1.val p.2.val s t := by
  have := hμ.prob
  have h1 : ∀ᵐ w ∂μ, NoLink w.val ∧ ¬ Loc w.val 0 ∧ ∀ t, Function.leftLim w.val t ≠ w.val t →
      ¬ FwdAt w.val t (w.val t) ∧ ¬ BackAt w.val t (Function.leftLim w.val t) := by
    have h1 : ∀ᵐ w ∂μ, NoLink w.val := no_link hμ
    filter_upwards [h1, dip_zero hμ, jump_fwd hμ, jump_back hμ] with w a b c d
    refine ⟨a, ?_, fun t ht => ⟨c t ht, d t ht⟩⟩
    rintro ⟨h, hv, hr⟩
    have hh : h = w.val 0 := by
      rcases hv with hv | hv
      · exact hv.symm
      · rw [← hv, leftLim_zero]
    subst hh
    rcases hr with ⟨s, hs, _⟩ | hr
    · exact absurd hs (not_lt.2 zero_le)
    · exact b hr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h1,
    no_common_record hμ, no_jump_record hμ,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae (no_jump_record hμ)]
    with p a b c d e s t hbad
  rcases hbad with (h | h) | h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · obtain ⟨hst, h, h1, h2, h3⟩ := h
    exact a.1 s t h hst h1 h2 h3
  · obtain ⟨hst, h, h1, h2, h3⟩ := h
    exact b.1 s t h hst h1 h2 h3
  · rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
    · subst h0; exact a.2.1 h.1
    · exact c t h0 h
  · exact h'.elim (a.2.2 t h).1 (a.2.2 t h).2
  · exact d t ⟨h, h'⟩
  · exact h'.elim (b.2.2 t h).1 (b.2.2 t h).2
  · exact e t ⟨h, h'⟩

lemma meas_pairBad {X : Type*} [MeasurableSpace X] {w w' : X → SP} (hw : Measurable w)
    (hw' : Measurable w') {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {x | PairBad (w x).val (w' x).val (s x) (t x)} := by
  have hj : ∀ {w : X → SP}, Measurable w →
      MeasurableSet {x | Function.leftLim (w x).val (t x) ≠ (w x).val (t x)} := fun hw =>
    (measurableSet_eq_fun (meas_left hw ht) (meas_val hw ht)).compl
  exact ((meas_link hw hs ht).union (meas_link hw' hs ht)).union
    (((meas_loc hw ht).inter (meas_loc hw' ht)).union
      (((hj hw).inter (((meas_fwd hw ht (meas_val hw ht)).union
        (meas_back hw ht (meas_left hw ht))).union (meas_loc hw' ht))).union
      ((hj hw').inter (((meas_fwd hw' ht (meas_val hw' ht)).union
        (meas_back hw' ht (meas_left hw' ht))).union (meas_loc hw ht)))))

/-! ## The raw pair -/

lemma levy_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → SP}
    (hZ : Measurable Z) (hL : IsLevy (fun t ω => (Z ω).val t) P) :
    IsLevy (fun t (w : SP) => w.val t) (P.map Z) := by
  have hprob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  refine ⟨fun t => (measurable_eval t).aemeasurable, ?_, fun n t ht => ?_, fun s t h => ?_,
    .of_forall fun w => w.property⟩
  · exact (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun (measurable_eval 0) measurable_const)).2
      hL.zero
  · have hm : ∀ i : Fin n, Measurable fun w : SP => w.val (t i.succ) - w.val (t i.castSucc) :=
      fun i => (measurable_eval _).sub (measurable_eval _)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => ((hm i).comp hZ).aemeasurable).1
      (hL.indep n t ht)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).2 ?_
    rw [Measure.map_map (Measurable.of_eval hm) hZ]
    refine h1.trans ?_
    congr 1
    funext i
    rw [Measure.map_map (hm i) hZ]
  · refine ⟨((measurable_eval _).sub (measurable_eval _)).aemeasurable,
      (measurable_eval _).aemeasurable, ?_⟩
    have hm : Measurable fun w : SP => w.val t - w.val s := (measurable_eval _).sub (measurable_eval _)
    rw [Measure.map_map hm hZ,
      Measure.map_map (measurable_eval _) hZ]
    exact (hL.stat s t h).map_eq

/-- The two coordinates of the raw pair have one law `μ`, and the pair has the law `μ × μ`. -/
theorem raw_pair {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) : ∃ μ : Measure SP, IsC μ ∧
    MeasurePreserving (fun w => (leftPath w, rightPath w)) P (μ.prod μ) := by
  letI := hP.1
  have hprob : IsProbabilityMeasure (P.map leftPath) :=
    (Measure.isProbabilityMeasure_map_iff measurable_leftPath.aemeasurable).mpr inferInstance
  have hC : IsC (P.map leftPath) := by
    refine ⟨hprob, ?_, fun t => ?_⟩
    · exact levy_map measurable_leftPath hP.2.1
    · refine ⟨(measurable_eval t).aemeasurable, ?_⟩
      rw [Measure.map_map (measurable_eval t) measurable_leftPath]
      exact (hP.2.2.2.2.1 t).map_eq
  have hR : P.map rightPath = P.map leftPath :=
    law_unique hC measurable_rightPath hP.2.2.1 hP.2.2.2.2.2
  refine ⟨_, hC, measurable_leftPath.prodMk measurable_rightPath, ?_⟩
  have hi : IndepFun leftPath rightPath P := by
    change Indep (MeasurableSpace.comap leftPath
      (MeasurableSpace.comap Subtype.val MeasurableSpace.pi))
      (MeasurableSpace.comap rightPath
        (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) P
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact hP.2.2.2.1
  have h := (indepFun_iff_map_prod_eq_prod_map_map measurable_leftPath.aemeasurable
    measurable_rightPath.aemeasurable).mp hi
  rw [h, hR]

/-! ## Paths which agree up to a shift before `q` -/

/-- `f'` is `f + c` before time `q`. -/
def Sh (q : ℝ≥0) (c : ℝ) (f f' : ℝ≥0 → ℝ) : Prop := ∀ r < q, f' r = c + f r

variable {q s t : ℝ≥0} {c : ℝ} {f f' g g' : ℝ≥0 → ℝ} {h : ℝ}

lemma Sh.left (H : Sh q c f f') (hf : IsCadlag f) (ht : t < q) :
    Function.leftLim f' t = c + Function.leftLim f t := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
  · subst h0; rw [leftLim_zero, leftLim_zero, H 0 ht]
  · have := leftNeBot h0
    apply leftLim_eq_of_tendsto
    refine ((hf.tendsto_nhdsLT_leftLim t).const_add c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (H r (lt_trans hr ht)).symm

lemma Sh.val (H : Sh q c f f') (hf : IsCadlag f) (ht : t < q) (hv : Val f t h) : Val f' t (c + h) := by
  rcases hv with rfl | rfl
  · exact Or.inl (H t ht)
  · exact Or.inr (H.left hf ht)

lemma Sh.back (H : Sh q c f f') (ht : t < q) (hv : BackAt f t h) : BackAt f' t (c + h) := by
  obtain ⟨s, hs, hr⟩ := hv
  exact ⟨s, hs, fun r hr' => by rw [H r (hr'.2.trans ht)]; linarith [hr r hr']⟩

lemma Sh.fwd (H : Sh q c f f') (ht : t < q) (hv : FwdAt f t h) : FwdAt f' t (c + h) := by
  obtain ⟨s, hs, hr⟩ := hv
  refine ⟨min s q, lt_min hs ht, fun r hr' => ?_⟩
  rw [H r (hr'.2.trans_le (min_le_right _ _))]
  linarith [hr r ⟨hr'.1, hr'.2.trans_le (min_le_left _ _)⟩]

lemma Sh.loc (H : Sh q c f f') (hf : IsCadlag f) (ht : t < q) (hv : Loc f t) : Loc f' t := by
  obtain ⟨h, h1, h2⟩ := hv
  exact ⟨c + h, H.val hf ht h1, h2.imp (H.back ht) (H.fwd ht)⟩

lemma Sh.link (H : Sh q c f f') (hf : IsCadlag f) (ht : t < q) (hv : LinkAt f s t) :
    LinkAt f' s t := by
  obtain ⟨hst, h, h1, h2, h3⟩ := hv
  exact ⟨hst, c + h, H.val hf (hst.trans ht) h1, H.val hf ht h2, fun r hr => by
    rw [H r (hr.2.trans ht)]; linarith [h3 r hr]⟩

lemma Sh.jump (H : Sh q c f f') (hf : IsCadlag f) (ht : t < q) (hv : Function.leftLim f t ≠ f t) :
    Function.leftLim f' t ≠ f' t := by
  rw [H.left hf ht, H t ht]
  intro h; exact hv (by linarith)

lemma Sh.bad {c' : ℝ} (H : Sh q c f f') (H' : Sh q c' g g') (hf : IsCadlag f) (hg : IsCadlag g)
    (ht : t < q) (hv : PairBad f g s t) : PairBad f' g' s t := by
  have key : ∀ {c : ℝ} {f f' : ℝ≥0 → ℝ}, Sh q c f f' → IsCadlag f →
      (FwdAt f t (f t) ∨ BackAt f t (Function.leftLim f t)) →
      (FwdAt f' t (f' t) ∨ BackAt f' t (Function.leftLim f' t)) := by
    intro c f f' H hf h
    rw [H.left hf ht, H t ht]
    exact h.imp (H.fwd ht) (H.back ht)
  rcases hv with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl (h.imp (H.link hf ht) (H'.link hg ht))
  · exact Or.inr (Or.inl ⟨H.loc hf ht h.1, H'.loc hg ht h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨H.jump hf ht h, h'.imp (key H hf) (H'.loc hg ht)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨H'.jump hg ht h, h'.imp (key H' hg) (H.loc hf ht)⟩))

/-! ## Stopped paths -/

lemma cadlag_stop (q : ℝ≥0) {w : CoordinatePath} (hw : IsCadlag w) : IsCadlag (stoppedPrefix q w) := by
  have e1 : ∀ s ≤ q, stoppedPrefix q w s = w s := fun s hs => by rw [stoppedPrefix, min_eq_left hs]
  have e2 : ∀ s, q ≤ s → stoppedPrefix q w s = w q := fun s hs => by
    rw [stoppedPrefix, min_eq_right hs]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases lt_or_ge a q with h | h
    · have h1 := hw.isRightContinuous a
      rw [ContinuousWithinAt] at h1 ⊢
      rw [e1 a h.le]
      apply h1.congr'
      filter_upwards [Ioo_mem_nhdsGT h] with s hs using (e1 s hs.2.le).symm
    · rw [ContinuousWithinAt, e2 a h]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (e2 s (h.trans (le_of_lt hs))).symm
  · rcases le_or_gt a q with h | h
    · obtain ⟨l, hl⟩ := hw.tendsto_nhdsLT a
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs using (e1 s ((le_of_lt hs).trans h)).symm
    · refine ⟨w q, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs using (e2 s hs.1.le).symm

def stop (q : ℝ≥0) (w : CadlagPath) : CadlagPath := ⟨stoppedPrefix q w.val, cadlag_stop q w.property⟩

lemma measurable_stop (q : ℝ≥0) : Measurable (stop q) :=
  Measurable.subtype_mk ((measurable_stoppedPrefix q).comp measurable_subtype_coe)

def trans (z : ℝ × ℝ) (w : CadlagPath) : CadlagPath :=
  ⟨translatedPath z w, w.property.continuous_comp (continuous_const.add continuous_id)⟩

lemma measurable_trans (z : ℝ × ℝ) : Measurable (trans z) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)

lemma ext_val {ν ν' : Measure CadlagPath}
    (h : ν.map (fun w : CadlagPath => w.val) = ν'.map (fun w : CadlagPath => w.val)) : ν = ν' := by
  apply Measure.ext
  intro A hA
  change MeasurableSet[MeasurableSpace.comap (fun w : CadlagPath => w.val) MeasurableSpace.pi] A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hB,
    ← Measure.map_apply measurable_subtype_coe hB, h]

/-- A null event which only depends on the path before `q`, up to translation, is null for the
corner law on survival past `q`. -/
theorem transfer {P : Measure CadlagPath} {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : IsCornerTransform P z Q) {B : Set CadlagPath}
    (hB : ∀ (ν : Measure CadlagPath) [IsFiniteMeasure ν], NullMeasurableSet B ν)
    (h0 : ∀ᵐ w ∂P, w ∉ B) (q : ℝ≥0)
    (hloc : ∀ (w w' : CadlagPath) (c : ℝ × ℝ), (∀ r < q, w'.val r = c + w.val r) → w ∈ B → w' ∈ B) :
    ∀ᵐ v ∂Q, (q : ℝ≥0∞) < v.1 → v.2 ∉ B := by
  have := hQ.1
  have hs : ∀ (w : CadlagPath), ∀ r < q, (stop q w).val r = w.val r := fun w r hr => by
    change w.val (min r q) = _; rw [min_eq_left hr.le]
  have hm1 : Measurable fun v : LifetimePath => stop q v.2 := (measurable_stop q).comp measurable_snd
  have hm2 : Measurable fun w => stop q (trans z w) := (measurable_stop q).comp (measurable_trans z)
  have e : (Q.restrict {v | (q : ℝ≥0∞) < v.1}).map (fun v => stop q v.2) =
      (P.withDensity (survivingDensity z q)).map fun w => stop q (trans z w) := by
    apply ext_val
    rw [Measure.map_map measurable_subtype_coe hm1, Measure.map_map measurable_subtype_coe hm2]
    exact hQ.2.2.2 q
  have hfin : IsFiniteMeasure ((Q.restrict {v | (q : ℝ≥0∞) < v.1}).map fun v => stop q v.2) :=
    inferInstance
  have hn := hB ((Q.restrict {v | (q : ℝ≥0∞) < v.1}).map fun v => stop q v.2)
  have hz : ((Q.restrict {v | (q : ℝ≥0∞) < v.1}).map fun v => stop q v.2) B = 0 := by
    rw [e] at hn ⊢
    rw [Measure.map_apply₀ hm2.aemeasurable hn]
    apply withDensity_absolutelyContinuous
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h0] with w hw hmem
    refine hw (hloc _ _ (-z) (fun r hr => ?_) hmem)
    rw [hs _ r hr]
    change w.val r = -z + (z + w.val r)
    abel
  have h1 := ae_of_ae_map hm1.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hz)
  have hms : MeasurableSet {v : LifetimePath | (q : ℝ≥0∞) < v.1} :=
    measurableSet_lt measurable_const measurable_fst
  filter_upwards [(ae_restrict_iff' hms).1 h1] with v hv hq hmem
  exact hv hq (hloc _ _ 0 (fun r hr => by rw [hs _ r hr, zero_add]) hmem)

end CriticalFK.P143
