import CriticalFK.P143Common
import CriticalFK.F04DisjointJumps

/-! # P143, part 19. Joint measurability of the record sets -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

/-- A lower bound on an open interval may be tested at the dense times. -/
lemma dense_ge {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {a b : ℝ≥0} {h : ℝ} :
    (∀ r ∈ Ioo a b, h ≤ f r) ↔ ∀ i, TopologicalSpace.denseSeq ℝ≥0 i ∈ Ioo a b → h ≤ f (TopologicalSpace.denseSeq ℝ≥0 i) := by
  refine ⟨fun H i hi => H _ hi, fun H r hr => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : ∀ᶠ u in 𝓝[>] r, f u < h :=
    (show Tendsto f (𝓝[>] r) (𝓝 (f r)) from (hf.isRightContinuous r).tendsto).eventually_lt_const hlt
  obtain ⟨u, hu, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and (Ioo_mem_nhdsGT hr.2))
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hu)
  have h2 := hI hi
  exact absurd (H i ⟨hr.1.trans hi.1, h2.2.2⟩) (not_le.2 h2.1)

variable {X : Type*} [MeasurableSpace X]

lemma meas_ge {w : X → SP} (hw : Measurable w) {a b : X → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    {h : X → ℝ} (hh : Measurable h) :
    MeasurableSet {x | ∀ r ∈ Ioo (a x) (b x), h x ≤ (w x).val r} := by
  have e : {x | ∀ r ∈ Ioo (a x) (b x), h x ≤ (w x).val r} =
      ⋂ i, ({x | TopologicalSpace.denseSeq ℝ≥0 i ∈ Ioo (a x) (b x)}ᶜ ∪ {x | h x ≤ (w x).val (TopologicalSpace.denseSeq ℝ≥0 i)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, dense_ge (w x).property]
    exact forall_congr' fun i => imp_iff_not_or
  rw [e]
  refine .iInter fun i => .union (.compl ?_) (measurableSet_le hh ((measurable_eval _).comp hw))
  exact MeasurableSet.inter (s₁ := {x | a x < TopologicalSpace.denseSeq ℝ≥0 i}) (s₂ := {x | TopologicalSpace.denseSeq ℝ≥0 i < b x})
    (measurableSet_lt ha measurable_const) (measurableSet_lt measurable_const hb)

lemma meas_val {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => (w x).val (t x) := MoT.Lev.measurable_cadEval.comp (hw.prodMk ht)

lemma meas_left {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => Function.leftLim (w x).val (t x) :=
  MoT.S32L5.measurable_cadLeft.comp (hw.prodMk ht)

lemma back_iff {f : ℝ≥0 → ℝ} {t : ℝ≥0} {h : ℝ} :
    BackAt f t h ↔ ∃ i, TopologicalSpace.denseSeq ℝ≥0 i < t ∧ ∀ r ∈ Ioo (TopologicalSpace.denseSeq ℝ≥0 i) t, h ≤ f r := by
  constructor
  · rintro ⟨s, hs, hr⟩
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 hs)
    exact ⟨i, hi.2, fun r h => hr r ⟨hi.1.trans h.1, h.2⟩⟩
  · rintro ⟨i, hi, hr⟩; exact ⟨_, hi, hr⟩

lemma fwd_iff {f : ℝ≥0 → ℝ} {t : ℝ≥0} {h : ℝ} :
    FwdAt f t h ↔ ∃ i, t < TopologicalSpace.denseSeq ℝ≥0 i ∧ ∀ r ∈ Ioo t (TopologicalSpace.denseSeq ℝ≥0 i), h ≤ f r := by
  constructor
  · rintro ⟨s, hs, hr⟩
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 hs)
    exact ⟨i, hi.1, fun r h => hr r ⟨h.1, h.2.trans hi.2⟩⟩
  · rintro ⟨i, hi, hr⟩; exact ⟨_, hi, hr⟩

lemma meas_back {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | BackAt (w x).val (t x) (h x)} := by
  simp only [back_iff, setOf_exists]
  exact .iUnion fun i => (measurableSet_lt measurable_const ht).inter
    (meas_ge hw measurable_const ht hh)

lemma meas_fwd {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | FwdAt (w x).val (t x) (h x)} := by
  simp only [fwd_iff, setOf_exists]
  exact .iUnion fun i => (measurableSet_lt ht measurable_const).inter
    (meas_ge hw ht measurable_const hh)

lemma loc_iff {f : ℝ≥0 → ℝ} {t : ℝ≥0} : Loc f t ↔ (BackAt f t (f t) ∨ FwdAt f t (f t)) ∨
    (BackAt f t (Function.leftLim f t) ∨ FwdAt f t (Function.leftLim f t)) := by
  constructor
  · rintro ⟨h, rfl | rfl, hr⟩
    · exact Or.inl hr
    · exact Or.inr hr
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

lemma meas_loc {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) :
    MeasurableSet {x | Loc (w x).val (t x)} := by
  simp only [loc_iff, setOf_or]
  exact ((meas_back hw ht (meas_val hw ht)).union (meas_fwd hw ht (meas_val hw ht))).union
    ((meas_back hw ht (meas_left hw ht)).union (meas_fwd hw ht (meas_left hw ht)))

/-- `s < t` are linked. -/
def LinkAt (f : ℝ≥0 → ℝ) (s t : ℝ≥0) : Prop := s < t ∧
  ∃ h, Val f s h ∧ Val f t h ∧ ∀ r ∈ Ioo s t, h ≤ f r

lemma linkAt_iff {f : ℝ≥0 → ℝ} {s t : ℝ≥0} : LinkAt f s t ↔ s < t ∧
    (((f t = f s ∨ Function.leftLim f t = f s) ∧ ∀ r ∈ Ioo s t, f s ≤ f r) ∨
    ((f t = Function.leftLim f s ∨ Function.leftLim f t = Function.leftLim f s) ∧
      ∀ r ∈ Ioo s t, Function.leftLim f s ≤ f r)) := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, rfl | rfl, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, Or.inl rfl, h1, h2⟩
    · exact ⟨_, Or.inr rfl, h1, h2⟩

lemma meas_link {w : X → SP} (hw : Measurable w) {s t : X → ℝ≥0} (hs : Measurable s)
    (ht : Measurable t) : MeasurableSet {x | LinkAt (w x).val (s x) (t x)} := by
  simp only [linkAt_iff, setOf_and, setOf_or]
  exact (measurableSet_lt hs ht).inter
    ((((measurableSet_eq_fun (meas_val hw ht) (meas_val hw hs)).union
      (measurableSet_eq_fun (meas_left hw ht) (meas_val hw hs))).inter
        (meas_ge hw hs ht (meas_val hw hs))).union
    (((measurableSet_eq_fun (meas_val hw ht) (meas_left hw hs)).union
      (measurableSet_eq_fun (meas_left hw ht) (meas_left hw hs))).inter
        (meas_ge hw hs ht (meas_left hw hs))))

/-- **No record of the second path at a jump of the first.** -/
theorem no_jump_record (hμ : IsC μ) : ∀ᵐ p ∂μ.prod μ, ∀ t,
    ¬ (Function.leftLim p.1.val t ≠ p.1.val t ∧ Loc p.2.val t) := by
  have := hμ.prob
  let B : Set (SP × SP) := {p | ∃ t, Function.leftLim p.1.val t ≠ p.1.val t ∧ Loc p.2.val t}
  have hB : NullMeasurableSet B (μ.prod μ) := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) (μ.prod μ)
      (E := {q : (SP × SP) × ℝ≥0 | Function.leftLim q.1.1.val q.2 ≠ q.1.1.val q.2 ∧
        Loc q.1.2.val q.2})
    exact (measurableSet_eq_fun (meas_left measurable_fst.fst measurable_snd)
      (meas_val measurable_fst.fst measurable_snd)).compl.inter
        (meas_loc measurable_fst.snd measurable_snd)
  have h0 : (μ.prod μ) B = 0 := by
    rw [Measure.prod_apply₀ hB]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => ?_)
    have h : ∀ᵐ v ∂μ, ∀ t ∈ {t | Function.leftLim w.val t ≠ w.val t}, ¬ Loc v.val t :=
      (ae_ball_iff (MoT.S32L4.countable_jumps w.property)).2 fun t ht => by
        refine no_fixed_record hμ ?_
        rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
        · subst h; exact absurd (leftLim_zero _) ht
        · exact h
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with v hv
    rintro ⟨t, h1, h2⟩
    exact hv t h1 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp t ht using hp ⟨t, ht⟩

end CriticalFK.P143
