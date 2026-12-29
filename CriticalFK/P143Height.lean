import CriticalFK.P143Path

/-! # P143, part 5. First passage below a level, with a small overshoot

`Hit x ε`: the path goes below `-x` before it goes to `-x-ε` or lower. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

def HitB (t : ℝ≥0) (x ε : ℝ) : Set SP :=
  {w | ∃ s < t, ∃ c < ε, w.val s < -x ∧ ∀ r ≤ s, -x - c ≤ w.val r}

def Hit (x ε : ℝ) : Set SP := {w | ∃ s, ∃ c < ε, w.val s < -x ∧ ∀ r ≤ s, -x - c ≤ w.val r}

lemma hitB_mono {s t : ℝ≥0} (h : s ≤ t) (x ε : ℝ) : HitB s x ε ⊆ HitB t x ε :=
  fun _ ⟨r, hr, hh⟩ => ⟨r, hr.trans_le h, hh⟩

lemma hitB_sub (t : ℝ≥0) (x ε : ℝ) : HitB t x ε ⊆ Hit x ε := fun _ ⟨r, _, hh⟩ => ⟨r, hh⟩

lemma hit_mono_right {x ε ε' : ℝ} (h : ε ≤ ε') : Hit x ε ⊆ Hit x ε' :=
  fun _ ⟨s, c, hc, hh⟩ => ⟨s, c, hc.trans_le h, hh⟩

lemma hit_eq_iUnion (x ε : ℝ) : Hit x ε = ⋃ n : ℕ, HitB n x ε := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, hh⟩
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact ⟨n, s, hn, hh⟩
  · rintro ⟨n, hn⟩
    exact hitB_sub _ _ _ hn

lemma exists_dense_near (w : SP) {s t : ℝ≥0} (hst : s < t) {U : Set ℝ} (hU : U ∈ 𝓝 (w.val s)) :
    ∃ b, s < b ∧ b ≤ t ∧ (∀ r ∈ Ico s b, w.val r ∈ U) ∧ ∃ n, TopologicalSpace.denseSeq ℝ≥0 n ∈ Ioo s b := by
  have hn : w.val ⁻¹' U ∈ 𝓝[>] s := w.property.isRightContinuous s hU
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hst).mp hn
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hb.1)
  refine ⟨b, hb.1, hb.2, fun r hr => ?_, n, hn⟩
  rcases eq_or_lt_of_le hr.1 with h | h
  · rw [← h]
    exact mem_of_mem_nhds hU
  · exact hsub ⟨h, hr.2⟩

lemma hitB_dense (t : ℝ≥0) (x ε : ℝ) : HitB t x ε =
    ⋃ q : {q : ℕ // (TopologicalSpace.denseSeq ℝ≥0) q < t}, ⋃ n : ℕ, {w : SP | w.val ((TopologicalSpace.denseSeq ℝ≥0) q) < -x} ∩
      ⋂ i : {i : ℕ // TopologicalSpace.denseSeq ℝ≥0 i ≤ (TopologicalSpace.denseSeq ℝ≥0) q}, {w : SP | -x - ε + 1 / ((n : ℝ) + 1) ≤ w.val (TopologicalSpace.denseSeq ℝ≥0 i)} := by
  ext w
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.exists, Subtype.forall]
  constructor
  · rintro ⟨s, hs, c, hc, h1, h2⟩
    have hU : Ioo (-x - (c + ε) / 2) (-x) ∈ 𝓝 (w.val s) :=
      Ioo_mem_nhds (by linarith [h2 s le_rfl]) h1
    obtain ⟨b, hsb, hbt, hb, q, hq⟩ := exists_dense_near w hs hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (ε - c) / 2 by linarith)
    refine ⟨q, hq.2.trans_le hbt, n, (hb _ ⟨hq.1.le, hq.2⟩).2, fun i hi => ?_⟩
    rcases lt_or_ge (TopologicalSpace.denseSeq ℝ≥0 i) s with h | h
    · linarith [h2 _ h.le]
    · linarith [(hb _ ⟨h, hi.trans_lt hq.2⟩).1]
  · rintro ⟨q, hq, n, h1, h2⟩
    refine ⟨(TopologicalSpace.denseSeq ℝ≥0) q, hq, ε - 1 / ((n : ℝ) + 1), by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith, h1, fun r hr => ?_⟩
    rcases eq_or_lt_of_le hr with h | h
    · rw [h]; linarith [h2 q le_rfl]
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hrb, hbt, hb, i, hi⟩ := exists_dense_near w h (Iio_mem_nhds hlt)
      have h3 := hb _ ⟨hi.1.le, hi.2⟩
      have h4 := h2 i (hi.2.trans_le hbt).le
      simp only [mem_Iio] at h3
      linarith

lemma past_hitB (hμ : IsC μ) (t : ℝ≥0) (x ε : ℝ) : MeasurableSet[past μ t] (HitB t x ε) := by
  rw [hitB_dense]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
  · exact past_eval hμ q.2.le measurableSet_Iio
  · exact past_eval hμ (i.2.trans q.2.le) measurableSet_Ici

lemma measurable_hitB (hμ : IsC μ) (t : ℝ≥0) (x ε : ℝ) : MeasurableSet (HitB t x ε) :=
  (past μ).le t _ (past_hitB hμ t x ε)

lemma measurable_Hit (hμ : IsC μ) (x ε : ℝ) : MeasurableSet (Hit x ε) := by
  rw [hit_eq_iUnion]
  exact MeasurableSet.iUnion fun n => measurable_hitB hμ _ x ε

/-! ## Scaling and monotonicity -/

lemma hit_scale (hμ : IsC μ) {c : ℝ≥0} (hc : 0 < c) (x ε : ℝ) :
    μ (Hit (c * x) (c * ε)) = μ (Hit x ε) := by
  rw [← (scale_preserving hμ c hc).measure_preimage (measurable_Hit hμ x ε).nullMeasurableSet]
  congr 1
  have hc' : (0 : ℝ) < c := hc
  ext w
  simp only [Hit, mem_ofPred_eq, mem_preimage, scale]
  constructor
  · rintro ⟨s, d, hd, h1, h2⟩
    refine ⟨c⁻¹ * s, (c : ℝ)⁻¹ * d, by rwa [inv_mul_lt_iff₀ hc'], ?_, fun r hr => ?_⟩
    · rw [mul_inv_cancel_left₀ hc.ne', inv_mul_lt_iff₀ hc']
      linarith
    · have hr' : c * r ≤ s := by
        have := mul_le_mul_right hr c
        rwa [mul_inv_cancel_left₀ hc.ne'] at this
      rw [le_inv_mul_iff₀ hc']
      have := h2 _ hr'
      have e : (c : ℝ) * (-x - (c : ℝ)⁻¹ * d) = -(c * x) - d := by field_simp
      linarith
  · rintro ⟨s, d, hd, h1, h2⟩
    refine ⟨c * s, c * d, by gcongr, ?_, fun r hr => ?_⟩
    · rw [inv_mul_lt_iff₀ hc'] at h1
      linarith
    · have hr' : c⁻¹ * r ≤ s := by
        have := mul_le_mul_right hr c⁻¹
        rwa [inv_mul_cancel_left₀ hc.ne'] at this
      have := h2 _ hr'
      rw [mul_inv_cancel_left₀ hc.ne', le_inv_mul_iff₀ hc'] at this
      linarith

lemma hit_anti (hμ : IsC μ) {x y ε : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hε : 0 ≤ ε) :
    μ (Hit x ε) ≤ μ (Hit y ε) := by
  have hx : 0 < x := hy.trans_le hxy
  let c : ℝ≥0 := ⟨y / x, by positivity⟩
  have hc : 0 < c := by
    change (0 : ℝ) < y / x
    positivity
  have h := hit_scale hμ hc x ε
  have e : (c : ℝ) * x = y := by change y / x * x = y; field_simp
  rw [e] at h
  rw [← h]
  apply measure_mono
  apply hit_mono_right
  have h1 : (c : ℝ) ≤ 1 := by change y / x ≤ 1; rwa [div_le_one hx]
  nlinarith

/-! ## The first passage time -/

/-- First passage below `-x`, cut at `M`. -/
def fp (x : ℝ) (M : ℝ≥0) : SP → ℝ≥0 := hittingBtwn (fun t (w : SP) => w.val t) (Iio (-x)) 0 M

variable {x : ℝ} {M : ℝ≥0}

lemma fp_lt_iff {t : ℝ≥0} (ht : t ≤ M) (w : SP) : fp x M w < t ↔ ∃ s < t, w.val s < -x := by
  unfold fp
  rw [hittingBtwn_lt_iff t ht]
  simp

lemma fp_above {w : SP} {r : ℝ≥0} (h : r < fp x M w) : -x ≤ w.val r := by
  by_contra hlt
  push Not at hlt
  have hM : fp x M w ≤ M := hittingBtwn_le w
  exact absurd h (not_lt.2 (hittingBtwn_le_of_mem zero_le (h.le.trans hM) hlt))

lemma fp_value {w : SP} (h : fp x M w < M) : w.val (fp x M w) ≤ -x := by
  have := Entrance.value_mem_closure (X := fun t (w : SP) => w.val t) (U := Iio (-x))
    (fun w => w.property.isRightContinuous) h
  rwa [closure_Iio] at this

/-- Events which are decided before the first passage. -/
def Obs (μ : Measure SP) (x : ℝ) (M : ℝ≥0) (A : Set SP) : Prop :=
  ∀ t ≤ M, MeasurableSet[past μ t] (A ∩ {w | fp x M w < t})

lemma past_fp (hμ : IsC μ) (t : ℝ≥0) : MeasurableSet[past μ t] {w | fp x M w < t} :=
  Entrance.measurableSet_hit_lt (past_incr hμ).adapted (fun w => w.property.isRightContinuous)
    isOpen_Iio t

lemma measurable_fp (hμ : IsC μ) : Measurable (fp x M) :=
  Entrance.measurable_hit (past_incr hμ).adapted (fun w => w.property.isRightContinuous) isOpen_Iio

lemma Obs.compl (hμ : IsC μ) {A : Set SP} (h : Obs μ x M A) : Obs μ x M Aᶜ := fun t ht => by
  have : Aᶜ ∩ {w | fp x M w < t} = {w | fp x M w < t} \ (A ∩ {w | fp x M w < t}) := by
    ext w; simp; tauto
  rw [this]
  exact (past_fp hμ t).diff (h t ht)

lemma Obs.inter {A B : Set SP} (h : Obs μ x M A) (h' : Obs μ x M B) : Obs μ x M (A ∩ B) :=
  fun t ht => by
    have : A ∩ B ∩ {w | fp x M w < t} = (A ∩ {w | fp x M w < t}) ∩ (B ∩ {w | fp x M w < t}) := by
      ext w; simp; tauto
    rw [this]
    exact (h t ht).inter (h' t ht)

lemma obs_univ (hμ : IsC μ) : Obs μ x M univ := fun t _ => by
  rw [univ_inter]; exact past_fp hμ t

lemma Obs.biInter (hμ : IsC μ) (J : Finset ℕ) {A : ℕ → Set SP} (h : ∀ j ∈ J, Obs μ x M (A j)) :
    Obs μ x M (⋂ j ∈ J, A j) := by
  induction J using Finset.induction with
  | empty => simpa using obs_univ hμ
  | insert j J _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h j (Finset.mem_insert_self _ _)).inter (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma obs_hit (hμ : IsC μ) {y : ℝ} (hy : y ≤ x) (ε : ℝ) : Obs μ x M (Hit y ε) := fun t ht => by
  have : Hit y ε ∩ {w | fp x M w < t} = HitB t y ε ∩ {w | fp x M w < t} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, fp_lt_iff ht]
    refine and_congr_left fun ⟨s₀, hs₀, hw⟩ => ⟨?_, fun h => hitB_sub _ _ _ h⟩
    rintro ⟨s, c, hc, h1, h2⟩
    rcases lt_or_ge s t with h | h
    · exact ⟨s, h, c, hc, h1, h2⟩
    · exact ⟨s₀, hs₀, c, hc, hw.trans_le (by linarith), fun r hr => h2 r (hr.trans (hs₀.le.trans h))⟩
  rw [this]
  exact (past_hitB hμ t y ε).inter (past_fp hμ t)

/-- **Strong Markov property at a first passage.** -/
theorem strong_markov (hμ : IsC μ) {A B : Set SP} (hA : MeasurableSet A) (hO : Obs μ x M A)
    (hB : MeasurableSet B) :
    μ ((A ∩ {w | fp x M w < M}) ∩ {w | shift (fp x M w) w ∈ B}) =
      μ (A ∩ {w | fp x M w < M}) * μ B := by
  have := hμ.prob
  change MeasurableSet[MeasurableSpace.comap (fun w : SP => w.val) MeasurableSpace.pi] B at hB
  obtain ⟨B', hB', rfl⟩ := hB
  have hE : MeasurableSet (A ∩ {w | fp x M w < M}) :=
    hA.inter (measurableSet_lt (measurable_fp hμ) measurable_const)
  have h := Markov.weak_strong_markov_restrict hμ.levy (past_incr hμ) measurable_joint
    (measurable_fp (x := x) (M := M) hμ) (fun t => past_fp hμ t) hE (fun t => by
      have e : A ∩ {w | fp x M w < M} ∩ {w | fp x M w < t} = A ∩ {w | fp x M w < min t M} := by
        ext w; simp; tauto
      rw [e]
      exact (past μ).mono (min_le_left t M) _ (hO _ (min_le_right t M)))
  have h' := congrArg (fun ν : Measure (ℝ≥0 → ℝ) => ν B') h
  have hm : Measurable (fun (w : SP) (u : ℝ≥0) => w.val (fp x M w + u) - w.val (fp x M w)) :=
    Measurable.of_eval fun u =>
      (measurable_joint.comp (((measurable_fp hμ).add_const u).prodMk measurable_id)).sub
        (measurable_joint.comp ((measurable_fp hμ).prodMk measurable_id))
  have hp : Measurable (path fun t (w : SP) => w.val t) := measurable_subtype_coe
  rw [Measure.map_apply hm hB', Measure.restrict_apply (hm hB'), Measure.smul_apply,
    Measure.map_apply hp hB'] at h'
  rw [inter_comm]
  exact h'

end CriticalFK.P143
