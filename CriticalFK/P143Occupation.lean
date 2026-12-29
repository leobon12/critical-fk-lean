import CriticalFK.P143HeightRenew
import CriticalFK.P143Low

/-! # P143, part 9. A small overshoot leaves many grid times near the running minimum -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {δ : ℝ≥0}

/-- The path stays within distance one of zero up to time `δ`. -/
def calm (δ : ℝ≥0) : Set SP := ⋂ i : {i : ℕ // TopologicalSpace.denseSeq ℝ≥0 i < δ}, {w : SP | |w.val (TopologicalSpace.denseSeq ℝ≥0 i)| ≤ 1}

lemma measurable_calm (δ : ℝ≥0) : MeasurableSet (calm δ) :=
  MeasurableSet.iInter fun i => measurableSet_le (measurable_eval _).abs measurable_const

lemma calm_iff (δ : ℝ≥0) (w : SP) : w ∈ calm δ ↔ ∀ u < δ, |w.val u| ≤ 1 := by
  simp only [calm, mem_iInter, mem_ofPred_eq, Subtype.forall]
  refine ⟨fun h u hu => ?_, fun h i hi => h _ hi⟩
  by_contra hlt
  push Not at hlt
  have hU : {y : ℝ | 1 < |y|} ∈ 𝓝 (w.val u) :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hlt
  obtain ⟨b, _, hbd, hb, i, hi⟩ := exists_dense_near w hu hU
  have h1 := hb _ ⟨hi.1.le, hi.2⟩
  have h2 := h i (hi.2.trans_le hbd)
  simp only [mem_ofPred_eq] at h1
  linarith

lemma exists_calm (hμ : IsC μ) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ 2⁻¹ ≤ μ (calm δ) := by
  have := hμ.prob
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hanti : Antitone e := fun a b h => by
    simp only [e]
    gcongr
  have hmono : Monotone fun n => calm (e n) := fun a b h w hw => by
    rw [calm_iff] at hw ⊢
    exact fun u hu => hw u (hu.trans_le (hanti h))
  have hfull : μ (⋃ n, calm (e n)) = 1 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion fun n => measurable_calm _) |>.symm]
    apply measure_mono_null _ (ae_iff.1 hμ.levy.zero)
    intro w hw h0
    apply hw
    have h0' : w.val 0 = 0 := h0
    have hU : Icc (-1 : ℝ) 1 ∈ 𝓝 (w.val 0) := by rw [h0']; exact Icc_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨b, hb0, _, hb, _⟩ := exists_dense_near w (zero_lt_one (α := ℝ≥0)) hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb0
    refine mem_iUnion.2 ⟨n, (calm_iff _ _).2 fun u hu => abs_le.2 (hb u ⟨zero_le, hu.trans hn⟩)⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hfull] at ht
  have hlt : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  refine ⟨e n, by simp only [e]; positivity, ?_, hn.le⟩
  have h := hanti (Nat.zero_le n)
  simpa [e] using h

/-- At grid time `i` the path is in the cell of `l` and close to its running minimum. -/
def near (δ : ℝ≥0) (l i : ℕ) : Set SP :=
  {w | w.val (pt δ i) ∈ Ioo (-(4 * l : ℝ) - 5 / 2) (-(4 * l : ℝ) + 3 / 2) ∧
    ∀ j ≤ i, w.val (pt δ i) - w.val (pt δ j) ≤ 3}

lemma measurable_near (δ : ℝ≥0) (l i : ℕ) : MeasurableSet (near δ l i) := by
  refine MeasurableSet.inter ((measurable_eval _) measurableSet_Ioo) ?_
  change MeasurableSet {w : SP | ∀ j ≤ i, w.val (pt δ i) - w.val (pt δ j) ≤ 3}
  rw [setOf_forall_le]
  exact Finset.measurableSet_biInter _ fun j _ =>
    measurableSet_le ((measurable_eval _).sub (measurable_eval _)) measurable_const

lemma exists_near (hδ : 0 < δ) {M : ℝ≥0} {N : ℕ} (hN : M / δ + 1 < N) {l : ℕ} {w : SP}
    (h1 : w ∈ Hit (4 * l : ℝ) 1) (h2 : fp (4 * l : ℝ) M w < M)
    (h3 : shift (fp (4 * l : ℝ) M w) w ∈ calm δ) : ∃ i ∈ Finset.range N, w ∈ near δ l i := by
  set S := fp (4 * l : ℝ) M w with hS
  obtain ⟨c, hc, hc0, hv⟩ := hit_fp h2 h1
  have hv' := fp_value h2
  rw [calm_iff] at h3
  simp only [shift_val] at h3
  let i := ⌈S / δ⌉₊
  have hi1 : S ≤ pt δ i := by
    have := Nat.le_ceil (S / δ)
    rwa [div_le_iff₀ hδ] at this
  have hi2 : pt δ i < S + δ := by
    have := Nat.ceil_lt_add_one (zero_le (a := S / δ))
    have h := mul_lt_mul_of_pos_right this hδ
    rwa [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  have hiN : i < N := by
    have h4 : (i : ℝ≥0) < N := by
      refine (Nat.ceil_lt_add_one (zero_le (a := S / δ))).trans_le (le_trans ?_ hN.le)
      have : S / δ ≤ M / δ := by gcongr
      gcongr
    exact_mod_cast h4
  have key : ∀ r, S ≤ r → r < S + δ → |w.val r - w.val S| ≤ 1 := by
    intro r hr hr'
    obtain ⟨u, rfl⟩ := exists_add_of_le hr
    exact h3 u (by simpa using hr')
  have hki := abs_le.1 (key _ hi1 hi2)
  refine ⟨i, Finset.mem_range.2 hiN, ⟨by linarith [hki.1], by linarith [hki.2]⟩, fun j hj => ?_⟩
  rcases lt_or_ge (pt δ j) S with h | h
  · linarith [fp_above h, hki.2]
  · have := abs_le.1 (key _ h ((pt_mono δ hj).trans_lt hi2))
    linarith [this.1, hki.2]

lemma near_disjoint (i : ℕ) : Pairwise (Function.onFun Disjoint fun l => near δ l i) := by
  have key : ∀ a b : ℕ, a < b → Disjoint (near δ a i) (near δ b i) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro w ha hb
    have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith [ha.1.1, hb.1.2]
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact (key b a h).symm

lemma near_sum (hμ : IsC μ) (L i : ℕ) : ∑ l ∈ Finset.Ico L (2 * L), μ (near δ l i) ≤
    μ (low δ i ∩ {w | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)}) := by
  rw [← measure_biUnion_finset (fun a _ b _ hab => near_disjoint i hab) fun l _ => measurable_near δ l i]
  have hm : MeasurableSet (low δ i ∩ {w : SP | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)}) :=
    (measurable_low hμ i).inter ((measurable_eval _) measurableSet_Ioo)
  rw [← (neg_preserving hμ).measure_preimage hm.nullMeasurableSet,
    ← (rev_preserving hμ (pt δ i)).measure_preimage (measurable_neg hm).nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [rev_grid hμ δ i, hμ.levy.zero] with w hw h0 hmem
  have hmem' : w ∈ ⋃ l ∈ Finset.Ico L (2 * L), near δ l i := hmem
  simp only [mem_iUnion, exists_prop] at hmem'
  obtain ⟨l, hl, h1, h2⟩ := hmem'
  have hl' := Finset.mem_Ico.1 hl
  have hl1 : (L : ℝ) ≤ l := by exact_mod_cast hl'.1
  have hl2 : (l : ℝ) + 1 ≤ 2 * L := by exact_mod_cast hl'.2
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [neg_val, hw j hj]
    linarith [h2 (i - j) (Nat.sub_le _ _)]
  · change (neg (rev (pt δ i) w)).val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)
    rw [neg_val, hw i le_rfl, Nat.sub_self, pt_zero]
    have h0' : w.val 0 = 0 := h0
    rw [h0', sub_zero]
    constructor <;> linarith [h1.1, h1.2]

/-- **Occupation bound.** -/
theorem occupation (hμ : IsC μ) (hδ : 0 < δ) (hc : 2⁻¹ ≤ μ (calm δ)) {M : ℝ≥0} {N : ℕ}
    (hN : M / δ + 1 < N) (L : ℕ) :
    ∑ l ∈ Finset.Ico L (2 * L), μ (HitB M (4 * l : ℝ) 1) ≤
      2 * ∑ i ∈ Finset.range N,
        μ (low δ i ∩ {w | w.val (pt δ i) ∈ Ioo ((4 * L : ℝ) - 2) (8 * L)}) := by
  have h1 : ∀ l : ℕ, μ (HitB M (4 * l : ℝ) 1) ≤ 2 * ∑ i ∈ Finset.range N, μ (near δ l i) := by
    intro l
    have hs := strong_markov (M := M) hμ (measurable_Hit hμ (4 * l : ℝ) 1) (obs_hit hμ le_rfl 1)
      (measurable_calm δ)
    have hsub : μ (HitB M (4 * l : ℝ) 1) ≤ μ (Hit (4 * l : ℝ) 1 ∩ {w | fp (4 * l : ℝ) M w < M}) :=
      measure_mono fun w hw => ⟨hitB_sub _ _ _ hw, (hitB_fp hw).1⟩
    have hhalf : μ (HitB M (4 * l : ℝ) 1) * 2⁻¹ ≤ ∑ i ∈ Finset.range N, μ (near δ l i) := by
      calc _ ≤ μ (Hit (4 * l : ℝ) 1 ∩ {w | fp (4 * l : ℝ) M w < M}) * μ (calm δ) :=
            mul_le_mul' hsub hc
        _ ≤ μ (⋃ i ∈ Finset.range N, near δ l i) := by
            rw [← hs]
            apply measure_mono
            rintro w ⟨⟨h1, h2⟩, h3⟩
            simpa only [mem_iUnion, exists_prop] using exists_near hδ hN h1 h2 h3
        _ ≤ _ := measure_biUnion_finset_le _ _
    calc _ = 2 * (μ (HitB M (4 * l : ℝ) 1) * 2⁻¹) := by
          rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            mul_one]
      _ ≤ _ := mul_le_mul_right hhalf _
  calc _ ≤ ∑ l ∈ Finset.Ico L (2 * L), 2 * ∑ i ∈ Finset.range N, μ (near δ l i) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = 2 * ∑ i ∈ Finset.range N, ∑ l ∈ Finset.Ico L (2 * L), μ (near δ l i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun i _ => near_sum hμ L i) _

end CriticalFK.P143
