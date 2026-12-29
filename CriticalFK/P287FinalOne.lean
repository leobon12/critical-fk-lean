import CriticalFK.P287One

/-! P287, 8: `S41.Q4_one` from `Q3_lengths` and `Q3_limit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

variable {γ α β ε : ℝ}

/-- The single disk. -/
def oneDisk (γ α β : ℝ) (F : D1Bead → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ y, (two γ ⁻¹' sq2 α β).indicator (avg γ F) y ∂beadLaw γ 2

theorem measurable_avg (hγ : NearBelow γ) {F : D1Bead → ℝ≥0∞} (hF : Measurable F) : Measurable (avg γ F) := by
  have := trunk_prob hγ
  refine Measurable.lintegral_prod_right' (f := fun q : HField × Curve => F (q.1, fun _ => q.2)) ?_
  exact hF.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))

theorem avg_le (hγ : NearBelow γ) {F : D1Bead → ℝ≥0∞} (hF1 : ∀ x, F x ≤ 1) (y : HField) : avg γ F y ≤ 1 := by
  have := trunk_prob hγ
  exact (lintegral_mono fun c => hF1 _).trans (by simp)

theorem oneDisk_eq (hγ : NearBelow γ) (hα : 0 < α) (hαβ : α < β) {F : D1Bead → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in {p : Cut | sideLens γ p.1 ∈ square α β}, F (p.1, fun _ => p.2) ∂(beadLaw γ 2).prod (trunkLaw γ) = oneDisk γ α β F := by
  have := trunk_prob hγ
  have e : {p : Cut | sideLens γ p.1 ∈ square α β} = Prod.fst ⁻¹' (two γ ⁻¹' sq2 α β) := by
    ext p; exact mem_square hα hαβ (two γ p.1)
  have ms : MeasurableSet (two γ ⁻¹' sq2 α β) := measurable_two γ (measurableSet_sq2 α β)
  have mF : Measurable fun p : Cut => F (p.1, fun _ => p.2) := hF.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
  rw [e, ← lintegral_indicator (measurable_fst ms), lintegral_prod _ (mF.indicator (measurable_fst ms)).aemeasurable]
  refine lintegral_congr fun y => ?_
  by_cases h : y ∈ two γ ⁻¹' sq2 α β
  · rw [indicator_of_mem h]
    exact lintegral_congr fun c => indicator_of_mem (s := Prod.fst ⁻¹' (two γ ⁻¹' sq2 α β)) (a := (y, c)) h _
  · rw [indicator_of_notMem h]
    refine (lintegral_congr fun c => indicator_of_notMem (s := Prod.fst ⁻¹' (two γ ⁻¹' sq2 α β)) (a := (y, c)) h _).trans ?_
    simp

/-- The two comparisons of the chain with a short rest and the single disk. -/
theorem count_bounds (h1 : Q3_lengths) (hγ : NearBelow γ) (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) (hεβ : ε ≤ β)
    {F : D1Bead → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ x, F x ≤ 1) :
    kk γ * ∫⁻ r, count γ F (smallRest γ α β ε) r ∂disksUpTo γ ≤ (oneDisk γ α β F + beadLaw γ 2 (Edge γ (α - ε) α)) * Qm γ (Sm ε) ∧
      oneDisk γ α β F * Qm γ (Sm ε) ≤ kk γ * ∫⁻ r, count γ F (smallRest γ α β ε) r ∂disksUpTo γ + beadLaw γ 2 (Edge γ (β - ε) β) * Qm γ (Sm ε) := by
  have ms : MeasurableSet (two γ ⁻¹' sq2 α β) := measurable_two γ (measurableSet_sq2 α β)
  have ma := measurable_avg hγ hF
  have mS : ∀ y, MeasurableSet {z : E2 | z ∈ Sm ε ∧ z + two γ y ∈ sq2 α β} := fun y =>
    (measurableSet_Sm ε).inter ((measurable_id.add_const (two γ y)) (measurableSet_sq2 α β))
  have e : kk γ * ∫⁻ r, count γ F (smallRest γ α β ε) r ∂disksUpTo γ =
      ∫⁻ y, avg γ F y * Qm γ {z | z ∈ Sm ε ∧ z + two γ y ∈ sq2 α β} ∂beadLaw γ 2 := by
    rw [lint_count h1 hγ hF (measurable_smallRest γ α β ε)]
    refine lintegral_congr fun y => ?_
    simp only [smallRest_eq hα hαβ]
    exact (lintegral_const_mul _ (measurable_one.indicator (mS y))).trans (by rw [lintegral_indicator_one (mS y)])
  have mE : ∀ x y, Measurable fun h => (Edge γ x y).indicator (1 : HField → ℝ≥0∞) h := fun x y => measurable_one.indicator (measurableSet_Edge γ x y)
  have md : Measurable fun y => (two γ ⁻¹' sq2 α β).indicator (avg γ F) y := ma.indicator ms
  rw [e]
  constructor
  · unfold oneDisk
    rw [← lintegral_indicator_one (measurableSet_Edge γ (α - ε) α), ← lintegral_add_left md, ← lintegral_mul_const _ (f := fun y => (two γ ⁻¹' sq2 α β).indicator (avg γ F) y + (Edge γ (α - ε) α).indicator (1 : HField → ℝ≥0∞) y) (md.add (mE _ _))]
    refine lintegral_mono fun y => ?_
    by_cases hy : two γ y ∈ sq2 α β
    · rw [indicator_of_mem (show y ∈ two γ ⁻¹' sq2 α β from hy)]
      exact mul_le_mul' le_self_add (measure_mono fun z hz => hz.1)
    · by_cases hy2 : y ∈ Edge γ (α - ε) α
      · rw [indicator_of_mem hy2]
        exact mul_le_mul' ((avg_le hγ hF1 y).trans le_add_self) (measure_mono fun z hz => hz.1)
      · have : {z : E2 | z ∈ Sm ε ∧ z + two γ y ∈ sq2 α β} = ∅ := by
          refine eq_empty_of_forall_notMem fun z hz => ?_
          rcases into_sq hε hz.1 hz.2 with h | h
          · exact hy h
          · exact hy2 h
        rw [this, measure_empty, mul_zero]; exact zero_le
  · unfold oneDisk
    rw [← lintegral_indicator_one (measurableSet_Edge γ (β - ε) β), ← lintegral_mul_const _ md, ← lintegral_mul_const _ (mE _ _),
      ← lintegral_add_right _ (g := fun y => (Edge γ (β - ε) β).indicator (1 : HField → ℝ≥0∞) y * Qm γ (Sm ε)) ((mE _ _).mul_const _)]
    refine lintegral_mono fun y => ?_
    by_cases hy : two γ y ∈ sq2 α β
    · rw [indicator_of_mem (show y ∈ two γ ⁻¹' sq2 α β from hy)]
      by_cases hy2 : y ∈ Edge γ (β - ε) β
      · rw [indicator_of_mem hy2]
        exact (mul_le_mul_left (avg_le hγ hF1 y) _).trans le_add_self
      · refine le_trans (mul_le_mul_right (measure_mono fun z hz => ?_) _) le_self_add
        exact ⟨hz, (out_sq hε hεβ hz hy).resolve_right hy2⟩
    · rw [indicator_of_notMem (show y ∉ two γ ⁻¹' sq2 α β from hy), zero_mul]; exact zero_le

/-- **Q4: one bead dominates.** -/
theorem Q4_one_of (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_limit) : CriticalFK.S41.Q4_one := by
  intro α β hα hαβ δ hδ
  have hβ : 0 < β := hα.trans hαβ
  -- constants
  set x₀ := min (α / 2) 1 with hx₀
  have x0 : 0 < x₀ := lt_min (by positivity) one_pos
  have x1 : x₀ ≤ 1 := min_le_right _ _
  have x2 : x₀ ≤ α / 2 := min_le_left _ _
  set c := (x₀ ^ 2)⁻¹ with hc
  have c0 : 0 < c := by positivity
  set ε := min (min δ (α / 2)) (δ / (32 * c)) with hε'
  have hε : 0 < ε := lt_min (lt_min hδ (by positivity)) (by positivity)
  have ε1 : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ α / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ε3 : 4 * (ε * c) ≤ δ / 8 := by
    have : ε ≤ δ / (32 * c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set C := 2 * ((β - α) * c) with hC
  have C0 : 0 ≤ C := by have := sub_pos.2 hαβ; positivity
  set η := min 1 (min (δ / (4 * (C + 1))) (δ * α / (16 * (1 + 2 * β)))) with hη'
  have hη : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : C * η ≤ δ / 4 := by
    have h3 : η ≤ δ / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have η3 : 8 * (1 + 2 * β) * η ≤ 2 * α * (δ / 4) := by
    have h3 : η ≤ δ * α / (16 * (1 + 2 * β)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hev := (rate_two_tendsto.mono_left limB_le) (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  refine exists_of_limB ?_
  filter_upwards [below_lim, coef_le h1 h2, hev, Qm_lim h1 h2 hε (show 0 < 2 * β by positivity) hη η1] with γ hγ hco ha ⟨q1, q2, q3⟩
  have ha' : rate γ 2 ≤ 1 / 2 := le_of_lt ha
  -- the tail
  have hT : kk γ * disksUpTo γ (Tail γ α β ε) ≤ ENNReal.ofReal (δ / 4) := by
    have h3 := (tail_bound h1 hγ hco ha' hα hαβ hη.le q3).trans (ENNReal.ofReal_le_ofReal η3)
    rw [ENNReal.ofReal_mul (p := 2 * α) (q := δ / 4) (by positivity)] at h3
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h3
  have eA : ∀ r : RawChain D1Bead, chainLens γ (fields r) ∈ square α β ↔ lens2 γ (fields r) ∈ sq2 α β := fun r => mem_square hα hαβ (lens2 γ (fields r))
  refine ⟨?_, fun F hF hF1 => ?_⟩
  · refine (mul_le_mul_right (measure_mono fun r hr => ?_) _).trans (hT.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    exact ⟨(eA r).1 hr.1, (ENNReal.ofReal_le_ofReal ε1).trans_lt hr.2⟩
  · rw [oneDisk_eq hγ hα hαβ hF]
    set A := {r : RawChain D1Bead | chainLens γ (fields r) ∈ square α β} with hA
    have mA : MeasurableSet A := by
      have : A = (fun r => lens2 γ (fields r)) ⁻¹' sq2 α β := by ext r; exact eA r
      rw [this]; exact ((measurable_lens2 (measurable_len γ)).comp measurable_fields) (measurableSet_sq2 α β)
    have mc := measurable_count (measurable_len γ) hF (measurable_smallRest γ α β ε)
    set G := ∫⁻ r, count γ F (smallRest γ α β ε) r ∂disksUpTo γ with hG
    -- the chain against the count
    have u1 : G ≤ ∫⁻ r in A, F (mainBead γ r) ∂disksUpTo γ := by
      rw [← lintegral_indicator mA]
      refine lintegral_mono fun r => ?_
      by_cases hr : r ∈ A
      · rw [indicator_of_mem hr]; exact count_le hα hαβ hε (by linarith) F ((eA r).1 hr)
      · rw [indicator_of_notMem hr, le_zero_iff, count, ENNReal.tsum_eq_zero]
        intro n
        rcases r n with _ | x
        · rfl
        · rw [Option.elim_some, smallRest, indicator_of_notMem (fun h => hr ((eA r).2 h.1)), mul_zero]
    have u2 : ∫⁻ r in A, F (mainBead γ r) ∂disksUpTo γ ≤ G + disksUpTo γ (Tail γ α β ε) := by
      rw [← lintegral_indicator mA]
      calc _ ≤ ∫⁻ r, (count γ F (smallRest γ α β ε) r + (Tail γ α β ε).indicator 1 r) ∂disksUpTo γ := by
            refine lintegral_mono fun r => ?_
            by_cases hr : r ∈ A
            · rw [indicator_of_mem hr]
              by_cases ht : r ∈ Tail γ α β ε
              · rw [indicator_of_mem ht]; exact (hF1 _).trans le_add_self
              · exact (le_count hα hαβ F ((eA r).1 hr) ht).trans le_self_add
            · rw [indicator_of_notMem hr]; exact zero_le
        _ = G + ∫⁻ r, (Tail γ α β ε).indicator 1 r ∂disksUpTo γ := lintegral_add_left mc _
        _ ≤ _ := add_le_add_right (lintegral_indicator_one_le _) _
    -- the count against the disk
    obtain ⟨b1, b2⟩ := count_bounds h1 hγ hα hαβ hε (by linarith) hF hF1
    have hV : oneDisk γ α β F ≤ ENNReal.ofReal C := by
      have h3 := bead_Icc h1 hγ .left (hco .left) (by linarith) x0 x1 (by linarith) hαβ.le
      refine le_trans ?_ h3
      have mI : MeasurableSet {h : HField | len γ Side.left h ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β)} := measurable_len γ .left measurableSet_Icc
      rw [← lintegral_indicator_one mI]
      refine lintegral_mono fun y => ?_
      by_cases hy : two γ y ∈ sq2 α β
      · rw [indicator_of_mem (show y ∈ two γ ⁻¹' sq2 α β from hy), indicator_of_mem (show y ∈ {h : HField | len γ Side.left h ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β)} from hy.1)]
        exact avg_le hγ hF1 y
      · rw [indicator_of_notMem (show y ∉ two γ ⁻¹' sq2 α β from hy)]; exact zero_le
    have hE1 : beadLaw γ 2 (Edge γ (α - ε) α) ≤ ENNReal.ofReal (δ / 8) :=
      (edge_le h1 hγ hco (by linarith) x0 x1 (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal (by rw [sub_sub_cancel]; exact ε3))
    have hE2 : beadLaw γ 2 (Edge γ (β - ε) β) ≤ ENNReal.ofReal (δ / 8) :=
      (edge_le h1 hγ hco (by linarith) x0 x1 (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal (by rw [sub_sub_cancel]; exact ε3))
    set V := oneDisk γ α β F with hV'
    change Qm γ (Sm ε) ≤ _ at q1
    change _ ≤ Qm γ (Sm ε) at q2
    have q1' : Qm γ (Sm ε) ≤ ENNReal.ofReal 2 := q1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have e8 : ENNReal.ofReal (δ / 8) * ENNReal.ofReal 2 = ENNReal.ofReal (δ / 4) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have eη : V * ENNReal.ofReal η ≤ ENNReal.ofReal (δ / 4) := by
      refine (mul_le_mul_left hV _).trans ?_
      rw [← ENNReal.ofReal_mul C0]
      exact ENNReal.ofReal_le_ofReal η2
    change Within (kk γ * _) V δ
    constructor
    · calc kk γ * ∫⁻ r in A, F (mainBead γ r) ∂disksUpTo γ ≤ kk γ * G + kk γ * disksUpTo γ (Tail γ α β ε) := by
            rw [← mul_add]; exact mul_le_mul_right u2 _
        _ ≤ (V + ENNReal.ofReal (δ / 8)) * Qm γ (Sm ε) + ENNReal.ofReal (δ / 4) :=
            add_le_add (b1.trans (mul_le_mul_left (add_le_add_right hE1 _) _)) hT
        _ ≤ (V * ENNReal.ofReal (1 + η) + ENNReal.ofReal (δ / 8) * ENNReal.ofReal 2) + ENNReal.ofReal (δ / 4) := by
            rw [add_mul]; gcongr
        _ ≤ ((V + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 4) := by
            rw [e8, ENNReal.ofReal_add zero_le_one hη.le, ENNReal.ofReal_one, mul_add, mul_one]; gcongr
        _ = V + ENNReal.ofReal (δ / 4 + δ / 4 + δ / 4) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]; ring
        _ ≤ _ := by gcongr; linarith
    · have s1 : V = V * ENNReal.ofReal (1 - η) + V * ENNReal.ofReal η := by
        rw [← mul_add, ← ENNReal.ofReal_add (by linarith) hη.le, sub_add_cancel, ENNReal.ofReal_one, mul_one]
      calc V = V * ENNReal.ofReal (1 - η) + V * ENNReal.ofReal η := s1
        _ ≤ V * Qm γ (Sm ε) + ENNReal.ofReal (δ / 4) := add_le_add (mul_le_mul_right q2 _) eη
        _ ≤ (kk γ * G + ENNReal.ofReal (δ / 8) * ENNReal.ofReal 2) + ENNReal.ofReal (δ / 4) := by
            refine add_le_add_left (b2.trans ?_) _
            gcongr
        _ = kk γ * G + ENNReal.ofReal (δ / 4 + δ / 4) := by rw [e8, ENNReal.ofReal_add (by positivity) (by positivity)]; ring
        _ ≤ _ := by
            refine add_le_add (mul_le_mul_right u1 _) (ENNReal.ofReal_le_ofReal (by linarith))

end CriticalFK.P287
