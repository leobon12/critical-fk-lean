import CriticalFK.P662Corner
import CriticalFK.P660Good

/-! P1311: a fixed positive number is almost surely not the size of a jump of the corner path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1311
open F04 S07 P662

/-- No jump before `H` has the size `c`. -/
def Misses (c : ℝ) (H : ℝ≥0∞) (w : RawPath) : Prop := ∀ j : ℝ≥0 × Side, IsJump (H, w) j → |jump w j.2 j.1| ≠ c

theorem misses_null (c : ℝ) (H : ℝ≥0∞) (μ : Measure RawPath) [SFinite μ] : NullMeasurableSet {w | Misses c H w} μ := by
  have hj : MeasurableSet {p : RawPath × (ℝ≥0 × Side) | IsJump (H, p.1) p.2} :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_snd.fst.coe_nnreal_ennreal measurable_const).inter
        (measurableSet_eq_fun measurable_jump_side measurable_const).compl)
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0 × Side)
    (E := {p | IsJump (H, p.1) p.2 ∧ |jump p.1 p.2.2 p.2.1| = c})
    (hj.inter (measurableSet_eq_fun measurable_jump_side.abs measurable_const))
  convert h.compl using 1
  ext w
  simp only [Misses, mem_ofPred_eq, mem_compl_iff, not_exists, not_and]

theorem raw_misses {P : Measure RawPath} (hP : IsRawCauchyLaw P) (c : ℝ) : ∀ᵐ w ∂P, Misses c ⊤ w := by
  obtain ⟨Q, hQ, hL, hl, hg⟩ := scalar_law_exists
  have := hQ
  have hmL : ∀ t, Measurable (fun w : RawPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : ∀ t, Measurable (fun w : RawPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have h1 := Transfer.levy_pullback hL hmL (measurePreserving_fst : MeasurePreserving Prod.fst (Q.prod Q) Q)
  have h2 := Transfer.levy_pullback hL hmL (measurePreserving_snd : MeasurePreserving Prod.snd (Q.prod Q) Q)
  have hP' : IsRawCauchyLaw ((Q.prod Q).map combine) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff measurable_combine.aemeasurable).2 inferInstance
    · exact Transfer.levy_map hmL (fun w => w.property.continuous_comp continuous_fst) measurable_combine h1
    · exact Transfer.levy_map hmR (fun w => w.property.continuous_comp continuous_snd) measurable_combine h2
    · exact (Transfer.independent_pair_map_iff measurable_combine (Measurable.of_eval hmL) (Measurable.of_eval hmR)).2
        (indepFun_prod (Measurable.of_eval hmL) (Measurable.of_eval hmL))
    · intro t
      have ht := (hl t).comp (measurePreserving_fst : MeasurePreserving Prod.fst (Q.prod Q) Q).hasLaw
      exact CanonicalLaw.law_map measurable_combine (hmL t) ht
    · intro t
      have ht := (hl t).comp (measurePreserving_snd : MeasurePreserving Prod.snd (Q.prod Q) Q).hasLaw
      exact CanonicalLaw.law_map measurable_combine (hmR t) ht
  rw [F04.raw_cauchy_unique hP hP']
  have := hP'.1
  have hnull := misses_null c ⊤ ((Q.prod Q).map combine)
  refine ae_map_of_null measurable_combine hnull ?_
  have hg' := hg {c} (countable_singleton c)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg', Measure.quasiMeasurePreserving_snd.ae hg']
    with q h3 h4 j hj he
  obtain ⟨t, a⟩ := j
  cases a
  · exact h3.1 t hj.1 hj.2.2 he
  · exact h4.1 t hj.1 hj.2.2 he

/-- The corner path. -/
theorem corner_misses {P : Measure RawPath} (hP : IsRawCauchyLaw P) {Q : Measure CornerPath} {z : ℝ × ℝ}
    (hQ : S07.IsCornerTransform P z Q) (c : ℝ) : ∀ᵐ v ∂Q, ∀ n, 0 < c → jumpSize v n ≠ c := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → Misses c H (P145.stopPath H v.2) := by
    have h := P149.corner_prefix_avoids hQ H (B := {w | Misses c H w}ᶜ)
      (fun μ _ => (misses_null c H μ).compl)
      ((raw_misses hP c).mono fun w hw => not_not.mpr fun j hj => by
        have hjH : j.1 < H := ENNReal.coe_lt_coe.1 hj.2.1
        have ej := P149.jump_shiftstop hjH z w j.2
        have hj' : IsJump (⊤, w) j := ⟨hj.1, ENNReal.coe_lt_top, by
          change sideJump (0, w) j.2 j.1 ≠ 0
          rw [← ej]; exact hj.2.2⟩
        have := hw j hj'
        change |sideJump (0, P145.stopPath H (P145.shiftPath z w)) j.2 j.1| ≠ c
        rw [ej]; exact this)
    simpa only [Set.mem_compl_iff, mem_ofPred_eq, not_not] using h
  let D := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (D n)), hQ.2.2.1] with v hvD hv n hc he
  unfold jumpSize at he
  cases hn : jumpEnumeration v n with
  | none => rw [hn] at he; exact hc.ne he
  | some j =>
    rw [hn] at he
    have hj : IsJump v j := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨n, hn⟩
    have ht' : j.1 < v.1.toNNReal := ENNReal.coe_lt_coe.1
      (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using hj.2.1)
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht')
    have hkT : (D k : ℝ≥0∞) < v.1 := by
      simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ENNReal.coe_lt_coe.2 hk.2
    have e := jump_stop (H := D k) hk.1 v.2 j.2
    refine hvD k hkT j ⟨hj.1, ENNReal.coe_lt_coe.2 hk.1, ?_⟩ ?_
    · change jump (P145.stopPath (D k) v.2) j.2 j.1 ≠ 0
      rw [e]; exact hj.2.2
    · rw [e]; exact he

/-- **No jump size has an atom**, for a uniform target. -/
theorem split_misses {c : ℝ} (hc : 0 < c) (n : ℕ) : uniformSplitLaw 1 {v | jumpSize v n = c} = 0 := by
  have hm : MeasurableSet {v : CornerPath | jumpSize v n = c} := P156.measurable_jumpSize n (measurableSet_singleton c)
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
    (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  rw [uniformSplitLaw, Measure.bind_apply hm hk.aemeasurable]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  have h := P149.L5_1_of
  exact measure_eq_zero_iff_ae_notMem.2 ((corner_misses h.1 (h.2 _ hz).1 c).mono fun v hv => hv n hc)

end CriticalFK.P1311
