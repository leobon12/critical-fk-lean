import CriticalFK.F04OpenEntrance
import CriticalFK.F04DisjointJumps
import CriticalFK.F04PairMarkov
import CriticalFK.F04KilledPower

/-! # Compact exit times, including the post-jump value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def boxExit (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) : CadlagPath → ℝ≥0 :=
  hittingBtwn (fun t w => z + w.val t) (Icc a b ×ˢ Icc a b)ᶜ 0 T

lemma boxExit_le (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) (w : CadlagPath) :
    boxExit z a b T w ≤ T := hittingBtwn_le w

lemma boxExit_before (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) (w : CadlagPath)
    {t : ℝ≥0} (ht : t < boxExit z a b T w) : z + w.val t ∈ Icc a b ×ˢ Icc a b :=
  not_not.mp (notMem_of_lt_hittingBtwn ht zero_le)

theorem boxExit_stopping {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) :
    IsStoppingTime 𝓕.rightCont (fun w => (boxExit z a b T w : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have hm : ∀ t, Measurable[𝓕 t] (fun w : CadlagPath => z + w.val t) :=
    fun t => measurable_const.add (h𝓕.adapted t)
  have hc : ∀ w : CadlagPath, IsRightContinuous (fun t => z + w.val t) :=
    fun w => (w.2.continuous_comp (continuous_const.add continuous_id)).isRightContinuous
  have h := Entrance.measurableSet_hit_lt (M := T) (U := (Icc a b ×ˢ Icc a b)ᶜ) hm hc
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl t
  simpa only [WithTop.coe_lt_coe, boxExit] using (𝓕.le_rightCont t) _ h

theorem measurable_boxExit {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) : Measurable (boxExit z a b T) :=
  Entrance.measurable_hit (fun t => measurable_const.add (h𝓕.adapted t))
    (fun w => (w.2.continuous_comp (continuous_const.add continuous_id)).isRightContinuous)
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl

lemma left_limits_at_boxExit {z : ℝ × ℝ} {a b : ℝ} {T : ℝ≥0} {w : CadlagPath}
    (ht : 0 < boxExit z a b T w) :
    z.1 + Function.leftLim (fun s => (w.val s).1) (boxExit z a b T w) ∈ Icc a b ∧
    z.2 + Function.leftLim (fun s => (w.val s).2) (boxExit z a b T w) ∈ Icc a b := by
  let τ := boxExit z a b T w
  let q : ℕ → ℝ≥0 := fun n => τ - 1 / ((n : ℝ≥0) + 1)
  have hq : Tendsto q atTop (𝓝[<] τ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun n => tsub_lt_self ht (by positivity)⟩
    simpa only [tsub_zero] using (tendsto_const_nhds (x := τ)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hb : ∀ n, z + w.val (q n) ∈ Icc a b ×ˢ Icc a b := fun n =>
    boxExit_before z a b T w (tsub_lt_self ht (by positivity))
  constructor
  · apply isClosed_Icc.mem_of_tendsto
      (tendsto_const_nhds.add (((w.2.continuous_comp continuous_fst).tendsto_nhdsLT_leftLim τ).comp hq))
    exact .of_forall fun n => (hb n).1
  · apply isClosed_Icc.mem_of_tendsto
      (tendsto_const_nhds.add (((w.2.continuous_comp continuous_snd).tendsto_nhdsLT_leftLim τ).comp hq))
    exact .of_forall fun n => (hb n).2

theorem raw_boxExit_overshoot {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {a b : ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ t ≤ boxExit z a b T w,
      a ≤ (z + w.val t).1 ∨ a ≤ (z + w.val t).2 := by
  filter_upwards [Jumps.raw_no_common_jumps hP, hP.2.1.zero, hP.2.2.1.zero] with w hw h0L h0R
  intro t ht
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact Or.inl (boxExit_before z a b T w hlt).1.1
  · by_cases ht0 : boxExit z a b T w = 0
    · rw [ht0]
      exact Or.inl (by simpa only [Prod.fst_add, h0L, add_zero] using hz.1.1)
    · have hleft := left_limits_at_boxExit (pos_iff_ne_zero.mpr ht0)
      rcases hw (boxExit z a b T w) with hL | hR
      · apply Or.inl
        change a ≤ z.1 + (w.val (boxExit z a b T w)).1
        simpa only [hL] using hleft.1.1
      · apply Or.inr
        change a ≤ z.2 + (w.val (boxExit z a b T w)).2
        simpa only [hR] using hleft.2.1

theorem raw_killedPower_stopped_bound {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {a b : ℝ} (ha : 0 < a) (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) (k : ℕ) :
    ∀ᵐ w ∂P, ∀ t ≤ boxExit z a b T w, |killedPower k (z + w.val t)| ≤ (a ^ k)⁻¹ := by
  filter_upwards [raw_boxExit_overshoot hP hz T] with w hw
  intro t ht
  rw [abs_of_nonneg (killedPower_nonneg k _)]
  exact killedPower_bound k ha (hw t ht)

#print axioms boxExit_stopping
#print axioms raw_boxExit_overshoot

end CriticalFK.F04.Localization
