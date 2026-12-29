import CriticalFK.P469Clock
import CriticalFK.P229Mix
import CriticalFK.P459Mix

/-! The all-threshold clock under the infinite mixture used by Q12.
The null set is obtained before conditioning, so the conclusion does not
require measurability of the uncountable clock property. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07 P229

theorem sfinite_mix_of_raw {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    {m : Measure α} [SFinite m] {z : α → ℝ × ℝ} (hz : Measurable z)
    (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) (q : ℝ≥0)
    {Φ : F04.CadlagPath → Prop}
    (h : ∀ᵐ w ∂rawCauchyLaw, ∀ x, Φ (stopCadlag q (shiftCadlag x w))) :
    ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)),
      (q : ℝ≥0∞) < v.1 → Φ (stopCadlag q v.2) := by
  have := P164.rawCauchyLaw_spec.1
  have hms : Measurable fun p : α × F04.CadlagPath => shiftCadlag (z p.1) p.2 := by
    have h0 : Measurable fun p : α × F04.CadlagPath => F04.translatedPath (z p.1) p.2 :=
      Measurable.of_eval fun t => (hz.comp measurable_fst).add
        ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
    exact h0.subtype_mk
  have hm := (measurable_stopCadlag q).comp hms
  have h1 : ∀ᵐ p ∂m.prod rawCauchyLaw, Φ (stopCadlag q (shiftCadlag (z p.1) p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae (h.mono fun w hw => fun a : α => hw (z a))
      |>.mono fun p hp => hp p.1
  have h2 := ThickPoints.Ha.ae_map_of_ae hm h1
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h3 := Measure.ae_ae_of_ae_prod
    (ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0))
  have hS : MeasurableSet {v : CornerPath |
      (q : ℝ≥0∞) < v.1 → stopCadlag q v.2 ∉ N} := by
    have e : {v : CornerPath | (q : ℝ≥0∞) < v.1 → stopCadlag q v.2 ∉ N} =
        {v | (q : ℝ≥0∞) < v.1}ᶜ ∪ {v | stopCadlag q v.2 ∈ Nᶜ} := by
      ext v
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      (((measurable_stopCadlag q).comp measurable_snd) hNm.compl)
  refine (P229.ae_bind ((P165.measurable_cornerLaw P149.L5_1_of).comp hz).aemeasurable
    hS ?_).mono fun v hv hl => ?_
  · filter_upwards [hq, h3] with a ha h4
    exact corner_of_raw ha q (Φ := fun y => y ∉ N) h4
  · by_contra hn
    exact hv hl (hN hn)

theorem sfinite_mix_clock {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    {m : Measure α} [SFinite m] {z : α → ℝ × ℝ} (hz : Measurable z)
    (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)),
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a, SideClock (sidePath v a) T := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂m.bind (fun a => cornerLaw (z a)),
      ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
        ∀ a, SideClock (fun t => coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine sfinite_mix_of_raw hz hq q (Φ := fun y => ∀ a,
      SideClock (fun t => coordinate a (y.val t)) q) ?_
    filter_upwards [raw_clock] with w hw x a
    refine sideClock_congr (fun u hu => ?_) (hw a q)
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag x w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (coordinate a x) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a x (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv T hT a
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
  exact (sideClock_congr (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3).mono
    (Iic_subset_Iic.mpr hq1.le)

end CriticalFK.P469

#print axioms CriticalFK.P469.sfinite_mix_clock
