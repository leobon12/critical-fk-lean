import CriticalFK.P229Clock
import CriticalFK.P165Corner

/-! P229: one path law for a random split. What holds for all splits on one raw event holds
almost surely for a mixture of corner laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P229
open S11

theorem ae_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    {κ : α → Measure β} (hκ : AEMeasurable κ m) {S : Set β} (hS : MeasurableSet S)
    (h : ∀ᵐ a ∂m, ∀ᵐ b ∂κ a, b ∈ S) : ∀ᵐ b ∂m.bind κ, b ∈ S := by
  show m.bind κ Sᶜ = 0
  rw [Measure.bind_apply hS.compl hκ]
  have e : ∀ᵐ a ∂m, κ a Sᶜ = 0 := h
  rw [lintegral_congr_ae e, lintegral_zero]

/-- `corner_of_raw` for a random split. -/
theorem mix_of_raw (h51 : S07.L5_1) {α : Type} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    [StandardBorelSpace α] {z : α → ℝ × ℝ} (hz : Measurable z)
    (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) (q : ℝ≥0) {Φ : F04.CadlagPath → Prop}
    (h : ∀ᵐ w ∂S07.rawCauchyLaw, ∀ x, Φ (stopCadlag q (shiftCadlag x w))) :
    ∀ᵐ v ∂m.bind (fun a => S07.cornerLaw (z a)), (q : ℝ≥0∞) < v.1 → Φ (stopCadlag q v.2) := by
  have := P164.rawCauchyLaw_spec.1
  have hms : Measurable fun p : α × F04.CadlagPath => shiftCadlag (z p.1) p.2 := by
    have h0 : Measurable fun p : α × F04.CadlagPath => F04.translatedPath (z p.1) p.2 :=
      Measurable.of_eval fun t => (hz.comp measurable_fst).add
        ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
    exact h0.subtype_mk
  have hm : Measurable fun p : α × F04.CadlagPath => stopCadlag q (shiftCadlag (z p.1) p.2) :=
    (measurable_stopCadlag q).comp hms
  have h1 : ∀ᵐ p ∂m.prod S07.rawCauchyLaw, Φ (stopCadlag q (shiftCadlag (z p.1) p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae (h.mono fun w hw => fun a : α => hw (z a)) |>.mono
      fun p hp => hp p.1
  have h2 := ThickPoints.Ha.ae_map_of_ae hm h1
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h3 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0))
  have hS : MeasurableSet {v : S07.CornerPath | (q : ℝ≥0∞) < v.1 → stopCadlag q v.2 ∉ N} := by
    have e : {v : S07.CornerPath | (q : ℝ≥0∞) < v.1 → stopCadlag q v.2 ∉ N} =
        {v | (q : ℝ≥0∞) < v.1}ᶜ ∪ {v | stopCadlag q v.2 ∈ Nᶜ} := by
      ext v; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      (((measurable_stopCadlag q).comp measurable_snd) hNm.compl)
  refine (ae_bind ((P165.measurable_cornerLaw h51).comp hz).aemeasurable hS ?_).mono fun v hv hl => by
    by_contra hn; exact hv hl (hN hn)
  filter_upwards [hq, h3] with a ha h4
  exact corner_of_raw ha q (Φ := fun y => y ∉ N) h4

variable {α : Type} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    [StandardBorelSpace α] {z : α → ℝ × ℝ}

/-- The clock for a random split. -/
theorem mix_readout (h51 : S07.L5_1) (hz : Measurable z) (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂m.bind (fun a => S07.cornerLaw (z a)), ClockReadout v := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂m.bind (fun a => S07.cornerLaw (z a)),
      ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
        ∀ a, SideClock (fun t => S07.coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine mix_of_raw h51 hz hq q (Φ := fun y => ∀ a,
      SideClock (fun t => S07.coordinate a (y.val t)) q) ?_
    filter_upwards [raw_clock] with w hw x a
    refine sideClock_congr (fun u hu => ?_) (hw a q)
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag x w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (S07.coordinate a x) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a x (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv
  have hc : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a, SideClock (S07.sidePath v a) T := by
    intro T hT a
    obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
    obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
    have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
    exact (sideClock_congr (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3).mono
      (Iic_subset_Iic.mpr hq1.le)
  have h1 : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T := fun T hT =>
    uniformClock_of hT (hc T hT)
  exact ⟨h1, fun F s t hst ht => elapsedClock_of hst (h1 t ht) F⟩

/-- Heights and lifetime for a random split. -/
theorem mix_heights (h51 : S07.L5_1) (hz : Measurable z) (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂m.bind (fun a => S07.cornerLaw (z a)),
      (0 < v.1 ∧ v.1 < ⊤) ∧ ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h) := by
  have hm : ∀ a : S07.Side, MeasurableSet {v : S07.CornerPath | ∀ᵐ h : ℝ, P164.Good v (a, h)} := by
    intro a
    have h0 : MeasurableSet {p : S07.CornerPath × ℝ | P164.Good p.1 (a, p.2)} :=
      P164.measurableSet_good.preimage
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact measurable_measure_prodMk_left h0.compl (measurableSet_singleton 0)
  have hS : MeasurableSet {v : S07.CornerPath |
      (0 < v.1 ∧ v.1 < ⊤) ∧ ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h)} := by
    refine ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter ?_
    have e : {v : S07.CornerPath | ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h)} =
        {v | ∀ᵐ h : ℝ, P164.Good v (.left, h)} ∩ {v | ∀ᵐ h : ℝ, P164.Good v (.right, h)} := by
      ext v
      exact ⟨fun h => ⟨h _, h _⟩, fun h a => by cases a; exacts [h.1, h.2]⟩
    show MeasurableSet {v : S07.CornerPath | ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h)}
    rw [e]; exact (hm .left).inter (hm .right)
  refine ae_bind ((P165.measurable_cornerLaw h51).comp hz).aemeasurable hS (hq.mono fun a ha => ?_)
  filter_upwards [(cornerLaw_spec ha).2.2.1, ae_good_heights ha] with v h1 h2
  exact ⟨⟨h1.2.1, h1.2.2.1⟩, h2⟩

end CriticalFK.P229
