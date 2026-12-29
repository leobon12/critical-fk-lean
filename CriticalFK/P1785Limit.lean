import CriticalFK.P1291Limit

/-! P1785: a closed condition with a constant, which holds at almost every stable chart from some size on, holds for
the limit record. (The proof of `P1291.loose_null` for any closed sets.) -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1785
open I01 P559 P1291

variable {Ω : Type} [MeasurableSpace Ω]

theorem closed_limit {c : FiniteChartCode} {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) {C : ℕ → Set (BlockJoint c)}
    (hC : ∀ n, IsClosed (C n)) (hmono : Monotone C)
    (hf : ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, ∃ n, ∀ᶠ j in atTop, finiteJointAt p F c j z ∈ C n) :
    ∀ᵐ z ∂allChartMeasure p c, ∃ n, limitJointAt p L c z ∈ C n := by
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hbo := (P1290.nice_joint c).bo
  set ν := p.law.prod mosaicMarkLaw with hν
  set S := stableChartEvent p c bound with hSdef
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.1.2.1 j).2.1
  have hS : MeasurableSet S := stable_measurable p hms c bound
  have hE : ∀ j, MeasurableSet (finiteChartEvent p c bound j) := fun j =>
    P1115.event_measurable p c bound j (hms j)
  obtain ⟨-, hfinS, -, hw, -⟩ := hp.2.2.2.2.2 c bound
  have hSfin : ν S ≠ ⊤ := by
    have h := hfinS.measure_univ_lt_top
    unfold limitChartMeasure at h
    rw [Measure.restrict_apply_univ] at h
    exact h.ne
  have hmass : Tendsto (fun j => ν (finiteChartEvent p c bound j)) atTop (𝓝 (ν S)) := by
    have h := P1290.mass_tendsto hw
    have e1 : limitChartJoint p L c bound univ = ν S := by
      change (limitChartMeasure p c bound).map (limitJointAt p L c) univ = _
      rw [Measure.map_apply (measurable_limitJointAt p F L hp c) .univ, preimage_univ]
      exact Measure.restrict_apply_univ _
    have e2 : ∀ j, finiteChartJoint p F c bound j univ = ν (finiteChartEvent p c bound j) := fun j => by
      change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) univ = _
      rw [Measure.map_apply (hm j) .univ, preimage_univ]
      exact Measure.restrict_apply_univ _
    rw [e1] at h
    exact h.congr e2
  have hoff := off_stable hE hS (fun x hx => hx) hSfin hmass
  let Bad : ℕ → ℕ → Set (Ω × MosaicMarks) := fun n j => finiteJointAt p F c j ⁻¹' (C n)ᶜ
  have hBad : ∀ n j, MeasurableSet (Bad n j) := fun n j => hm j (hC n).isOpen_compl.measurableSet
  let A : ℕ → Set (Ω × MosaicMarks) := fun n => S ∩ ⋃ j ≥ n, Bad n j
  have hA : ∀ n, MeasurableSet (A n) := fun n => hS.inter (.iUnion fun j => .iUnion fun _ => hBad n j)
  have hdec : Antitone A := by
    rintro n m hnm z ⟨h1, h2⟩
    obtain ⟨j, hj, h2⟩ := mem_iUnion₂.1 h2
    exact ⟨h1, mem_iUnion₂.2 ⟨j, hnm.trans hj, fun h => h2 (hmono hnm h)⟩⟩
  have hzero : ν (⋂ n, A n) = 0 := by
    have h := (ae_restrict_iff' hS).1 (hf bound)
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
    intro hgood
    have hz := mem_iInter.1 hz
    obtain ⟨n0, hev⟩ := hgood (hz 0).1
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨j, hj, hb⟩ := mem_iUnion₂.1 (hz (max N n0)).2
    exact hb (hmono (le_max_right _ _) (hN j ((le_max_left _ _).trans hj)))
  have hlim : Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) hdec
      ⟨0, ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)⟩
  have hnull : limitChartJoint p L c bound (⋂ n : ℕ, (C n)ᶜ) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) zero_le
    rw [zero_add]
    rcases eq_or_ne η ⊤ with rfl | hηt
    · exact le_top
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hη2).exists
    refine (measure_mono (iInter_subset _ n)).trans
      (P1295.joint_open_le hp hm bound (hC n).isOpen_compl hηt ?_)
    filter_upwards [hoff.eventually_lt_const hη2, eventually_ge_atTop n] with j h1 h2
    have h3 : finiteChartMeasure p c bound j (Bad n j) ≤
        ν (finiteChartEvent p c bound j \ S) + ν (A n) := by
      unfold finiteChartMeasure
      rw [Measure.restrict_apply (hBad n j)]
      refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
      by_cases hzS : z ∈ S
      · exact .inr ⟨hzS, mem_iUnion₂.2 ⟨j, h2, hz.1⟩⟩
      · exact .inl ⟨hz.2, hzS⟩
    exact h3.trans ((add_le_add h1.le hn.le).trans (ENNReal.add_halves η).le)
  have h2 := ae_of_ae_map (measurable_limitJointAt p F L hp c).aemeasurable (measure_eq_zero_iff_ae_notMem.1 hnull)
  filter_upwards [h2] with z hz
  simpa only [mem_iInter, mem_compl_iff, not_forall, not_not] using hz

end CriticalFK.P1785
