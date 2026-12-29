import CriticalFK.P1291Assembly
import CriticalFK.P1291Firm
import CriticalFK.P1295Limit
import CriticalFK.P1115

/-! P1291: firmness of the finite entries at almost every stable chart gives the positivity of the
limit continuation. The finite chart measures have asymptotically no mass off the stable event. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1291
open I01 P559

variable {Ω : Type} [MeasurableSpace Ω]

theorem stable_measurable (p : PrimaryData Ω) (hm : ∀ j, Measurable (p.finite j))
    (c : FiniteChartCode) (bound : ℕ) : MeasurableSet (stableChartEvent p c bound) := by
  have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
    ext z; simp [stableChartEvent, eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (hm j)

/-- Sets which leave the lower limit set without mass, when the masses converge to its mass. -/
theorem off_stable {X : Type*} [MeasurableSpace X] {ν : Measure X} {E : ℕ → Set X}
    (hE : ∀ j, MeasurableSet (E j)) {S : Set X} (hS : MeasurableSet S)
    (hS' : ∀ x ∈ S, ∀ᶠ j in atTop, x ∈ E j) (hfin : ν S ≠ ⊤)
    (h : Tendsto (fun j => ν (E j)) atTop (𝓝 (ν S))) :
    Tendsto (fun j => ν (E j \ S)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ν (S ∩ E j)) atTop (𝓝 (ν S)) := by
    have : IsFiniteMeasure (ν.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    have h2 := tendsto_measure_of_ae_tendsto_indicator (μ := ν.restrict S) (L := atTop) (A := univ)
      (As := E) MeasurableSet.univ hE MeasurableSet.univ (measure_ne_top _ _)
      (Eventually.of_forall fun j => subset_univ _)
      ((ae_restrict_mem hS).mono fun x hx => (hS' x hx).mono fun j hj => by simp [hj])
    rw [Measure.restrict_apply_univ] at h2
    refine h2.congr fun j => ?_
    rw [Measure.restrict_apply (hE j), inter_comm]
  have h3 := ENNReal.Tendsto.sub h h1 (.inl hfin)
  rw [tsub_self] at h3
  refine h3.congr' ?_
  filter_upwards [h.eventually_lt_const hfin.lt_top] with j hj
  have h4 : ν (S ∩ E j) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have h5 : E j \ S = E j \ (S ∩ E j) := by ext x; simp
  rw [h5, measure_sdiff inter_subset_right (hS.inter (hE j)).nullMeasurableSet h4]

variable (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)

/-- Route and lifetime of the actual continuation. -/
def route (x : BlockJoint c) : S12.SidePath × ℝ≥0∞ :=
  (rootPath (actualTree c b i x), rootDuration (actualTree c b i x))

/-- **Firm finite entries**: at almost every stable chart, from some size on. -/
def FirmEntries (p : PrimaryData Ω) (F : LocalReaders) : Prop :=
  ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, ∀ ε : ℝ≥0, 0 < ε → ∃ δ > 0, ∀ᶠ j in atTop,
    ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 = false →
      Firm ε δ (route c b i (finiteJointAt p F c j z))

def Loose (ε : ℝ≥0) (δ : ℝ) : Set (BlockJoint c) :=
  {x | (x.2.2.2.1 (some b) i).1 = false} ∩ {x | ¬ Firm ε δ (route c b i x)}

theorem isOpen_loose (ε : ℝ≥0) (δ : ℝ) : IsOpen (Loose c b i ε δ) := by
  refine IsOpen.inter ?_ ?_
  · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    exact (isOpen_discrete {false}).preimage h
  · exact ((isClosed_firm ε δ).preimage
      ((continuous_rootPath.comp (continuous_actualTree c b i)).prodMk
        (continuous_rootDuration.comp (continuous_actualTree c b i)))).isOpen_compl

theorem loose_null {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j))
    (hf : FirmEntries c b i p F) (bound : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    limitChartJoint p L c bound (⋂ n : ℕ, Loose c b i ε (1 / ((n : ℝ) + 1))) = 0 := by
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
  let Bad : ℕ → ℕ → Set (Ω × MosaicMarks) := fun n j =>
    finiteJointAt p F c j ⁻¹' Loose c b i ε (1 / ((n : ℝ) + 1))
  have hBad : ∀ n j, MeasurableSet (Bad n j) := fun n j => hm j (isOpen_loose c b i ε _).measurableSet
  let A : ℕ → Set (Ω × MosaicMarks) := fun n => S ∩ ⋃ j ≥ n, Bad n j
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    hS.inter (.iUnion fun j => .iUnion fun _ => hBad n j)
  have hdec : Antitone A := by
    rintro n m hnm z ⟨h1, h2⟩
    obtain ⟨j, hj, h2⟩ := mem_iUnion₂.1 h2
    refine ⟨h1, mem_iUnion₂.2 ⟨j, hnm.trans hj, h2.1, fun h => h2.2 (h.mono ?_)⟩⟩
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hzero : ν (⋂ n, A n) = 0 := by
    have h := (ae_restrict_iff' hS).1 (hf bound)
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
    intro hgood
    have hz := mem_iInter.1 hz
    obtain ⟨δ, hδ, hev⟩ := hgood (hz 0).1 ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hδ
    obtain ⟨j, hj, hb⟩ := mem_iUnion₂.1 (hz (max N n0)).2
    refine hb.2 ((hN j ((le_max_left _ _).trans hj) hb.1).mono ?_)
    refine (one_div_le_one_div_of_le (by positivity) ?_).trans hn0.le
    have : (n0 : ℝ) ≤ (max N n0 : ℕ) := by exact_mod_cast le_max_right _ _
    linarith
  have hlim : Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) hdec
      ⟨0, ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) zero_le
  rw [zero_add]
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact le_top
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hη2).exists
  refine (measure_mono (iInter_subset _ n)).trans
    (P1295.joint_open_le hp hm bound (isOpen_loose c b i ε _) hηt ?_)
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

/-- **Positivity of the limit continuation** from firm finite entries. -/
theorem positivity_of {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j))
    (hf : FirmEntries c b i p F) : Positivity c b i p L := by
  refine (ae_allCharts p c _).2 fun bound => ?_
  have h1 : ∀ᵐ x ∂limitChartJoint p L c bound, ∀ N : ℕ,
      x ∉ ⋂ n : ℕ, Loose c b i (1 / ((N : ℝ≥0) + 1)) (1 / ((n : ℝ) + 1)) :=
    ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1
      (loose_null c b i hp hm hf bound (by positivity))
  have h2 := ae_of_ae_map (measurable_limitJointAt p F L hp c).aemeasurable h1
  filter_upwards [h2] with z hz hmode t ht
  obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hu : (t : ℝ) < u := by exact_mod_cast hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u - t by linarith)
  have hx := hz N
  simp only [mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  have hfirm : Firm (1 / ((N : ℝ≥0) + 1)) (1 / ((n : ℝ) + 1)) (route c b i (limitJointAt p L c z)) := by
    by_contra h
    exact hn ⟨hmode, h⟩
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun q hq k => hfirm q ?_ k⟩
  refine lt_of_le_of_lt ?_ hu'
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have : (q : ℝ) ≤ t := by exact_mod_cast hq
  linarith

end CriticalFK.P1291
