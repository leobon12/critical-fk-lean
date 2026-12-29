import CriticalFK.P1862Defs
import CriticalFK.P231Disk
import CriticalFK.P227PoolOrdinary

/-! P1862: fresh marks are ordinary and readable (`S10.OrdinaryMarks`, `S10.ReadableMarks`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open S04 S11
open S10 (MarkSample)

/-- Sampled source and target, from almost every split. -/
theorem split_marks (h : S04.L4_4_limit) {B : Set S05.MarkedD} (hB : MeasurableSet B) {l : ℝ} (hl : 0 < l)
    (h1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), S05.J 2 (l * t, l * (1 - t)) B = 0) (j : ℕ) :
    ∀ᵐ D ∂S04.criticalDisk l, ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ), (((D, e.1), e.2 j) : S05.MarkedD) ∉ B := by
  have hd := P101.disk_good h (Or.inr rfl) hl
  have : IsProbabilityMeasure (diskLaw 2 l) := P101.disk_prob (Or.inr rfl) l
  have h3 : ((volume.restrict (Ioo (0 : ℝ) 1)).bind (prescribedTargetLaw 2 l)) B = 0 := by
    refine P231.bind_null (P231.measurable_prescribed hl) hB ?_
    filter_upwards [h1] with t ht
    have e : S05.J 2 (l * t, l * (1 - t)) = prescribedTargetLaw 2 l t := by
      have h3 : S05.total (l * t, l * (1 - t)) = l := by unfold S05.total; ring
      show prescribedTargetLaw 2 (S05.total (l * t, l * (1 - t))) (l * t / S05.total (l * t, l * (1 - t))) = _
      rw [h3, mul_div_cancel_left₀ _ hl.ne']
    rwa [← e]
  rw [← P91.tonelli (γ := 2) hl hd] at h3
  have h4 := P91.graph_apply (μ := sampledRootLaw 2 l) (P91.lenOf (fun p : RootedState => p.1) measurable_fst) hB
  have h5 := h4.symm.trans h3
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)] at h5
  have h6 : ∀ᵐ D ∂diskLaw 2 l, ∀ᵐ x ∂lengthProbability (D.2.2 : Measure ℂ), lengthProbability (D.2.2 : Measure ℂ) {y | ((D, x), y) ∈ B} = 0 := by
    have hk : Measurable fun p : DiskState => (P91.lenOf id measurable_id p).map (Prod.mk p) := P91.measurable_graph _
    have h7 := Measure.ae_ae_of_ae_bind (m := diskLaw 2 l) hk.aemeasurable h5
    exact h7.mono fun D hD => ae_of_ae_map measurable_prodMk_left.aemeasurable hD
  filter_upwards [h6, hd] with D h8 h9
  have hpos : 0 < (D.2.2 : Measure ℂ) univ := by rw [h9.2.1]; exact ENNReal.ofReal_pos.2 hl
  have hs : seedLaw 0 (D.2.2 : Measure ℂ) = lengthProbability (D.2.2 : Measure ℂ) := by
    unfold seedLaw; exact ite_eq_left ⟨hpos, measure_lt_top _ _⟩
  have hB' : MeasurableSet {q : ℂ × ℂ | ((D, q.1), q.2) ∉ B} := ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hB.compl
  have h10 : ∀ᵐ q ∂(seedLaw 0 (D.2.2 : Measure ℂ)).prod (seedLaw 0 (D.2.2 : Measure ℂ)), ((D, q.1), q.2) ∉ B := by
    refine (Measure.ae_prod_iff_ae_ae hB').2 ?_
    rw [hs]
    exact h8.mono fun x hx => measure_eq_zero_iff_ae_notMem.1 hx
  rw [← P231.map_ends _ j] at h10
  exact ae_of_ae_map (P231.measurable_ends j).aemeasurable h10

/-- Null sets of fresh marks. -/
theorem fresh_null {P : Measure MarkSample} {ρ : Measure ℝ} (h : P ≪ (ρ.bind S04.criticalDisk).bind fun d =>
      ((seedLaw 0 (d.2.2 : Measure ℂ)).prod (densePoolLaw 0 (d.2.2 : Measure ℂ))).map fun e => (d,e)) {A : Set MarkSample} (hA : MeasurableSet A)
    (h0 : ∀ᵐ l ∂ρ, ∀ᵐ d ∂S04.criticalDisk l, ∀ᵐ e ∂P227.endpointLaw 0 (d.2.2 : Measure ℂ), (d,e) ∉ A) : ∀ᵐ m ∂P, m ∉ A := by
  have mE : Measurable fun d : DiskState => P227.endpointLaw 0 (d.2.2 : Measure ℂ) :=
    P227.measurable_endpointLaw (0 : ℂ) (measurable_subtype_coe.comp measurable_snd.snd)
  have mG : Measurable fun d : DiskState => (P227.endpointLaw 0 (d.2.2 : Measure ℂ)).map fun e => (d,e) :=
    P231.measurable_pair mE fun d => P227.endpointLaw_prob 0 _
  have mC : Measurable S04.criticalDisk := P101.measurable_diskLaw (Or.inr rfl)
  have mS : MeasurableSet {d : DiskState | P227.endpointLaw 0 (d.2.2 : Measure ℂ) {e | (d,e) ∈ A} = 0} := by
    have : Measurable fun d : DiskState => ((P227.endpointLaw 0 (d.2.2 : Measure ℂ)).map fun e => (d,e)) A := (Measure.measurable_coe hA).comp mG
    have e : (fun d : DiskState => ((P227.endpointLaw 0 (d.2.2 : Measure ℂ)).map fun e => (d,e)) A) =
        fun d => P227.endpointLaw 0 (d.2.2 : Measure ℂ) {e | (d,e) ∈ A} := funext fun d => Measure.map_apply measurable_prodMk_left hA
    rw [e] at this
    exact this (measurableSet_singleton 0)
  refine measure_eq_zero_iff_ae_notMem.1 (h ?_)
  refine P231.bind_null mG hA ?_
  have h1 : ∀ᵐ d ∂ρ.bind S04.criticalDisk, P227.endpointLaw 0 (d.2.2 : Measure ℂ) {e | (d,e) ∈ A} = 0 := by
    refine P231.bind_null mC mS.compl (h0.mono fun l hl => ?_)
    exact ae_iff.1 (hl.mono fun d hd => measure_eq_zero_iff_ae_notMem.2 hd)
  filter_upwards [h1] with d hd
  exact (Measure.map_apply measurable_prodMk_left hA).trans hd

/-- Ordinary ends, tested by countably many sets. -/
def plain : Set MarkSample := {m | ‖m.2.1‖ = 1 ∧ (∀ i j, i ≠ j → m.2.2 i ≠ m.2.2 j) ∧ (∀ n, ‖m.2.2 n‖ = 1) ∧ (∀ n, m.2.2 n ≠ m.2.1) ∧
  ∀ O ∈ TopologicalSpace.countableBasis ℂ, (O ∩ boundaryCircle).Nonempty → ∃ n, m.2.2 n ∈ O}

theorem plain_measurable : MeasurableSet plain := by
  have hx : Measurable fun m : MarkSample => m.2.1 := measurable_snd.fst
  have hy : ∀ n, Measurable fun m : MarkSample => m.2.2 n := fun n => (measurable_pi_apply n).comp measurable_snd.snd
  refine (measurableSet_eq_fun hx.norm measurable_const).inter (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · change MeasurableSet {m : MarkSample | ∀ i j, i ≠ j → m.2.2 i ≠ m.2.2 j}
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ => (measurableSet_eq_fun (hy i) (hy j)).compl
  · change MeasurableSet {m : MarkSample | ∀ n, ‖m.2.2 n‖ = 1}
    simp only [ofPred_forall]
    exact .iInter fun n => measurableSet_eq_fun (hy n).norm measurable_const
  · change MeasurableSet {m : MarkSample | ∀ n, m.2.2 n ≠ m.2.1}
    simp only [ofPred_forall]
    exact .iInter fun n => (measurableSet_eq_fun (hy n) hx).compl
  · change MeasurableSet {m : MarkSample | ∀ O ∈ TopologicalSpace.countableBasis ℂ, (O ∩ boundaryCircle).Nonempty → ∃ n, m.2.2 n ∈ O}
    have e : {m : MarkSample | ∀ O ∈ TopologicalSpace.countableBasis ℂ, (O ∩ boundaryCircle).Nonempty → ∃ n, m.2.2 n ∈ O} =
        ⋂ O ∈ TopologicalSpace.countableBasis ℂ, {m | (O ∩ boundaryCircle).Nonempty → ∃ n, m.2.2 n ∈ O} := by
      ext m; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine .biInter (TopologicalSpace.countable_countableBasis ℂ) fun O hO => ?_
    by_cases hc : (O ∩ boundaryCircle).Nonempty
    · have e2 : {m : MarkSample | (O ∩ boundaryCircle).Nonempty → ∃ n, m.2.2 n ∈ O} = ⋃ n, {m | m.2.2 n ∈ O} := by
        ext m; simp only [mem_ofPred_eq, mem_iUnion]; exact ⟨fun h => h hc, fun h _ => h⟩
      rw [e2]
      exact .iUnion fun n => hy n (TopologicalSpace.isOpen_of_mem_countableBasis hO).measurableSet
    · convert MeasurableSet.univ
      ext m; exact ⟨fun _ => trivial, fun _ h => absurd h hc⟩

theorem plain_ordinary {m : MarkSample} (h : m ∈ plain) : S10.OrdinaryTargets dWin (pt m.2.1) fun n => pt (m.2.2 n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine P227.ordinary_of_good (e := m.2) ⟨h1, fun i j he => ?_, fun n => ⟨h3 n, h4 n⟩⟩ fun O hO ⟨z, hz, hz'⟩ => ?_
  · by_contra hij; exact h2 i j hij he
  · obtain ⟨O', hO', hz1, hz2⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz hO
    obtain ⟨n, hn⟩ := h5 O' hO' ⟨z, hz1, hz'⟩
    exact ⟨n, hz2 hn⟩

theorem ordinary (hL : CriticalFK.S04.L4_4_limit) {P : Measure MarkSample} (hP : FreshMarks P) : S10.OrdinaryMarks P := by
  obtain ⟨p, ρ, -, hρ, h⟩ := hP
  refine ⟨p, ?_⟩
  have := fresh_null h plain_measurable.compl (hρ.mono fun l hl => (P101.disk_good hL (Or.inr rfl) hl).mono fun d hd =>
    (P227.endpoint_good hl hd).mono fun e he => not_not.2 ⟨he.1.1, fun i j hij he' => hij (he.1.2.1 he'), fun n => (he.1.2.2 n).1, fun n => (he.1.2.2 n).2,
      fun O hO hc => he.2 O (TopologicalSpace.isOpen_of_mem_countableBasis hO) hc⟩)
  exact this.mono fun m hm => plain_ordinary (not_not.1 hm)

theorem readable (hL : CriticalFK.S04.L4_4_limit) {P : Measure MarkSample} (hP : FreshMarks P) : S10.ReadableMarks P := by
  obtain ⟨p, ρ, pρ, hρ, h⟩ := hP
  intro j R hR
  -- the law of the two side lengths
  have pu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, p.1 * (1 - p.2))
  have hf : Measurable f := (measurable_fst.mul measurable_snd).prodMk (measurable_fst.mul (measurable_const.sub measurable_snd))
  set ζ := (ρ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map f with hζ
  have pz : IsProbabilityMeasure ζ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hq : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  have hz : ∀ᵐ z ∂ζ, z ∈ F04.positiveQuadrant := by
    refine (ae_map_iff hf.aemeasurable hq).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with x a b
    exact ⟨mul_pos a b.1, mul_pos a (sub_pos.2 b.2)⟩
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hR ζ pz hz))
  have mJ : Measurable (S05.J 2) := P101.measurable_J (Or.inr rfl)
  have mJB : Measurable fun z => S05.J 2 z B := (Measure.measurable_coe hB2).comp mJ
  have h1 : ∀ᵐ l ∂ρ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), S05.J 2 (l * t, l * (1 - t)) B = 0 := by
    rw [Measure.bind_apply hB2 mJ.aemeasurable, lintegral_eq_zero_iff mJB] at hB3
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hf.aemeasurable hB3)
  have hA : MeasurableSet {m : MarkSample | (((m.1, m.2.1), m.2.2 j) : S05.MarkedD) ∈ B} :=
    ((measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd)) hB2
  have := fresh_null h hA (by
    filter_upwards [h1, hρ] with l a b
    exact split_marks hL hB2 b a j)
  exact this.mono fun m hm => by_contra fun hn => hm (hB1 hn)

end CriticalFK.P1862
#print axioms CriticalFK.P1862.ordinary
#print axioms CriticalFK.P1862.readable
