import CriticalFK.P114Marks
import CriticalFK.P114Creep
import CriticalFK.P114Untouched
import CriticalFK.P100Good
import CriticalFK.P104Test
import CriticalFK.P104Cont

/-! P114: **the field of the state is good** at every fixed time and at every stopping time which is a cut (from P4.6 and
L4.7): it lies in an invariant Borel set of good fields. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open scoped NNReal ENNReal
namespace CriticalFK.P114
open CriticalFK.S05
open IGBlueprint (HField)
open P100 (read_unit unit_read)
open MoT.Anc6 (ofStrip)
open S04 (DiskAut autMap uncayley)

variable {γ : ℝ} {A : Set HField}

open scoped Classical in
/-- The test: is the field of the disk good? -/
def fld (γ : ℝ) (A : Set HField) (d : MarkedD) : ℝ≥0∞ := if ofStrip γ d.1.1.1 ∈ A then 1 else 0

theorem fld_le (d : MarkedD) : fld γ A d ≤ 1 := by unfold fld; split_ifs <;> simp

theorem fld_one {d : MarkedD} (h : ofStrip γ d.1.1.1 ∈ A) : fld γ A d = 1 := by unfold fld; rw [if_pos h]

theorem fld_mem {d : MarkedD} (h : fld γ A d ≠ 0) : ofStrip γ d.1.1.1 ∈ A := by
  by_contra k; exact h (by unfold fld; rw [if_neg k])

theorem fld_meas (hB : P100.Nice γ A) : Measurable (fld γ A) := by
  classical
  have m1 : Measurable fun d : MarkedD => d.1.1.1 := measurable_fst.fst.fst
  have m2 : Measurable fun d : MarkedD => ofStrip γ d.1.1.1 := (measurable_chg γ S06P9.conf_log).comp m1
  exact Measurable.ite (m2 hB.meas) measurable_const measurable_const

theorem fld_mark (hB : P100.Nice γ A) : MarkInvariant γ (fld γ A) := by
  intro d d' f _ _ hf hc hs _ _
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have h1 := (P104.surf_field hs).1
  have h2 : ofStrip γ d'.1.1.1 = P88.moved γ g (ofStrip γ d.1.1.1) := by
    rw [read_unit γ d'.1.1, h1, unit_read γ d.1.1, ← P88.moved_eq]
    congr 1
    exact S03S2.chg_congr' γ (fun z hz => hg (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
  have h3 : ofStrip γ d'.1.1.1 ∈ A ↔ ofStrip γ d.1.1.1 ∈ A := by
    rw [h2]
    refine ⟨fun k => ?_, hB.inv g _⟩
    have := hB.inv (P88.autI g) _ k
    rwa [P104.moved_one] at this
  by_cases k : ofStrip γ d.1.1.1 ∈ A
  · rw [fld_one k, fld_one (h3.2 k)]
  · unfold fld; rw [if_neg k, if_neg fun h => k (h3.1 h)]

theorem fld_J (hγ : Subcritical γ) (hB : P100.Nice γ A) {z : Split} (hz : z ∈ positiveSplits) : ∫⁻ d, fld γ A d ∂J γ z = 1 := by
  have := J_prob hγ hz
  rw [lintegral_congr_ae ((P104.parent_ae (P107.sub4 hγ) hB.meas hB.full hz).mono fun d hd => fld_one hd.mem), lintegral_one, measure_univ]

theorem post_read {e : E} {t : ℝ≥0} (h : postValue e t (fld γ A) ≠ 0) :
    ∃ b, e.remaining t = some b ∧ ofStrip γ b.disk.1.1 ∈ A := by
  unfold postValue at h
  split at h
  · exact absurd rfl h
  · rename_i b hb; exact ⟨b, hb, fld_mem h⟩

theorem post_le (e : E) (t : ℝ≥0) : postValue e t (fld γ A) ≤ 1 := by
  unfold postValue; split
  · exact zero_le
  · exact fld_le _

theorem meas_splits : MeasurableSet positiveSplits :=
  MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst) (measurableSet_lt measurable_const measurable_snd)

/-- **Fixed times.** -/
theorem post_det (h : P4_6) (hγ : Subcritical γ) (hB : P100.Nice γ A) (t : ℝ≥0) :
    ∀ᵐ z ∂volume.restrict positiveSplits, IsProbabilityMeasure (pinchExplorationLaw γ z) →
      (∀ᵐ e ∂pinchExplorationLaw γ z, ¬ Survives e t → e.lengths.val t = 0) →
      ∀ᵐ e ∂pinchExplorationLaw γ z, e.lengths.val t ∈ positiveSplits →
        ∃ b, e.remaining t = some b ∧ ofStrip γ b.disk.1.1 ∈ A := by
  filter_upwards [h.1 γ hγ t] with z hz hP hdead
  set P := pinchExplorationLaw γ z with hPdef
  let K : Set E := {e | e.lengths.val t ∈ positiveSplits}
  have hK : MeasurableSet[lengthPast t] K := by
    refine ⟨{w | w t ∈ positiveSplits}, (measurable_pi_apply t) meas_splits, ?_⟩
    ext e; simp [K, stoppedPath]
  have hKm : MeasurableSet K := by
    have : K = (fun e : E => e.lengths) ⁻¹' {w | w.val t ∈ positiveSplits} := rfl
    rw [this]
    exact measurable_lengths (((measurable_pi_apply t).comp measurable_subtype_coe) meas_splits)
  have key := hz 0 (fun _ => Fin.elim0) (by let _ := lengthPast (D := S05.D) t; exact Measurable.of_eval fun i => i.elim0)
    (fun _ => Function.injective_of_subsingleton _) (fld γ A) (fld_meas hB) (fld_mark hB) fld_le Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) K hK (by
      filter_upwards [hdead] with e he heK
      refine ⟨?_, fun i => i.elim0⟩
      by_contra hno
      have h1 : e.lengths.val t ∈ positiveSplits := heK
      rw [he hno] at h1; exact lt_irrefl _ h1.1)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at key
  have hr : (∫⁻ e in K, (∫⁻ d, fld γ A d ∂J γ (e.lengths.val t)) ∂P) = ∫⁻ _ in K, 1 ∂P :=
    setLIntegral_congr_fun hKm fun e he => fld_J hγ hB he
  have hone := ae_eq_of_ae_le_of_lintegral_le (μ := P.restrict K) (ae_of_all _ fun e => post_le (γ := γ) (A := A) e t) (by
    rw [key, hr, lintegral_one]; exact measure_ne_top _ _) aemeasurable_const (by rw [key, hr])
  filter_upwards [(ae_restrict_iff' hKm).1 hone] with e he h1
  exact post_read (by rw [he h1]; exact one_ne_zero)

/-- **Stopping times which are cuts.** -/
theorem post_jump (h : L4_7) (hγ : Subcritical γ) (hB : P100.Nice γ A) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ T : E → ℝ≥0,
      AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2) ((J γ z).prod (branchLaw (kappa γ))) →
      IsProbabilityMeasure (pinchExplorationLaw γ z) →
      (∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ t, ¬ Survives (pinchRun γ p.1 p.2) t →
        (pinchRun γ p.1 p.2).lengths.val t = 0) →
      JumpStop (pinchExplorationLaw γ z) T →
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), let e := pinchRun γ p.1 p.2
        e.lengths.val (T e) ∈ positiveSplits → ∃ b, e.remaining (T e) = some b ∧ ofStrip γ b.disk.1.1 ∈ A := by
  filter_upwards [h.1 γ hγ] with z hz T hX hP hdead hT
  obtain ⟨⟨T0, hT0, hTe⟩, hstop, hsel⟩ := hT
  set P := pinchExplorationLaw γ z with hPdef
  set μ := (J γ z).prod (branchLaw (kappa γ)) with hμ
  set X : MarkedD × Geometry → E := fun p => pinchRun γ p.1 p.2 with hXdef
  have hμP : IsProbabilityMeasure μ := by
    have h1 : P = μ.map X := rfl
    refine ⟨?_⟩
    have h2 : P univ = 1 := measure_univ
    rwa [h1, Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ] at h2
  let K : Set E := {e | e.lengths.val (T e) ∈ positiveSplits}
  have hBm : MeasurableSet {q : Split × Split | q.1 ∈ positiveSplits} := meas_splits.preimage measurable_fst
  have hK : MeasurableSet[completedStopPast P T] K := by
    have h1 := stopped_event P (T := T0) hT0 hBm
    have e : K = {e : E | (e.lengths.val (T0 e.lengths), pre e.lengths (T0 e.lengths)) ∈
        {q : Split × Split | q.1 ∈ positiveSplits}} := by
      ext e; simp only [K, hTe]; rfl
    rw [e, hTe]; exact h1
  have hKm : MeasurableSet K := by
    have hval : Measurable fun z : LengthPath => z.val (T0 z) := by
      refine measurable_of_tendsto_metrizable (f := fun n (z : LengthPath) => z.val (min (T0 z) n)) (fun n => ?_)
        (tendsto_pi_nhds.2 fun z => ?_)
      · exact (measurable_stopped hT0 n).mono (prefix_le _) le_rfl
      · obtain ⟨N, hN⟩ := exists_nat_ge (T0 z)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [min_eq_left (hN.trans (by exact_mod_cast hn))]
    have e : K = {e : E | e.lengths.val (T0 e.lengths) ∈ positiveSplits} := by ext e; simp only [K, hTe]
    rw [e]; exact (hval.comp measurable_lengths) meas_splits
  have key := hz T hstop hsel 0 (fun _ => Fin.elim0) (by let _ := completedStopPast P T; exact Measurable.of_eval fun i => i.elim0)
    (fun _ => Function.injective_of_subsingleton _) (fld γ A) (fld_meas hB) (fld_mark hB) fld_le Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) K hK (by
      filter_upwards [hdead] with p hp hpK
      refine ⟨?_, fun i => i.elim0⟩
      by_contra hno
      have h1 : (X p).lengths.val (T (X p)) ∈ positiveSplits := hpK
      rw [hp _ hno] at h1; exact lt_irrefl _ h1.1)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at key
  have hXK : NullMeasurableSet (X ⁻¹' K) μ := hX.nullMeasurableSet_preimage hKm
  have hr : (∫⁻ p in X ⁻¹' K, (∫⁻ d, fld γ A d ∂J γ ((X p).lengths.val (T (X p)))) ∂μ) = ∫⁻ _ in X ⁻¹' K, 1 ∂μ :=
    lintegral_congr_ae ((ae_restrict_iff'₀ hXK).2 (ae_of_all _ fun p hp => fld_J hγ hB hp))
  have hone := ae_eq_of_ae_le_of_lintegral_le (μ := μ.restrict (X ⁻¹' K))
    (ae_of_all _ fun p => post_le (γ := γ) (A := A) (X p) (T (X p))) (by
    rw [key, hr, lintegral_one]; exact measure_ne_top _ _) aemeasurable_const (by rw [key, hr])
  filter_upwards [(ae_restrict_iff'₀ hXK).1 hone] with p hp
  intro e h1
  exact post_read (by rw [hp h1]; exact one_ne_zero)

end CriticalFK.P114
