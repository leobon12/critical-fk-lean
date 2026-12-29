import CriticalFK.P114Regular
import CriticalFK.P114Stopped
import CriticalFK.P114HorizontalMain
import CriticalFK.P91Marking

/-! P114: at a stopping time which is a cut, the post disk and the cut disk have boundary
measures which are length measures of the circle. From L4.7 (stopping factorization).
The post value at a random time is not known to be measurable, so the test is the
indicator of the GOOD event: a lower integral equal to the full mass is enough. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05 CriticalFK.S04

theorem sub_eq {γ : ℝ} (h : S05.Subcritical γ) : S04.Subcritical γ :=
  ⟨by rw [Real.sqrt_lt' h.1]; exact h.2.1, h.2.2⟩

theorem K_good {γ : ℝ} (hγ : S05.Subcritical γ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ d, good d.1.2.2 ∂K γ s = 1 := by
  have hd := P91.diskLaw_good (sub_eq hγ) hs
  have hp := P91.sampled_good hs hd
  have := P91.diskLaw_prob (sub_eq hγ) s
  have := P91.sampled_prob hs hd
  rw [lintegral_congr_ae (hp.mono fun d hd => good_eq (reg_of_length hs hd.1)), lintegral_one, measure_univ]

theorem J_good {γ : ℝ} (hγ : S05.Subcritical γ) {z : Split} (hz : z ∈ positiveSplits) :
    ∫⁻ d, good d.1.1.2.2 ∂J γ z = 1 := by
  have hs : 0 < total z := add_pos hz.1 hz.2
  have h := K_good hγ hs
  have hm : Measurable fun d : S05.D => good d.1.2.2 := measurable_good.comp measurable_fst.snd.snd
  have h1 : K γ (total z) = (J γ z).map Prod.fst := (P91.prescribed_fst _).symm
  rw [h1] at h
  exact (lintegral_map hm measurable_fst).symm.trans h

/-- **The marked disks at a cut are regular.** -/
theorem cut_regular (h : CriticalFK.S05.L4_7) {γ : ℝ} (hγ : S05.Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ T : E → ℝ≥0,
      AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2) ((J γ z).prod (branchLaw (kappa γ))) →
      IsProbabilityMeasure (pinchExplorationLaw γ z) →
      (∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ t, ¬ Survives (pinchRun γ p.1 p.2) t →
        (pinchRun γ p.1 p.2).lengths.val t = 0) →
      JumpStop (pinchExplorationLaw γ z) T → ∀ i : Bool,
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), let e := pinchRun γ p.1 p.2
        e.lengths.val (T e) ∈ positiveSplits → sideValue (jump e.lengths (T e)) i ≠ 0 →
        (∃ b, e.remaining (T e) = some b ∧ Reg b.disk.1.2.2) ∧
        ∃ c, cutAt e (T e) i = some c ∧ Reg c.disk.1.2.2 := by
  filter_upwards [h.1 γ hγ] with z hz T hX hP hdead hT i
  obtain ⟨⟨T0, hT0, hTe⟩, hstop, hsel⟩ := hT
  set P := pinchExplorationLaw γ z with hPdef
  set μ := (J γ z).prod (branchLaw (kappa γ)) with hμ
  set X : MarkedD × Geometry → E := fun p => pinchRun γ p.1 p.2 with hXdef
  have hμP : IsProbabilityMeasure μ := by
    have h1 : P = μ.map X := rfl
    refine ⟨?_⟩
    have h2 : P univ = 1 := measure_univ
    rwa [h1, Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ] at h2
  let A : Set E := {e | e.lengths.val (T e) ∈ positiveSplits ∧ sideValue (jump e.lengths (T e)) i ≠ 0}
  have hms : MeasurableSet positiveSplits :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hBm : MeasurableSet {q : Split × Split | q.1 ∈ positiveSplits ∧ sideValue (q.1 - q.2) i ≠ 0} :=
    (hms.preimage measurable_fst).inter
      (((P101.measurable_side i).comp (measurable_fst.sub measurable_snd)) (measurableSet_singleton 0).compl)
  have hA : MeasurableSet[completedStopPast P T] A := by
    have h1 := stopped_event P (T := T0) hT0 hBm
    have e : A = {e : E | (e.lengths.val (T0 e.lengths), pre e.lengths (T0 e.lengths)) ∈
        {q : Split × Split | q.1 ∈ positiveSplits ∧ sideValue (q.1 - q.2) i ≠ 0}} := by
      ext e; simp only [A, hTe]; rfl
    rw [e, hTe]; exact h1
  have hpick : Measurable[completedStopPast P T] fun e : E => fun _ : Fin 1 => (T e, i) := by
    have h1 : Measurable[completedStopPast P T] T := by
      have := stopped_time P (T := T0) hT0
      rw [hTe]; exact this
    let _ := completedStopPast P T
    exact Measurable.of_eval fun _ => h1.prodMk measurable_const
  have hTm : Measurable T := by
    rw [hTe]
    exact measurable_of_Iic fun t => measurable_lengths (prefix_le t _ (hT0 t))
  have hAm : MeasurableSet A := by
    have hsplit : A = {e : E | (e.lengths.val (T e), pre e.lengths (T e)) ∈
        {q : Split × Split | q.1 ∈ positiveSplits ∧ sideValue (q.1 - q.2) i ≠ 0}} := rfl
    have hval : Measurable fun z : LengthPath => (z.val (T0 z), pre z (T0 z)) := by
      refine measurable_of_tendsto_metrizable
        (f := fun n (z : LengthPath) => (z.val (min (T0 z) n), pre z (min (T0 z) n))) (fun n => ?_)
        (tendsto_pi_nhds.2 fun z => ?_)
      · exact ((measurable_stopped hT0 n).mono (prefix_le _) le_rfl).prodMk
          ((measurable_stopped_pre hT0 n).mono (prefix_le _) le_rfl)
      · obtain ⟨N, hN⟩ := exists_nat_ge (T0 z)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [min_eq_left (hN.trans (by exact_mod_cast hn))]
    rw [hsplit, hTe]
    exact (hval.comp measurable_lengths) hBm
  have hsurv : ∀ᵐ p ∂μ, X p ∈ A → Survives (X p) (T (X p)) := by
    filter_upwards [hdead] with p hp hpA
    by_contra hno
    have h1 := hpA.1
    rw [hp _ hno] at h1
    exact lt_irrefl _ h1.1
  have key := hz T hstop hsel 1 (fun e _ => (T e, i)) hpick
    (fun e => Function.injective_of_subsingleton _)
    (fun d => good d.1.1.2.2) (measurable_good.comp measurable_fst.fst.snd.snd) (good_mark γ)
    (fun d => good_le _) (fun _ d => good d.1.2.2)
    (fun _ => measurable_good.comp measurable_fst.snd.snd) (fun _ => good_root γ)
    (fun _ d => good_le _) A hA (by
      filter_upwards [hsurv] with p hp hpA
      refine ⟨hp hpA, fun _ => ⟨?_, le_rfl, hpA.2⟩⟩
      rcases eq_or_ne (T (X p)) 0 with h0 | h0
      · have := hpA.2
        rw [h0] at this
        exact absurd (jump_at_zero _ i) this
      · exact pos_iff_ne_zero.2 h0)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton] at key
  have hXA : NullMeasurableSet (X ⁻¹' A) μ := hX.nullMeasurableSet_preimage hAm
  have hr : (∫⁻ p in X ⁻¹' A, (∫⁻ d, good d.1.1.2.2 ∂J γ ((X p).lengths.val (T (X p)))) *
      jumpKernel γ (X p) (T (X p), i) (fun d => good d.1.2.2) ∂μ) = ∫⁻ p in X ⁻¹' A, 1 ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_iff'₀ hXA).2 (ae_of_all _ fun p hp => ?_))
    have e1 := J_good hγ hp.1
    have e2 := K_good hγ (abs_pos.2 hp.2)
    show (∫⁻ d, good d.1.1.2.2 ∂J γ ((X p).lengths.val (T (X p)))) *
      (∫⁻ d, good d.1.2.2 ∂K γ |sideValue (jump (X p).lengths (T (X p))) i|) = 1
    rw [e1, e2, one_mul]
  have hle : (fun p => postValue (X p) (T (X p)) (fun d => good d.1.1.2.2) *
      jumpPayload (X p) (T (X p), i) (fun d => good d.1.2.2)) ≤ᵐ[μ.restrict (X ⁻¹' A)] fun _ => 1 := by
    refine ae_of_all _ fun p => ?_
    refine mul_le_one' ?_ ?_
    · unfold postValue; split
      · exact zero_le
      · exact good_le _
    · unfold jumpPayload; split
      · exact zero_le
      · exact good_le _
  have hone := ae_eq_of_ae_le_of_lintegral_le hle (by
    rw [key, hr, lintegral_one]; exact measure_ne_top _ _) aemeasurable_const (by rw [key, hr])
  filter_upwards [(ae_restrict_iff'₀ hXA).1 hone] with p hp e0 h1 h2
  have h3 := hp ⟨h1, h2⟩
  have h4 : postValue (X p) (T (X p)) (fun d => good d.1.1.2.2) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h3; exact zero_ne_one h3
  have h5 : jumpPayload (X p) (T (X p), i) (fun d => good d.1.2.2) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h3; exact zero_ne_one h3
  constructor
  · unfold postValue at h4
    split at h4
    · exact absurd rfl h4
    · rename_i b hb; exact ⟨b, hb, reg_of_good h4⟩
  · unfold jumpPayload at h5
    split at h5
    · exact absurd rfl h5
    · rename_i c hc; exact ⟨c, hc, reg_of_good h5⟩

end CriticalFK.P114
