import CriticalFK.P102Construction
import CriticalFK.P101List
import CriticalFK.P114Thresholds
import MoT.S08LA

/-! P114: the two lengths never jump at the same time (independence of the two Poisson
families of the stable pair; `U4_4_stable` carries it to the exploration). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

/-- The paths with a common jump of the two sides at a time in `(0, t]`. -/
def common (t : ℝ≥0) : Set LengthPath :=
  {z | ∃ u ∈ Ioc 0 t, ∀ i, sideValue (jump z u) i ≠ 0}

theorem measurable_nth {α : Type} [MeasurableSpace α] (j : ℕ) : Measurable fun l : List α => l[j]? :=
  (measurable_pi_apply j).comp (comap_measurable fun (l : List α) (i : ℕ) => l[i]?)

theorem measurableSet_common (t : ℝ≥0) : MeasurableSet[prefixSigma t] (common t) := by
  let F : Set (Option (ℝ≥0 × Bool) × Option (ℝ≥0 × Bool)) :=
    {q | q.1.elim 0 Prod.fst = q.2.elim 0 Prod.fst} ∩
      ({q | q.1.elim true Prod.snd = false} ∩ {q | q.2.elim false Prod.snd = true})
  have hF : MeasurableSet F :=
    (measurableSet_eq_fun ((MoT.S06P1.measurable_elim 0 measurable_fst).comp measurable_fst)
      ((MoT.S06P1.measurable_elim 0 measurable_fst).comp measurable_snd)).inter
      ((((MoT.S06P1.measurable_elim true measurable_snd).comp measurable_fst)
        (measurableSet_singleton false)).inter
        (((MoT.S06P1.measurable_elim false measurable_snd).comp measurable_snd)
          (measurableSet_singleton true)))
  have e : common t = ⋃ n : ℕ, ⋃ j : ℕ, ⋃ k : ℕ,
      (fun z : LengthPath => thresholdList z t (1 / ((n : ℝ) + 1))) ⁻¹' {l | (l[j]?, l[k]?) ∈ F} := by
    ext z
    simp only [common, mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (abs_pos.2 (h false)) (abs_pos.2 (h true)))
      have hm : ∀ i, (u, i) ∈ thresholdList z t (1 / ((n : ℝ) + 1)) := fun i =>
        (P101.mem_list z t Nat.one_div_pos_of_nat (u, i)).2 ⟨hu, by
          cases i
          · exact hn.trans_le (min_le_left _ _)
          · exact hn.trans_le (min_le_right _ _)⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hm false)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hm true)
      exact ⟨n, j, k, by rw [hj, hk]; exact ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨n, j, k, h1, h2, h3⟩
      simp only [mem_ofPred_eq] at h1 h2 h3
      rcases hj : (thresholdList z t (1 / ((n : ℝ) + 1)))[j]? with _ | ⟨u, i⟩
      · rw [hj] at h2; exact absurd h2 (by simp)
      rcases hk : (thresholdList z t (1 / ((n : ℝ) + 1)))[k]? with _ | ⟨v, i'⟩
      · rw [hk] at h3; exact absurd h3 (by simp)
      rw [hj, hk] at h1; rw [hj] at h2; rw [hk] at h3
      simp only [Option.elim_some] at h1 h2 h3
      subst h1 h2 h3
      have a1 := (P101.mem_list z t Nat.one_div_pos_of_nat _).1 (List.mem_of_getElem? hj)
      have a2 := (P101.mem_list z t Nat.one_div_pos_of_nat _).1 (List.mem_of_getElem? hk)
      refine ⟨u, a1.1, fun i => ?_⟩
      cases i
      · exact abs_pos.1 (Nat.one_div_pos_of_nat.trans a1.2)
      · exact abs_pos.1 (Nat.one_div_pos_of_nat.trans a2.2)
  rw [e]
  have hl := fun n : ℕ => P101.measurable_list (M := t) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let _ : MeasurableSpace LengthPath := prefixSigma t
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    hl n (((measurable_nth j).prodMk (measurable_nth k)) hF)

/-! ## The stable pair -/

theorem prob_stableJumps (γ : ℝ) : IsProbabilityMeasure (stableJumpsLaw γ) := by
  unfold stableJumpsLaw; infer_instance

/-- A coordinate is continuous at every time which is not the time of a point of its list. -/
theorem coordinate_continuousAt {γ : ℝ} {j : RawJumps} (h : P102.Regular γ j) {u : ℝ≥0}
    (hu : ∀ k a, j k = some a → a.1 ≠ u) : ContinuousAt (stableCoordinate γ j) u := by
  obtain ⟨T, hT⟩ := exists_nat_gt (u : ℝ)
  have hnear : ∀ᶠ t : ℝ≥0 in 𝓝 u, (t : ℝ) < T :=
    (NNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds hT)
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun V hV => ?_
  obtain ⟨ε, hε, hV'⟩ := Metric.mem_uniformity_dist.1 hV
  obtain ⟨n, hn⟩ := (h.unif T ε hε).exists
  refine ⟨_, hnear, P102.approx γ j n, ?_, fun t ht => hV' (by rw [dist_comm]; exact hn t (le_of_lt ht))⟩
  have hfin := h.good T n
  have he : (fun t : ℝ≥0 => (∑ k ∈ hfin.toFinset, P102.term j (P102.eps n) t k) -
      (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) / (index γ - 1) *
        (P102.eps n) ^ (1 - index γ))) =ᶠ[𝓝 u] P102.approx γ j n := by
    filter_upwards [hnear] with t ht
    show _ = compensatedSum γ j ((1 / 2 : ℝ) ^ n) t
    rw [P102.compensatedSum_eq, P102.tsum_term h.good T n ht.le]
  refine ContinuousAt.congr (ContinuousAt.sub ?_ ?_) he
  · refine tendsto_finsetSum _ fun k _ => ?_
    unfold P102.term
    rcases hk : j k with _ | a
    · exact tendsto_const_nhds
    · have hne := hu k a hk
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hne with h1 | h1
      · filter_upwards [(NNReal.continuous_coe.tendsto u).eventually (lt_mem_nhds h1)] with t ht
        simp only [Option.elim_some, le_of_lt h1, le_of_lt ht, true_and]
      · filter_upwards [(NNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds h1)] with t ht
        simp only [Option.elim_some, not_le.2 h1, not_le.2 ht, false_and]
  · exact (NNReal.continuous_coe.mul continuous_const).continuousAt

theorem ae_no_common_time (γ : ℝ) : ∀ᵐ j ∂(stableJumpsLaw γ).prod (stableJumpsLaw γ),
    ∀ k l a b, j.1 k = some a → j.2 l = some b → a.1 ≠ b.1 := by
  have hP := prob_stableJumps γ
  have hset : MeasurableSet {j : RawJumps × RawJumps |
      ∀ k l a b, j.1 k = some a → j.2 l = some b → a.1 ≠ b.1} := by
    have e : {j : RawJumps × RawJumps | ∀ k l a b, j.1 k = some a → j.2 l = some b → a.1 ≠ b.1} =
        ⋂ k : ℕ, ⋂ l : ℕ, ({j | (j.1 k).elim false (fun _ => true) = true} ∩
          ({j | (j.2 l).elim false (fun _ => true) = true} ∩
          {j | (j.1 k).elim 0 Prod.fst = (j.2 l).elim 0 Prod.fst}))ᶜ := by
      ext j
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
      refine forall_congr' fun k => forall_congr' fun l => ?_
      rcases j.1 k with _ | a <;> rcases j.2 l with _ | b <;> simp
    rw [e]
    have hs : Measurable fun o : Option (ℝ × ℝ) => o.elim false (fun _ => true) :=
      MoT.S06P1.measurable_elim false measurable_const
    have ht : Measurable fun o : Option (ℝ × ℝ) => o.elim (0 : ℝ) Prod.fst :=
      MoT.S06P1.measurable_elim 0 measurable_fst
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => MeasurableSet.compl ?_
    exact ((hs.comp ((measurable_pi_apply k).comp measurable_fst)) (measurableSet_singleton _)).inter
      (((hs.comp ((measurable_pi_apply l).comp measurable_snd)) (measurableSet_singleton _)).inter
        (measurableSet_eq_fun (ht.comp ((measurable_pi_apply k).comp measurable_fst))
          (ht.comp ((measurable_pi_apply l).comp measurable_snd))))
  refine (Measure.ae_prod_iff_ae_ae hset).2 (ae_of_all _ fun j => ?_)
  have hC : (range fun k => (j k).elim (0 : ℝ) Prod.fst).Countable := countable_range _
  have h1 : ∀ᵐ x ∂((volume.restrict (Ioi (0 : ℝ))).prod (signedLevyMeasure γ)),
      x.1 ∉ range fun k => (j k).elim (0 : ℝ) Prod.fst :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_of_ae (hC.ae_notMem volume))
  filter_upwards [MoT.S08L.ae_poissonSeq h1] with j' hj' k l a b ha hb hab
  exact hj' l b hb ⟨k, by simp only [ha, Option.elim_some, hab]⟩

theorem stable_no_common {γ : ℝ} (hγ : Subcritical γ) (t : ℝ≥0) :
    stableLaw γ (common t) = 0 := by
  have hP := prob_stableJumps γ
  have hm := (P102.StableConstruction_of γ hγ).1
  have h1 : ∀ᵐ w ∂stableLaw γ, w ∉ common t := by
    refine (ae_map_iff hm (prefix_le t _ (measurableSet_common t)).compl).2 ?_
    filter_upwards [ae_no_common_time γ, Measure.quasiMeasurePreserving_fst.ae (P102.ae_regular hγ),
      Measure.quasiMeasurePreserving_snd.ae (P102.ae_regular hγ)] with j hj h1 h2
    rintro ⟨u, hu, h⟩
    have hval := P102.stablePair_val h1 h2
    have key : ∀ i, ContinuousAt (fun s => sideValue ((stablePair γ j).val s) i) u →
        sideValue (jump (stablePair γ j) u) i = 0 := fun i hc => by
      have hne := P101.lt_neBot hu.1
      have hcont : Continuous fun x : Split => sideValue x i := by
        cases i
        · exact continuous_fst
        · exact continuous_snd
      have h3 := (hcont.tendsto _).comp (P101.tendsto_pre (stablePair γ j) u)
      have h4 := tendsto_nhds_unique h3 (hc.tendsto.mono_left nhdsWithin_le_nhds)
      unfold jump
      rw [P101.side_sub, h4, sub_self]
    by_cases hx : ∃ k a, j.1 k = some a ∧ a.1 = u
    · obtain ⟨k, a, ha, hau⟩ := hx
      refine h true (key true ?_)
      rw [hval]
      exact coordinate_continuousAt h2 fun l b hb hbu => hj k l a b ha hb (hau.trans hbu.symm)
    · refine h false (key false ?_)
      rw [hval]
      exact coordinate_continuousAt h1 fun k a ha hau => hx ⟨k, a, ha, hau⟩
  exact measure_eq_zero_iff_ae_notMem.2 h1

/-! ## The exploration -/

def shift (z : Split) (w : LengthPath) : LengthPath :=
  ⟨fun s => z + w.val s, by
    exact w.2.continuous_comp (continuous_const.add continuous_id)⟩

theorem shift_jump (z : Split) (w : LengthPath) {u : ℝ≥0} (hu : 0 < u) :
    jump (shift z w) u = jump w u := by
  have hne := P101.lt_neBot hu
  have h1 : Tendsto (fun s => z + w.val s) (𝓝[<] u) (𝓝 (z + pre w u)) :=
    (P101.tendsto_pre w u).const_add z
  have h2 : pre (shift z w) u = z + pre w u :=
    tendsto_nhds_unique (P101.tendsto_pre (shift z w) u) h1
  unfold jump
  rw [h2]
  show z + w.val u - (z + pre w u) = _
  abel

/-- **No common jump before death.** -/
theorem no_common (h : CriticalFK.S05.U4_4_stable) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ e ∂pinchExplorationLaw γ z,
      ∀ t, 0 < t → Survives e t → ∃ i, sideValue (jump e.lengths t) i = 0 := by
  have h1 : ∀ᵐ z ∂volume.restrict positiveSplits, ∀ q : ℚ,
      ((pinchExplorationLaw γ z).restrict {e | Survives e (q : ℝ).toNNReal}).map
        (fun e => stoppedPath e.lengths (q : ℝ).toNNReal) =
          survivingStableLaw γ z (q : ℝ).toNNReal :=
    ae_all_iff.2 fun q => (h γ hγ).2.1 _
  filter_upwards [h1] with z hz
  have h2 : ∀ᵐ e ∂pinchExplorationLaw γ z, ∀ q : ℚ, Survives e (q : ℝ).toNNReal →
      e.lengths ∉ common (q : ℝ).toNNReal := by
    refine ae_all_iff.2 fun q => ?_
    set t := (q : ℝ).toNNReal
    obtain ⟨B, hB, hBe⟩ := measurableSet_common t
    have hms : Measurable fun e : E => stoppedPath e.lengths t :=
      measurable_pi_iff.2 fun s =>
        ((measurable_pi_apply (min s t)).comp measurable_subtype_coe).comp measurable_lengths
    have hg : Measurable fun w : LengthPath => fun s => z + w.val (min s t) :=
      measurable_pi_iff.2 fun s =>
        (measurable_const_add z).comp ((measurable_pi_apply (min s t)).comp measurable_subtype_coe)
    have h3 : survivingStableLaw γ z t B = 0 := by
      unfold survivingStableLaw
      rw [Measure.map_apply hg hB]
      refine withDensity_absolutelyContinuous _ _ (measure_mono_null ?_ (stable_no_common hγ t))
      intro w hw
      have h4 : shift z w ∈ common t := by
        rw [← hBe]
        exact hw
      obtain ⟨u, hu, h5⟩ := h4
      exact ⟨u, hu, fun i => by rw [← shift_jump z w hu.1]; exact h5 i⟩
    rw [← hz q, Measure.map_apply hms hB, Measure.restrict_apply (hms hB)] at h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with e he hs hc
    exact he ⟨by rw [← hBe] at hc; exact hc, hs⟩
  filter_upwards [h2] with e he t ht hs
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hs
  have hle : t ≤ (q : ℝ).toNNReal := by exact_mod_cast hq1.le
  by_contra hno
  push Not at hno
  exact he q hq2 ⟨t, ⟨ht, hle⟩, hno⟩

end CriticalFK.P114
