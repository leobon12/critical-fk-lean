import CriticalFK.P88Cov
import CriticalFK.P88Bulk
import CriticalFK.P91Marking
import CriticalFK.P62SelectorBasic
import CriticalFK.S04Statements4

/-! P88: U4.3-intrinsic-version. The conjunction L4.5 is `S04.L4_5_of`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

variable {γ s : ℝ}

/-! ### The boundary measure of the disk field, on the line -/

theorem measurable_state (γ s : ℝ) : Measurable fun ω => diskState γ (S04.diskField γ s ω) := by
  refine Measurable.comp (g := diskState γ) (f := S04.diskField γ s) ?_ (measurable_diskField γ s)
  by_cases hγ : γ = 2
  · subst hγ
    refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
    · refine P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_compactify).comp ?_)
      have e : S04.stripArea 2 = S04.stripAreaCritical := by funext h; exact ite_eq_left rfl
      rw [e]; exact P62.measurable_criticalChaos _
    · have e : (fun h : StripField => finiteVersion ((stripLength 2 h).map compactify)) =
          fun h => finiteVersion ((halfLength 2 (chg 2 hWin Complex.log h)).map P91.bd) :=
        funext fun h => P91.lengthState_eq 2 h
      rw [e]
      exact P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_bd).comp
        ((measurable_halfLength 2).comp (measurable_chg 2 S06P9.conf_log)))
  · exact P91.measurable_diskState hγ

theorem good_len (hγ : γ ≤ 2) (hs : 0 < s) {k : HField} (H : CircleLength (finiteVersion ((halfLength γ k).map P91.bd)) s) :
    GoodLen γ s k := by
  obtain ⟨-, h2, h3, h4⟩ := H
  have hz : halfLength γ k {0} = 0 :=
    measure_mono_null (by simp) (fin_smul (initial_fin hγ {0}ᶜ k) (a := ENNReal.ofReal (boundaryScale γ)) ENNReal.ofReal_ne_top).1
  have e : (finiteVersion ((halfLength γ k).map P91.bd) : Measure ℂ) = (halfLength γ k).map P91.bd := by
    by_cases hF : IsFiniteMeasure ((halfLength γ k).map P91.bd)
    · exact P91.finiteVersion_coe _
    · have h0 : finiteVersion ((halfLength γ k).map P91.bd) = 0 := by unfold finiteVersion; exact dite_eq_right hF
      rw [h0] at h2
      exact absurd h2.symm (ENNReal.ofReal_pos.2 hs).ne'
  rw [e] at h2 h3 h4
  refine ⟨?_, fun x => ?_, fun O hO hne => ?_⟩
  · rwa [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ] at h2
  · have h5 := h3 (P91.bd x)
    rw [Measure.map_apply P91.measurable_bd (measurableSet_singleton _)] at h5
    exact measure_mono_null (fun y hy => by rw [mem_singleton_iff.1 hy]; rfl) h5
  · -- an open set of the plane which cuts the circle in the image of `O`
    let A : Set ℂ := {w | w ≠ 1 ∧ (uncayley w).re ∈ O ∩ {0}ᶜ}
    have hc : ContinuousOn (fun w => (uncayley w).re) {w : ℂ | w ≠ 1} := fun w hw =>
      (Complex.continuous_re.continuousAt.comp (hasDeriv_uncayley (sub_ne_zero.2 (Ne.symm hw))).continuousAt).continuousWithinAt
    have hA : IsOpen A := hc.isOpen_inter_preimage isOpen_ne (hO.inter isOpen_compl_singleton)
    have hu : ∀ x : ℝ, uncayley (S04.cayley x) = x := fun x => uncayley_cayley (by simp)
    obtain ⟨x, hx, hx0⟩ : (O ∩ {0}ᶜ).Nonempty :=
      (dense_compl_singleton (0:ℝ)).inter_open_nonempty O hO hne
    have h5 := h4 A hA ⟨S04.cayley x, ⟨cayley_ne_one x, by rw [hu]; exact ⟨hx, hx0⟩⟩, cayley_real x⟩
    rw [Measure.map_apply P91.measurable_bd hA.measurableSet] at h5
    refine lt_of_lt_of_le h5 ?_
    calc halfLength γ k (P91.bd ⁻¹' A) ≤ halfLength γ k (O ∪ {0}) := measure_mono fun y hy => by
          by_cases hy0 : y = 0
          · exact Or.inr hy0
          · have hy : P91.bd y ∈ A := hy
            rw [P91.bd_ne hy0] at hy
            have h6 := hy.2.1
            rw [hu] at h6; exact Or.inl h6
      _ ≤ halfLength γ k O + halfLength γ k {0} := measure_union_le _ _
      _ = halfLength γ k O := by rw [hz, add_zero]

theorem half_good (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) :
    ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k := by
  have hγ2 : γ ≤ 2 := hγ.elim (fun h => h.2.le) fun h => h.le
  have h1 := ae_of_ae_map (measurable_state γ s).aemeasurable H
  -- the event is Borel
  have mN := measurable_halfLength γ
  have hm : MeasurableSet {k | CircleLength (finiteVersion ((halfLength γ k).map P91.bd) : Measure ℂ) s} :=
    (P91.measurableSet_circleLength s).preimage
      (P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_bd).comp mN))
  have h2 : ∀ᵐ k ∂diskHalfLaw γ s, CircleLength (finiteVersion ((halfLength γ k).map P91.bd) : Measure ℂ) s := by
    refine (ae_map_iff (measurable_halfSample γ s).aemeasurable hm).2 ?_
    filter_upwards [h1] with ω hω
    rw [P91.lengthState_eq] at hω
    exact hω
  exact h2.mono fun k hk => good_len hγ2 hs hk

/-! ### The almost sure clause -/

theorem raw_eq (γ : ℝ) (g : DiskAut) (k : HField) : S04.reconstructedBoundary γ g (chg γ dWin uncayley k) =
    (halfLength γ (moved γ g k)).map fun x : ℝ => autMap g (S04.cayley x) := by
  unfold S04.reconstructedBoundary diskChartBoundary
  rw [moved_eq, Measure.map_map (measurable_autMap g) measurable_circleMap]
  rfl

theorem base_eq (γ : ℝ) (k : HField) : diskChartBoundary γ (chg γ dWin uncayley k) =
    (halfLength γ k).map fun x : ℝ => S04.cayley x := by
  unfold diskChartBoundary; rw [back_eq]

theorem ae_swap (hγ : S04.Subcritical γ ∨ γ = 2) (hk : ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k)
    (h : ∀ᵐ g ∂automorphismLaw, ∀ᵐ k ∂diskHalfLaw γ s,
      (halfLength γ (moved γ g k)).map (fun x : ℝ => autMap g (S04.cayley x)) = (halfLength γ k).map fun x : ℝ => S04.cayley x) :
    ∀ᵐ k ∂diskHalfLaw γ s, ∀ᵐ g ∂automorphismLaw,
      (halfLength γ (moved γ g k)).map (fun x : ℝ => autMap g (S04.cayley x)) = (halfLength γ k).map fun x : ℝ => S04.cayley x := by
  have hγ2 : γ ≤ 2 := hγ.elim (fun h => h.2.le) fun h => h.le
  have := half_fin γ s
  obtain ⟨T, hT, mT, eT⟩ := exists_test (X := ℂ)
  let R : DiskAut × HField → Measure ℂ := fun p => (halfLength γ (moved γ p.1 p.2)).map fun x : ℝ => autMap p.1 (S04.cayley x)
  let B : HField → Measure ℂ := fun k => (halfLength γ k).map fun x : ℝ => S04.cayley x
  have mR : Measurable R := measurable_map_local (I := {0}ᶜ) isOpen_compl_singleton
    (κ := fun p : DiskAut × HField => halfLength γ (moved γ p.1 p.2)) ((measurable_halfLength γ).comp (measurable_moved γ))
    (fun p => fin_smul (initial_fin hγ2 {0}ᶜ _) ENNReal.ofReal_ne_top)
    (φ := fun (p : DiskAut × HField) (x : ℝ) => autMap p.1 (S04.cayley x))
    (Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2)
      (f := fun p : (DiskAut × HField) × ℝ => (p.1.1, S04.cayley p.2)) measurable_autMap2
      (measurable_fst.fst.prodMk (measurable_circleMap.comp measurable_snd)))
  have mB : Measurable B := (Measure.measurable_map _ measurable_circleMap).comp (measurable_halfLength γ)
  have h1 : ∀ A ∈ T, ∀ᵐ k ∂diskHalfLaw γ s, ∀ᵐ g ∂automorphismLaw, B k A = R (g, k) A := fun A hA => by
    have hm : MeasurableSet {p : DiskAut × HField | B p.2 A = R p A} :=
      measurableSet_eq_fun ((Measure.measurable_coe (mT A hA)).comp (mB.comp measurable_snd))
        ((Measure.measurable_coe (mT A hA)).comp mR)
    refine (Measure.ae_ae_comm (μ := automorphismLaw) (ν := diskHalfLaw γ s) (p := fun g k => B k A = R (g, k) A) hm).1 ?_
    filter_upwards [h] with g hg
    filter_upwards [hg] with k hk'
    exact congrArg (fun μ : Measure ℂ => μ A) hk'.symm
  filter_upwards [(ae_ball_iff hT).2 h1, hk] with k h2 h3
  have hf : IsFiniteMeasure (halfLength γ k) := ⟨by rw [h3.1]; exact ENNReal.ofReal_lt_top⟩
  filter_upwards [(ae_ball_iff hT).2 h2] with g hg
  exact (eT (B k) (R (g, k)) (by show IsFiniteMeasure ((halfLength γ k).map _); infer_instance) hg).symm

theorem measurable_event (hγ : γ ≤ 2) : MeasurableSet {h : S04.DiskField |
    h ∈ intrinsicGood γ ∧ intrinsicDiskBoundary γ h = diskChartBoundary γ h} := by
  obtain ⟨h1, -, -⟩ := intrinsic_clauses hγ
  obtain ⟨T, hT, mT, eT⟩ := exists_test (X := ℂ)
  have e : {h : S04.DiskField | h ∈ intrinsicGood γ ∧ intrinsicDiskBoundary γ h = diskChartBoundary γ h} =
      intrinsicGood γ ∩ ⋂ A ∈ T, {h | intrinsic γ h A = diskChartBoundary γ h A} := by
    ext h
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hh => ?_
    have h2 := (intrinsic_to hγ hh).2
    rw [h2]
    have h3 : IsFiniteMeasure (intrinsic γ h) := by rw [← h2]; exact hh.2.1
    exact ⟨fun h4 A _ => by rw [h4], fun h4 => eT _ _ h3 h4⟩
  rw [e]
  refine h1.inter (MeasurableSet.biInter hT fun A hA => ?_)
  exact measurableSet_eq_fun ((Measure.measurable_coe (mT A hA)).comp (measurable_essential γ).2)
    ((Measure.measurable_coe (mT A hA)).comp (measurable_chartBoundary γ))

theorem chart_ae (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (hc : U4_3_critical_covariance) (hu : U4_2_local_chaos)
    (hM : MarkingIdentity γ s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) :
    ∀ᵐ h ∂diskChartLaw γ s, h ∈ intrinsicGood γ ∧ intrinsicDiskBoundary γ h = diskChartBoundary γ h := by
  have hγ2 : γ ≤ 2 := hγ.elim (fun h => h.2.le) fun h => h.le
  have hk := half_good hγ hs H
  refine (ae_map_iff (MoT.measurable_chg γ conf_uncayley).aemeasurable (measurable_event hγ2)).2 ?_
  filter_upwards [hk, ae_swap hγ hk (reading_moved hγ hs hc hu hM hk)] with k h1 h2
  refine good_of_ae ?_ ?_
  · rw [base_eq, Measure.map_apply measurable_circleMap MeasurableSet.univ, preimage_univ, h1.1]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [h2] with g hg
    rw [raw_eq, base_eq]; exact hg

/-- **U4.3-intrinsic-version.** -/
theorem U4_3_intrinsic_version_of (h1 : CriticalFK.S04.U4_2_local_chaos) (h2 : CriticalFK.S04.L4_4_limit)
    (h3 : CriticalFK.S04.U4_3_critical_covariance) : CriticalFK.S04.U4_3_intrinsic_version := by
  refine ⟨haar_class, aut_product, fun γ hγ => ?_⟩
  have hγ2 : γ ≤ 2 := hγ.elim (fun h => h.2.le) fun h => h.le
  obtain ⟨c1, c2, c4⟩ := intrinsic_clauses hγ2
  refine ⟨c1, c2, fun s hs => ?_, c4⟩
  rcases hγ with hγ | rfl
  · obtain ⟨m1, m2, -⟩ := P91.U4_1_marking_of.2 γ hγ s hs
    exact chart_ae (Or.inl hγ) hs h3 h1 m1 m2
  · obtain ⟨m1, m2, -⟩ := h2 s hs
    exact chart_ae (Or.inr rfl) hs h3 h1 m1 (m2.mono fun d hd => hd.1)

end CriticalFK.P88
