import CriticalFK.P555Plan
import CriticalFK.P203FieldCoordinates

/-! P924: local comparison on shrinking windows gives completed germ
triviality (gap 6 of the plan of P555). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P924
open I01 P555

/-- A set in all completed fields of a decreasing sequence is a.e. equal to a
set which lies in every uncompleted field. -/
theorem exists_germ_rep {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (F : ℕ → MeasurableSpace Ω) (hF : Antitone F) {A : Set Ω}
    (hA : MeasurableSet[⨅ n, S15.completedSigma Q (F n)] A) :
    ∃ L, (∀ n, MeasurableSet[F n] L) ∧ A =ᵐ[Q] L := by
  have h1 : ∀ n, ∃ B, MeasurableSet[F n] B ∧ A =ᵐ[Q] B := fun n =>
    P341.exists_rep (F n) Q (MeasurableSpace.measurableSet_iInf.1 hA n)
  choose B hB hAB using h1
  have hanti : Antitone (fun N : ℕ => ⋃ k : ℕ, B (N + k)) := by
    refine antitone_nat_of_succ_le fun N => iUnion_subset fun k => ?_
    rw [show N + 1 + k = N + (k + 1) by omega]
    exact subset_iUnion (fun k => B (N + k)) (k + 1)
  refine ⟨⋂ N : ℕ, ⋃ k : ℕ, B (N + k), fun n => ?_, ?_⟩
  · have hs : (⋂ N : ℕ, ⋃ k : ℕ, B (N + k)) = ⋂ N : ℕ, ⋃ k : ℕ, B (n + N + k) := by
      apply Subset.antisymm
      · exact subset_iInter fun N => iInter_subset (fun N => ⋃ k : ℕ, B (N + k)) (n + N)
      · exact subset_iInter fun N => (iInter_subset _ N).trans (hanti (Nat.le_add_left N n))
    rw [hs]
    refine @MeasurableSet.iInter _ _ (F n) _ _ fun N => ?_
    refine @MeasurableSet.iUnion _ _ (F n) _ _ fun k => ?_
    exact hF (by omega : n ≤ n + N + k) _ (hB _)
  · filter_upwards [ae_all_iff.2 hAB] with ω hω
    have hω' : ∀ n, (ω ∈ A ↔ ω ∈ B n) := fun n => iff_of_eq (hω n)
    refine propext ?_
    simp only [mem_iInter, mem_iUnion, ← hω', exists_const, forall_const]

/-- The transfer for any decreasing sequence of measurable readings. -/
theorem trivial_transfer {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ n, MeasurableSpace (E n)] (r : ∀ n, Ω → E n) (hr : ∀ n, Measurable (r n))
    (hanti : Antitone fun n => S15.restrictionSigma (r n))
    (P Q R : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hQP : Q ≪ P) (S : ℕ → Measure Ω)
    (hS : ∀ A, MeasurableSet A → P A = ⨆ n, S n A)
    (hac : ∀ n, (S n).map (r n) ≪ R.map (r n))
    (hR : S15.TrivialSigma R (⨅ n, S15.completedSigma R (S15.restrictionSigma (r n)))) :
    S15.TrivialSigma Q (⨅ n, S15.completedSigma Q (S15.restrictionSigma (r n))) := by
  intro A hA
  obtain ⟨L, hL, hAL⟩ := exists_germ_rep Q _ hanti hA
  have hLm : MeasurableSet L := (hr 0).comap_le _ (hL 0)
  have null : ∀ T : Set Ω, (∀ n, MeasurableSet[S15.restrictionSigma (r n)] T) →
      R T = 0 → Q T = 0 := by
    intro T hT hT0
    have hTm : MeasurableSet T := (hr 0).comap_le _ (hT 0)
    apply hQP
    rw [hS T hTm, ENNReal.iSup_eq_zero]
    intro n
    obtain ⟨C, hC, hCT⟩ := hT n
    have h := @hac n C
    rw [Measure.map_apply (hr n) hC, Measure.map_apply (hr n) hC, hCT] at h
    exact h hT0
  rw [measure_congr hAL]
  rcases hR L (MeasurableSpace.measurableSet_iInf.2 fun n =>
    (le_sup_left : S15.restrictionSigma (r n) ≤ _) _ (hL n)) with h | h
  · exact Or.inl (null L hL h)
  · exact Or.inr ((prob_compl_eq_zero_iff hLm).1 (null Lᶜ
      (fun n => @MeasurableSet.compl _ _ (S15.restrictionSigma (r n)) (hL n))
      ((prob_compl_eq_zero_iff hLm).2 h)))

theorem germWindow_anti (x : ℂ) {n m : ℕ} (h : n ≤ m) :
    S15.germWindow x m ≤ S15.germWindow x n := by
  apply Metric.ball_subset_ball
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

theorem germWindow_nonempty (x : ℂ) (n : ℕ) : (points (S15.germWindow x n)).Nonempty :=
  ⟨x, Metric.mem_ball_self (by positivity)⟩

/-- The part of a local field class in another window is a measurable reading. -/
theorem measurable_part {U V : Window} (hVU : V ≤ U) (hU : (points U).Nonempty) :
    Measurable fun J : S10.LocalAuxiliaryField U => J.part V := by
  let : Fact (points U).Nonempty := ⟨hU⟩
  exact (Lib.N21_2Fin.measurable_reduce _).comp
    ((Lib.N25_2.measurable_restrictField hVU).comp
      (Lib.N21_2Fin.measurable_rep S10.commonPeriod_pos))

theorem measurable_localField (V : Window) : Measurable (S10.localField V) :=
  measurable_part le_top Set.univ_nonempty

theorem measurable_pairRestriction (x : ℂ) (n : ℕ) : Measurable (pairRestriction x n) :=
  ((Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((measurable_localField _).comp measurable_snd)

/-- The reading on a smaller window is a measurable function of the larger one. -/
theorem restrictionSigma_antitone (x : ℂ) :
    Antitone fun n => S15.restrictionSigma (pairRestriction x n) := by
  intro n m h
  have hw := germWindow_anti x h
  let g : S15.LocalPair (S15.germWindow x n) → S15.LocalPair (S15.germWindow x m) :=
    fun p => (restrictField _ p.1, p.2.part _)
  have hg : Measurable g :=
    ((Lib.N25_2.measurable_restrictField hw).comp measurable_fst).prodMk
      ((measurable_part hw (germWindow_nonempty x n)).comp measurable_snd)
  have hc : pairRestriction x m = g ∘ pairRestriction x n := by
    funext p
    exact Prod.ext (Lib.N21_2.restrictField_trans hw le_top p.1).symm
      (P203.localField_trans hw (germWindow_nonempty x n) p.2).symm
  change MeasurableSpace.comap (pairRestriction x m) _ ≤ MeasurableSpace.comap _ _
  rw [hc, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

theorem Gap6_of : CriticalFK.P555.Gap6 := by
  rintro P Q R _ _ _ x hQP ⟨S, -, -, hS, hac⟩ hR
  exact trivial_transfer (pairRestriction x) (measurable_pairRestriction x)
    (restrictionSigma_antitone x) P Q R hQP S hS hac hR

end CriticalFK.P924

#print axioms CriticalFK.P924.Gap6_of
#print axioms CriticalFK.P924.trivial_transfer
