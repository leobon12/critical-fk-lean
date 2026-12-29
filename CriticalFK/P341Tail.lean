import CriticalFK.S15StatementsGerms

/-! P341: U8.4 (p. 145), rotation transport and tail transfer. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P341

/-! ### Rotation -/

theorem U8_4_rotation_transport_of : CriticalFK.S15.U8_4_rotation_transport := by
  intro Ω _ P _ r hr hc A hA
  have key : ∀ B : Set Ω, MeasurableSet B → (P B = 0 ↔ P (r ⁻¹' B) = 0) := by
    intro B hB
    rw [← Measure.map_apply hr hB]
    exact ⟨fun h => hc.1 h, fun h => hc.2 h⟩
  refine ⟨key A hA, ?_⟩
  have h := key Aᶜ hA.compl
  rw [preimage_compl, prob_compl_eq_zero_iff hA, prob_compl_eq_zero_iff (hr hA)] at h
  exact h

/-! ### Tail -/

/-- A set of the completed sigma field is a.e. equal to a set of the sigma field. -/
theorem exists_rep {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (Q : Measure Ω)
    {A : Set Ω} (hA : MeasurableSet[S15.completedSigma Q m] A) :
    ∃ B, MeasurableSet[m] B ∧ A =ᵐ[Q] B := by
  have hle : S15.completedSigma Q m ≤ eventuallyMeasurableSpace m (ae Q) := by
    refine sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le ?_)
    intro N hN
    exact ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hN⟩
  exact hle A hA

theorem U8_4_tail_domination_of : CriticalFK.S15.U8_4_tail_domination := by
  intro Ω _ P Q _ _ F hF hle hQP hP A hA
  have h1 : ∀ n, ∃ B, MeasurableSet[F n] B ∧ A =ᵐ[Q] B := fun n =>
    exists_rep (F n) Q (MeasurableSpace.measurableSet_iInf.1 hA n)
  choose B hB hAB using h1
  let L : Set Ω := ⋂ N : ℕ, ⋃ k : ℕ, B (N + k)
  have hanti : Antitone (fun N : ℕ => ⋃ k : ℕ, B (N + k)) := by
    refine antitone_nat_of_succ_le fun N => ?_
    refine iUnion_subset fun k => ?_
    have : N + 1 + k = N + (k + 1) := by omega
    rw [this]
    exact subset_iUnion (fun k => B (N + k)) (k + 1)
  have hL : ∀ n, MeasurableSet[F n] L := by
    intro n
    have hs : L = ⋂ N : ℕ, ⋃ k : ℕ, B (n + N + k) := by
      apply Subset.antisymm
      · exact subset_iInter fun N => iInter_subset (fun N => ⋃ k : ℕ, B (N + k)) (n + N)
      · refine subset_iInter fun N => (iInter_subset _ N).trans ?_
        exact hanti (Nat.le_add_left N n)
    rw [hs]
    refine @MeasurableSet.iInter _ _ (F n) _ _ fun N => ?_
    refine @MeasurableSet.iUnion _ _ (F n) _ _ fun k => ?_
    exact hF (by omega : n ≤ n + N + k) _ (hB _)
  have hAL : A =ᵐ[Q] L := by
    filter_upwards [ae_all_iff.2 hAB] with ω hω
    have hω' : ∀ n, (ω ∈ A ↔ ω ∈ B n) := fun n => iff_of_eq (hω n)
    refine propext ?_
    simp only [L, mem_iInter, mem_iUnion, ← hω', exists_const, forall_const]
  have hLm : MeasurableSet L := hle 0 _ (hL 0)
  have hLP : MeasurableSet[⨅ n, S15.completedSigma P (F n)] L :=
    MeasurableSpace.measurableSet_iInf.2 fun n =>
      (le_sup_left : F n ≤ S15.completedSigma P (F n)) _ (hL n)
  rw [measure_congr hAL]
  rcases hP L hLP with h | h
  · exact Or.inl (hQP h)
  · exact Or.inr ((prob_compl_eq_zero_iff hLm).1 (hQP ((prob_compl_eq_zero_iff hLm).2 h)))

end CriticalFK.P341
