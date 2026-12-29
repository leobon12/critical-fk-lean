import CriticalFK.P555Plan
import CriticalFK.P203FieldCoordinates

/-! P925: lift of a completed field germ through a measurable field reader. -/
noncomputable section
open Set MeasureTheory Filter
namespace CriticalFK.P925
open P555

theorem measurable_pairRestriction (x : ℂ) (n : ℕ) : Measurable (pairRestriction x n) :=
  ((IGBlueprint.Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((P203.measurable_localField _).comp measurable_snd)

/-- A set a.e. equal to a set of `m` belongs to the completion of `m`. -/
theorem completed_of_ae {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) {A B : Set Ω} (hB : MeasurableSet[m] B) (h : A =ᵐ[P] B) :
    MeasurableSet[S15.completedSigma P m] A := by
  have h0 := ae_eq_set.1 h
  have hn : ∀ N : Set Ω, P N = 0 → MeasurableSet[S15.completedSigma P m] N := fun N hN =>
    (le_sup_right : _ ≤ S15.completedSigma P m) _ (MeasurableSpace.measurableSet_generateFrom hN)
  have hB' : MeasurableSet[S15.completedSigma P m] B :=
    (le_sup_left : m ≤ S15.completedSigma P m) _ hB
  have he : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext ω
    simp only [mem_union, Set.mem_sdiff]
    tauto
  rw [he]
  exact @MeasurableSet.union _ (S15.completedSigma P m) _ _
    (@MeasurableSet.diff _ (S15.completedSigma P m) _ _ hB' (hn _ h0.2)) (hn _ h0.1)

/-- The local representatives at different scales agree a.e. under the image law,
so the first one already lies in every completed local sigma field. -/
theorem Gap7_of : CriticalFK.P555.Gap7 := by
  intro Ω _ P _ F hF x hT A hA
  have h1 : ∀ n, ∃ D : Set FieldPair,
      MeasurableSet[S15.restrictionSigma (pairRestriction x n)] D ∧ MeasurableSet D ∧
        A =ᵐ[P] F ⁻¹' D := by
    intro n
    obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := P341.exists_rep _ P (MeasurableSpace.measurableSet_iInf.1 hA n)
    exact ⟨pairRestriction x n ⁻¹' C, ⟨C, hC, rfl⟩, measurable_pairRestriction x n hC, hAB⟩
  choose D hDl hDm hAD using h1
  have hD : ∀ n, D 0 =ᵐ[P.map F] D n := by
    intro n
    have h := ae_eq_set.1 ((hAD 0).symm.trans (hAD n))
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [Measure.map_apply hF ((hDm 0).diff (hDm n))]
      exact h.1
    · rw [Measure.map_apply hF ((hDm n).diff (hDm 0))]
      exact h.2
  have h := hT (D 0) (MeasurableSpace.measurableSet_iInf.2 fun n =>
    completed_of_ae _ _ (hDl n) (hD n))
  rw [Measure.map_apply hF (hDm 0), ← measure_congr (hAD 0)] at h
  exact h

end CriticalFK.P925

#print axioms CriticalFK.P925.Gap7_of
