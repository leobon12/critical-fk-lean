import CriticalFK.S14StatementsVector
import CriticalFK.P323Finite
import CriticalFK.P323Tag

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P323

/-- Measurable finite atom catalogues for arbitrary standard Borel Markov kernels. -/
theorem MeasurableFiniteAtoms_of : S14.MeasurableFiniteAtoms := by
  intro L Y _ _ _ _ _ μ _ ν _ hfinite
  obtain ⟨f, hf, hsel⟩ := ChargeContinuity.A5.exists_selection
    (measurableSet_goodCode ν) μ
  have hgood : ∀ᵐ l ∂μ, GoodCode (ν l) (f l) := by
    filter_upwards [hfinite, hsel] with l hl hs
    exact hs (exists_goodCode (ν l) hl)
  let c : S14.AtomCatalogue L Y :=
    { count := fun l => (f l).1
      value := fun l => (f l).2
      weight := fun l j => if j < (f l).1 then ν l {(f l).2 j} else 0 }
  have hv (j : ℕ) : Measurable fun l => (f l).2 j :=
    (measurable_pi_apply j).comp hf.snd
  have hc : c.IsMeasurable := by
    refine ⟨hf.fst, hv, fun j => ?_⟩
    exact (measurable_singleton_mass ν (hv j)).ite
      (measurableSet_lt measurable_const hf.fst) measurable_const
  refine ⟨c, hc, measurable_tag hc, ?_, ?_⟩
  · filter_upwards [hgood] with l hl
    have hw (j : ℕ) (hj : j < (f l).1) : c.weight l j = ν l {(f l).2 j} :=
      ite_eq_left hj
    refine ⟨⟨hl.1, ?_, ?_, ?_, hl.2.1⟩, ?_⟩
    · intro j hj
      rw [hw j hj]
      exact hl.2.2.1 j hj
    · intro j hj
      exact ite_eq_right (not_lt.mpr hj)
    · change (∑ j ∈ Finset.range (f l).1, c.weight l j) = 1
      calc
        _ = ∑ j ∈ Finset.range (f l).1, ν l {(f l).2 j} :=
          Finset.sum_congr rfl fun j hj => hw j (Finset.mem_range.mp hj)
        _ = 1 := (sum_singletons_code (ν l) (f l) hl.2.1).trans hl.2.2.2
    · change (∑ j ∈ Finset.range (f l).1,
          c.weight l j • Measure.dirac ((f l).2 j)) = ν l
      rw [law_eq_code (ν l) (f l) hl.2.1 hl.2.2.2]
      exact Finset.sum_congr rfl fun j hj =>
        congrArg (fun w => w • Measure.dirac ((f l).2 j))
          (hw j (Finset.mem_range.mp hj))
  · apply Measure.ae_compProd_of_ae_ae (measurableSet_tag_spec hc)
    filter_upwards [hgood] with l hl
    have hm : MeasurableSet (carrier (f l)) := by
      have he : carrier (f l) =
          (↑((Finset.range (f l).1).image (f l).2) : Set Y) := by
        ext y
        simp [carrier]
      rw [he]
      exact Finset.measurableSet _
    have ha : ∀ᵐ y ∂ν l, y ∈ carrier (f l) :=
      (mem_ae_iff_prob_eq_one hm).mpr hl.2.2.2
    exact ha.mono fun y hy => tag_spec (c := c) hy

#print axioms MeasurableFiniteAtoms_of
end CriticalFK.P323
