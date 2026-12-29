import CriticalFK.P1003Outline

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1003
open S49 ST3 P719 P467 P610 S44

/-- Disintegrate the area mark first. The perimeter is then a fixed
parameter in the pointwise change of chart of `cell_mark_integral`. -/
theorem transport : Transport := by
  intro c1 c2 s σ hσ Ψ mΨ
  obtain ⟨B, mB, aB, A, mA, f, mf, eA, ef⟩ := cell_borel c1 c2 s hσ
  have mH : Measurable (A.indicator (fun p => Ψ (total p.1.1, f p))) :=
    (mΨ.comp ((P888.measurable_total.comp measurable_fst.fst).prodMk mf)).indicator mA
  have hAt := (free_measurable c1 c2 s hσ).1
  rw [← lintegral_indicator₀ hAt]
  have ee : ∫⁻ p, (At s σ).indicator (fun p => Ψ (total p.1.1, content s σ p)) p ∂markedLaw =
      ∫⁻ p, A.indicator (fun p => Ψ (total p.1.1, f p)) p ∂markedLaw := by
    apply lintegral_congr_ae
    filter_upwards [marked_fst_ae aB] with p hp
    by_cases ha : p ∈ At s σ
    · rw [indicator_of_mem ha, indicator_of_mem ((eA p.1 hp p.2).1 ha), ef p.1 hp p.2 ha]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun hv => ha ((eA p.1 hp p.2).2 hv))]
  rw [ee, marked_integral mH]
  apply lintegral_congr_ae
  filter_upwards [aB, tree_ok c1 c2, duo_good] with x hx ht hg
  have ei : ∫⁻ u, A.indicator (fun p => Ψ (total p.1.1, f p)) (x, u) ∂S41.area 2 x.1 =
      ∫⁻ u in {u : ℂ | (x, u) ∈ At s σ}, Ψ (total x.1, content s σ (x, u)) ∂S41.area 2 x.1 := by
    rw [← lintegral_indicator (atFiber_measurable s σ x)]
    apply lintegral_congr
    intro u
    by_cases ha : (x, u) ∈ At s σ
    · rw [indicator_of_mem ((eA x hx u).1 ha),
        indicator_of_mem (show u ∈ {u : ℂ | (x, u) ∈ At s σ} from ha), ef x hx u ha]
    · rw [indicator_of_notMem (fun hv => ha ((eA x hx u).2 hv)),
        indicator_of_notMem (show u ∉ {u : ℂ | (x, u) ∈ At s σ} from ha)]
  rw [ei]
  cases hv : cell s x σ with
  | none =>
    have em : mc s σ x = none := by rw [← cell_mc ht s hσ, hv]; rfl
    have ha : {u : ℂ | (x, u) ∈ At s σ} = ∅ := by simp [S49.At, hv]
    simp only [ha, Measure.restrict_empty, lintegral_zero_measure, em, Option.elim_none]
  | some z =>
    have em : mc s σ x = some (nd z) := by rw [← cell_mc ht s hσ, hv]; rfl
    rw [em]
    exact cell_mark_integral (g := fun p => Ψ (total x.1, p)) hg hv
      (mΨ.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P1003
#print axioms CriticalFK.P1003.transport
