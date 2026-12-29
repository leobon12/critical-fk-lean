import CriticalFK.S09StatementsMass
import CriticalFK.S09StatementsSampling
import CriticalFK.S09StatementsSelection
import LQGMetric.Papers.LM.T1_7V11

/-! # P180: equal laws, inverse counting, first search -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P180

theorem EqualLawDomination_of : CriticalFK.S09.EqualLawDomination := by
  intro Ω _ Q _ U V hU hV hle hlaw
  exact LQGMetric.LM.t17v_ae_eq_of_le_of_map_eq hU hV hle hlaw

/-- The least accepted index is measurable also where nothing is accepted (value `none`).
This is the form needed for a search which may fail, such as `S09.comparisonIndex`. -/
theorem measurable_firstAccept {Ω : Type*} [MeasurableSpace Ω] {ok : Ω → ℕ → Prop}
    (hok : ∀ k, MeasurableSet {ω | ok ω k}) :
    Measurable (fun ω => S09.firstAccept (ok ω)) := by
  classical
  have hsome : ∀ ω k, S09.firstAccept (ok ω) = some k ↔ ok ω k ∧ ∀ j < k, ¬ ok ω j := by
    intro ω k
    unfold S09.firstAccept
    split_ifs with h
    · rw [Option.some.injEq, Nat.find_eq_iff]
    · simp only [false_iff, not_and]
      exact fun hk => (h ⟨k, hk⟩).elim
  refine measurable_to_countable' fun o => ?_
  rcases o with _ | k
  · have h : (fun ω => S09.firstAccept (ok ω)) ⁻¹' {none} = ⋂ k, {ω | ok ω k}ᶜ := by
      ext ω
      simp [S09.firstAccept]
    rw [h]
    exact MeasurableSet.iInter fun k => (hok k).compl
  · have h : (fun ω => S09.firstAccept (ok ω)) ⁻¹' {some k} =
        {ω | ok ω k} ∩ ⋂ j, ⋂ (_ : j < k), {ω | ok ω j}ᶜ := by
      ext ω
      simp [hsome]
    rw [h]
    exact (hok k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hok j).compl)

theorem MeasurableFirstSearch_of : CriticalFK.S09.MeasurableFirstSearch := by
  classical
  intro Ω _ ok hok hex
  refine ⟨measurable_firstAccept hok, fun ω => ⟨Nat.find (hex ω), ?_, Nat.find_spec (hex ω),
    fun j hj => Nat.find_min (hex ω) hj⟩⟩
  unfold S09.firstAccept
  rw [dite_eq_left (hex ω)]

/-- The finite sum of the marks of one point is a measurable kernel. -/
theorem measurable_marks {E : Type} [MeasurableSpace E] {q : E → Finset ℕ} (hq : Measurable q) :
    Measurable (fun x => ∑ j ∈ q x, Measure.dirac (x, j)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hj : ∀ j : ℕ, MeasurableSet {x | j ∈ q x} := fun j =>
    hq (MeasurableSet.of_discrete (s := {F : Finset ℕ | j ∈ F}))
  have h : (fun x => (∑ j ∈ q x, Measure.dirac (x, j)) s) =
      fun x => ∑' j : ℕ, {x | j ∈ q x}.indicator (fun x => Measure.dirac (x, j) s) x := by
    funext x
    rw [Measure.finsetSum_apply, tsum_eq_sum (s := q x)
      (f := fun j => {x | j ∈ q x}.indicator (fun x => Measure.dirac (x, j) s) x)]
    · exact Finset.sum_congr rfl fun j hjx => by simp [indicator, hjx]
    · exact fun j hjx => indicator_of_notMem (s := {x | j ∈ q x}) hjx _
  rw [h]
  refine Measurable.tsum fun j => Measurable.indicator ?_ (hj j)
  exact (Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp (measurable_id.prodMk measurable_const))

theorem InverseCounting_of : CriticalFK.S09.InverseCounting := by
  classical
  intro E _ μ _ q hq
  dsimp only
  have hκ := measurable_marks hq
  let w : E → ℝ≥0∞ := fun x => if (q x).card = 0 then 0 else ((q x).card : ℝ≥0∞)⁻¹
  have hw : Measurable w :=
    (Measurable.of_discrete (f := fun F : Finset ℕ =>
      if F.card = 0 then (0 : ℝ≥0∞) else (F.card : ℝ≥0∞)⁻¹)).comp hq
  have hne : MeasurableSet {x | (q x).Nonempty} :=
    hq (MeasurableSet.of_discrete (s := {F : Finset ℕ | F.Nonempty}))
  ext A hA
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (E × ℕ)) := measurable_fst hA
  have hg : Measurable ((Prod.fst ⁻¹' A : Set (E × ℕ)).indicator fun p => w p.1) :=
    (hw.comp measurable_fst).indicator hA'
  rw [Measure.map_apply measurable_fst hA, S09.inverseCountIntensity, withDensity_apply _ hA',
    ← lintegral_indicator hA']
  change ∫⁻ p, (Prod.fst ⁻¹' A : Set (E × ℕ)).indicator (fun p => w p.1) p ∂_ = _
  rw [Measure.lintegral_bind hκ.aemeasurable hg.aemeasurable, Measure.restrict_apply hA,
    ← lintegral_indicator_one (hA.inter hne)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hg]
  by_cases hx : x ∈ A
  · by_cases hc : (q x).Nonempty
    · have h0 : (q x).card ≠ 0 := Finset.card_ne_zero.mpr hc
      have h1 : x ∈ A ∩ {x | (q x).Nonempty} := ⟨hx, hc⟩
      simp only [indicator, mem_preimage, hx, h1, ite_true, Finset.sum_const, nsmul_eq_mul, w, h0,
        ite_false, Pi.one_apply]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast h0) (ENNReal.natCast_ne_top _)
    · have h1 : x ∉ A ∩ {x | (q x).Nonempty} := fun h => hc h.2
      rw [indicator_of_notMem h1, Finset.not_nonempty_iff_eq_empty.mp hc, Finset.sum_empty]
  · have h1 : x ∉ A ∩ {x | (q x).Nonempty} := fun h => hx h.1
    rw [indicator_of_notMem h1]
    exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (by simpa using hx) _

end CriticalFK.P180
