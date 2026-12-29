import CriticalFK.P162Adapters
import CriticalFK.P162CauchyLaw
import CriticalFK.S12DefsBridges

/-! A law with the bridge densities and both pinned ends is unique. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace CriticalFK.P442
open S08

/-- All values of a path. -/
def evals (w : S12.SidePath) : ℝ≥0 → ℝ × ℝ := fun u => vectorEval w u

lemma measurable_evals : Measurable evals := Measurable.of_eval fun u => P162.measurable_vectorEval u

lemma measurableSpace_le : (inferInstance : MeasurableSpace S12.SidePath) ≤
    MeasurableSpace.comap evals inferInstance := by
  have h : (inferInstance : MeasurableSpace S12.SidePath) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : S12.SidePath => x t) inferInstance :=
    GMCTilings.CadlagPath.measurableSpace_eq_iSup_comap_eval
  rw [h]
  refine iSup_le fun t => ?_
  have e : (fun x : S12.SidePath => x t) = (fun y : ℝ≥0 → ℝ × ℝ => P162.pairVector (y t)) ∘ evals :=
    funext fun x => P162.vector_eq_pair x t
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (P162.continuous_pairVector.measurable.comp (measurable_pi_apply t)).comap_le

lemma ext_of_evals {ν ν' : Measure S12.SidePath} (h : ν.map evals = ν'.map evals) : ν = ν' := by
  refine Measure.ext fun S hS => ?_
  obtain ⟨S', hS', rfl⟩ := measurableSpace_le S hS
  rw [← Measure.map_apply measurable_evals hS', ← Measure.map_apply measurable_evals hS', h]

lemma fdd_eq {ν ν' : Measure S12.SidePath} {t : ℝ} {z : ℝ × ℝ} (h : S12.IsPairBridge ν t z)
    (h' : S12.IsPairBridge ν' t z) {r : ℕ} {τ : Fin (r + 1) → ℝ≥0} (hτ : StrictMono τ)
    (h0 : 0 < τ 0) (h1 : τ (Fin.last r) < 1) :
    ν.map (fun w i => vectorEval w (τ i)) = ν'.map (fun w i => vectorEval w (τ i)) := by
  have := h.1
  have := h'.1
  have hm : Measurable (fun (w : S12.SidePath) (i : Fin (r + 1)) => vectorEval w (τ i)) :=
    Measurable.of_eval fun i => P162.measurable_vectorEval (τ i)
  have p1 : IsProbabilityMeasure (ν.map (fun w i => vectorEval w (τ i))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν'.map (fun w i => vectorEval w (τ i))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact (h.2.2 r τ hτ h0 h1 f f.continuous f.isBounded_range).trans
    (h'.2.2 r τ hτ h0 h1 f f.continuous f.isBounded_range).symm

theorem bridge_unique {ν ν' : Measure S12.SidePath} {t : ℝ} {z : ℝ × ℝ}
    (h : S12.IsPairBridge ν t z) (h' : S12.IsPairBridge ν' t z) : ν = ν' := by
  have := h.1
  have := h'.1
  refine ext_of_evals ?_
  have p1 : IsProbabilityMeasure (ν.map evals) :=
    (Measure.isProbabilityMeasure_map_iff measurable_evals.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν'.map evals) :=
    (Measure.isProbabilityMeasure_map_iff measurable_evals.aemeasurable).2 inferInstance
  have pI : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((ν.map evals).map I.restrict) := fun I =>
    Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (P := fun I => (ν.map evals).map I.restrict)
    (fun I => rfl) fun I => ?_
  have hI : Measurable (I.restrict : (ℝ≥0 → ℝ × ℝ) → I → ℝ × ℝ) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℝ≥0)
  change (ν'.map evals).map I.restrict = (ν.map evals).map I.restrict
  rw [Measure.map_map hI measurable_evals, Measure.map_map hI measurable_evals]
  -- interior times, with 1/2 added to have at least one
  let J : Finset ℝ≥0 := insert (1 / 2) (I.filter fun u => 0 < u ∧ u < 1)
  have hJ : ∀ u ∈ J, 0 < u ∧ u < 1 := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨by positivity, by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two⟩
    · exact (Finset.mem_filter.1 hu).2
  have hcard : 0 < J.card := Finset.card_pos.2 (Finset.insert_nonempty _ _)
  obtain ⟨r, hr⟩ : ∃ r, J.card = r + 1 := ⟨J.card - 1, (Nat.succ_pred_eq_of_pos hcard).symm⟩
  let τ : Fin (r + 1) → ℝ≥0 := J.orderEmbOfFin hr
  have hτJ : ∀ i, τ i ∈ J := fun i => Finset.orderEmbOfFin_mem J hr i
  have hsurj : ∀ u ∈ J, ∃ i, τ i = u := by
    intro u hu
    have : u ∈ Set.range (J.orderEmbOfFin hr) := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  have key := fdd_eq h h' (τ := τ) (J.orderEmbOfFin hr).strictMono (hJ _ (hτJ 0)).1 (hJ _ (hτJ _)).2
  let ix : ℝ≥0 → Fin (r + 1) := fun u => if hu : ∃ i, τ i = u then hu.choose else 0
  have hix : ∀ u ∈ J, τ (ix u) = u := by
    intro u hu
    have hu' := hsurj u hu
    simp only [ix, dite_eq_left hu']
    exact hu'.choose_spec
  let Φ : (Fin (r + 1) → ℝ × ℝ) → I → ℝ × ℝ := fun y i =>
    if (i : ℝ≥0) = 0 then 0 else if 1 ≤ (i : ℝ≥0) then z else y (ix i)
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun i => ?_
    by_cases a1 : (i : ℝ≥0) = 0
    · simp only [Φ, a1, ite_true]; exact measurable_const
    · by_cases a2 : 1 ≤ (i : ℝ≥0)
      · simp only [Φ, a1, a2, ite_true, ite_false]; exact measurable_const
      · simp only [Φ, a1, a2, ite_false]; exact measurable_pi_apply _
  have hm : Measurable (fun (w : S12.SidePath) (i : Fin (r + 1)) => vectorEval w (τ i)) :=
    Measurable.of_eval fun i => P162.measurable_vectorEval (τ i)
  have hae : ∀ {μ : Measure S12.SidePath}, S12.IsPairBridge μ t z →
      μ.map (I.restrict ∘ evals) = (μ.map fun w i => vectorEval w (τ i)).map Φ := by
    intro μ hμ
    rw [Measure.map_map hΦ hm]
    refine Measure.map_congr ?_
    filter_upwards [hμ.2.1] with w hw
    funext i
    change vectorEval w i = Φ (fun j => vectorEval w (τ j)) i
    by_cases a1 : (i : ℝ≥0) = 0
    · simp only [Φ, a1, ite_true]; exact hw.1
    · by_cases a2 : 1 ≤ (i : ℝ≥0)
      · simp only [Φ, a1, a2, ite_true, ite_false]; exact hw.2 _ a2
      · simp only [Φ, a1, a2, ite_false]
        rw [hix]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨i.2, pos_iff_ne_zero.2 a1, not_le.1 a2⟩)
  rw [hae h, hae h', key]

end CriticalFK.P442
