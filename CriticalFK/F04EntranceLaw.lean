import CriticalFK.F04Occupation

/-! # The occupation inequality at a bounded first entrance.

Only the Lévy property and the actual path regularity enter here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.EntranceLaw
open MoT.Lev Occupation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

theorem after_entrance (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    {U : Set ℝ} (hU : IsOpen U) (M : ℝ≥0) :
    let S := hittingBtwn X U 0 M
    let E := {ω | S ω < M}
    (P.restrict E).map (fun ω u => X (S ω + u) ω - X (S ω) ω) =
      P E • P.map (path X) := by
  dsimp only
  have hm : ∀ t, Measurable (X t) := fun t =>
    hJ.comp (measurable_const.prodMk measurable_id)
  let 𝓕 := augFilt X P
  have hF : IsIncrFilt 𝓕 X P := Markov.natural_increment_filtration hX hm
  have hSm := Entrance.measurable_hit (M := M) hF.adapted hc hU
  apply Markov.weak_strong_markov_restrict hX hF hJ hSm
    (Entrance.measurableSet_hit_lt hF.adapted hc hU)
    (measurableSet_lt hSm measurable_const)
  intro t
  have he : {ω | hittingBtwn X U 0 M ω < M} ∩ {ω | hittingBtwn X U 0 M ω < t} =
      {ω | hittingBtwn X U 0 M ω < min M t} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, lt_min_iff]
  rw [he]
  exact 𝓕.mono (min_le_right M t) _ (Entrance.measurableSet_hit_lt hF.adapted hc hU _)

theorem increment_probability (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    {U B : Set ℝ} (hU : IsOpen U) (hB : MeasurableSet B) (M t : ℝ≥0) :
    let S := hittingBtwn X U 0 M
    let E := {ω | S ω < M}
    (P.restrict E) {ω | X (S ω + t) ω - X (S ω) ω ∈ B} =
      P E * P {ω | X t ω ∈ B} := by
  dsimp only
  have hm : ∀ t, Measurable (X t) := fun t =>
    hJ.comp (measurable_const.prodMk measurable_id)
  have hF := Markov.natural_increment_filtration hX hm
  have hSm := Entrance.measurable_hit (M := M) hF.adapted hc hU
  have ha : Measurable (fun ω u =>
      X (hittingBtwn X U 0 M ω + u) ω - X (hittingBtwn X U 0 M ω) ω) :=
    Measurable.of_eval fun u =>
      (hJ.comp ((hSm.add_const u).prodMk measurable_id)).sub
        (hJ.comp (hSm.prodMk measurable_id))
  have hh := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ ((fun w => w t) ⁻¹' B))
    (after_entrance hX hJ hc hU M)
  have hp : Measurable (path X) := Measurable.of_eval hm
  rw [Measure.map_apply ha ((measurable_pi_apply t) hB), Measure.smul_apply,
    Measure.map_apply hp ((measurable_pi_apply t) hB)] at hh
  exact hh

theorem occupation_inequality (hX : IsLevy X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) (a r L : ℝ) (M : ℝ≥0) :
    let S := hittingBtwn X (Ioo (a - r) (a + r)) 0 M
    P {ω | S ω < M} * (∫⁻ t in Icc 0 L,
      P {ω | X t.toNNReal ω ∈ Ioo (-r) r}) ≤
    ∫⁻ t in Icc 0 ((M : ℝ) + L),
      P {ω | X t.toNNReal ω ∈ Ioo (a - 2 * r) (a + 2 * r)} := by
  let S := hittingBtwn X (Ioo (a - r) (a + r)) 0 M
  let E := {ω | S ω < M}
  have hm : ∀ t, Measurable (X t) := fun t =>
    hJ.comp (measurable_const.prodMk measurable_id)
  have hF := Markov.natural_increment_filtration hX hm
  have hSm : Measurable S := Entrance.measurable_hit hF.adapted hc isOpen_Ioo
  have hE : MeasurableSet E := measurableSet_lt hSm measurable_const
  have hJ' : Measurable (fun p : ℝ≥0 × Ω => X (S p.2 + p.1) p.2 - X (S p.2) p.2) :=
    (hJ.comp (((hSm.comp measurable_snd).add measurable_fst).prodMk measurable_snd)).sub
      (hJ.comp ((hSm.comp measurable_snd).prodMk measurable_snd))
  have hmean := mean_occupation (P.restrict E)
    (X := fun u ω => X (S ω + u) ω - X (S ω) ω) hJ' 0 r L
  simp only [zero_sub, zero_add] at hmean
  have heq : (∫⁻ ω in E, occupation (fun u => X (S ω + u) ω - X (S ω) ω) 0 r L ∂P) =
      P E * (∫⁻ t in Icc 0 L, P {ω | X t.toNNReal ω ∈ Ioo (-r) r}) := by
    rw [hmean, ← lintegral_const_mul' _ _ (measure_ne_top P E)]
    apply lintegral_congr
    intro t
    exact increment_probability hX hJ hc isOpen_Ioo measurableSet_Ioo M t.toNNReal
  calc
    _ = ∫⁻ ω in E, occupation (fun u => X (S ω + u) ω - X (S ω) ω) 0 r L ∂P := heq.symm
    _ ≤ ∫⁻ ω in E, occupation (fun u => X u ω) a (2 * r) ((M : ℝ) + L) ∂P := by
      apply setLIntegral_mono' hE
      intro ω hω
      have hv := Entrance.value_mem_closure hc hω
      have hv' : X (S ω) ω ∈ Icc (a - r) (a + r) :=
        closure_minimal Ioo_subset_Icc_self isClosed_Icc hv
      exact shift_occupation_le (fun u => X u ω) (hittingBtwn_le ω) hv'
    _ ≤ ∫⁻ ω, occupation (fun u => X u ω) a (2 * r) ((M : ℝ) + L) ∂P :=
      lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    _ = _ := mean_occupation P hJ a (2 * r) ((M : ℝ) + L)

#print axioms after_entrance
#print axioms occupation_inequality

end CriticalFK.F04.EntranceLaw
