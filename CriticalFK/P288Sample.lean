import CriticalFK.P288Evol
import CriticalFK.P288Meas
import CriticalFK.P288Pocket
import IGBlueprint.Lib.N7_2FinMeas
import IGBlueprint.Lib.N35_4FinCho

/-! P288, 16: the space of paths of states, on which all laws live. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo Ito
open IGBlueprint.Lib.N7_2Fin (PS toPS stgOf crv)

/-- The paths of `(W, V^L, V^R)`. -/
abbrev Sm := PS (Fin 1 ⊕ Fin 1)

/-- The stage of a path. -/
def sg (f : Sm) : Stage := stgOf f

def slot : Side → Fin 1 ⊕ Fin 1
  | .left => .inl 0
  | .right => .inr 0

theorem sg_W (f : Sm) (t : ℝ≥0) : (sg f).W t = (f.1 t).1 := rfl

theorem sg_V (f : Sm) (s : Side) (t : ℝ≥0) : (sg f).V s 0 t = (f.1 t).2 (slot s) := by
  cases s <;> rfl

theorem meas_ev (t : ℝ≥0) : Measurable fun f : Sm => f.1 t := (measurable_pi_apply t).comp measurable_subtype_coe

theorem cont_W (f : Sm) : Continuous (sg f).W := continuous_fst.comp f.2

theorem cont_V (f : Sm) (s : Side) : Continuous ((sg f).V s 0) := by
  have : (sg f).V s 0 = fun t => (f.1 t).2 (slot s) := funext fun t => sg_V f s t
  rw [this]
  exact (continuous_apply _).comp (continuous_snd.comp f.2)

theorem cont_gap (f : Sm) (s : Side) : Continuous (gap (sg f) s) := continuous_const.mul ((cont_V f s).sub (cont_W f))

theorem upto (t : ℝ≥0) : Upto inferInstance t sg := by
  refine ⟨cont_W, fun r _ => measurable_fst.comp (meas_ev r), fun s r _ => ?_⟩
  simp only [sg_V]
  exact (measurable_pi_apply _).comp (measurable_snd.comp (meas_ev r))

/-- The law of the path. -/
def law (k ρ : ℝ) : Measure Sm := (stageLaw k (.adjacent ρ ρ)).map fun a => toPS 1 1 a.toDrive

theorem meas_pr : Measurable fun a : Stage => (toPS 1 1 a.toDrive : Sm) := (N7_2Fin.measurable_toPS 1 1).comp N7_2Fin.measurable_toDrive

variable {k ρ : ℝ}

theorem adj_legal (hρ : -2 < ρ) : (Word.adjacent ρ ρ).legal := ExtWangWuLevel.legal_adjacent hρ hρ

theorem law_prob (hk : ordinary k) (hρ : -2 < ρ) : IsProbabilityMeasure (law k ρ) := by
  have := StageLaw.isProbabilityMeasure_stageLaw hk.1 (adj_legal hρ).1
  exact (Measure.isProbabilityMeasure_map_iff meas_pr.aemeasurable).2 inferInstance

section
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

theorem Smp.sg_eq (H : Smp k ρ P 𝓕 B X) (ω : Ω) : sg (toPS 1 1 (X ω).toDrive) = X ω :=
  N7_2Fin.stgOf_toPS (u := .adjacent ρ ρ) (H.fro ω) (H.gen ω) (H.path ω).1 (H.top ω)

theorem law_eq (hXm : Measurable X) (hX : P.map X = stageLaw k (.adjacent ρ ρ)) : law k ρ = P.map fun ω => toPS 1 1 (X ω).toDrive := by
  unfold law
  rw [← hX, Measure.map_map meas_pr hXm]; rfl

theorem Smp.upto (H : Smp k ρ P 𝓕 B X) (t : ℝ≥0) : Upto (𝓕 t) t X :=
  ⟨fun ω => (H.fro ω).1, fun r hr => (H.mW r).mono (𝓕.mono hr) le_rfl, fun s r hr => (H.mV s r).mono (𝓕.mono hr) le_rfl⟩

/-- **The sum over the first good times.** -/
theorem Smp.fst_bound (H : Smp k ρ P 𝓕 B X) (hP : IsProbabilityMeasure P) (hk3 : 3 < k) (hk4 : k ≤ 4) (hρ : ρ = (k - 6) / 2) (T : Finset ℝ≥0) (θ : ℝ) {K : ℝ} (hK : 0 < K)
    {q : ℂ} (hq : 0 < q.im) (σ : Side) : P (⋃ t ∈ T, {ω | Fst T (X ω) σ θ q t} ∩ {ω | ¬ Slow (X ω) σ K t}) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) := by
  have h1 : ∀ t ∈ T, P ({ω | Fst T (X ω) σ θ q t} ∩ {ω | ¬ Slow (X ω) σ K t}) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P {ω | Fst T (X ω) σ θ q t} := fun t _ => by
    refine (measure_mono (inter_subset_inter_right _ fun ω hω => ?_)).trans ((H.bes hk3 hk4 hρ σ).rise hK ((H.upto t).fst T σ θ hq))
    simp only [mem_ofPred_eq, Slow] at hω
    push Not at hω
    obtain ⟨r, h1, h2, h3⟩ := hω
    exact ⟨r, h1, h2, h3.le⟩
  have hm : ∀ t, MeasurableSet {ω | Fst T (X ω) σ θ q t} := fun t => 𝓕.le t _ ((H.upto t).fst T σ θ hq)
  have hd : (T : Set ℝ≥0).PairwiseDisjoint fun t => {ω | Fst T (X ω) σ θ q t} := fun t ht t' ht' hne => by
    refine Set.disjoint_left.2 fun ω h2 h3 => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact h3.2 t ht h σ h2.1
    · exact h2.2 t' ht' h σ h3.1
  calc _ ≤ ∑ t ∈ T, P ({ω | Fst T (X ω) σ θ q t} ∩ {ω | ¬ Slow (X ω) σ K t}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ T, ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P {ω | Fst T (X ω) σ θ q t} := Finset.sum_le_sum h1
    _ = ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P (⋃ t ∈ T, {ω | Fst T (X ω) σ θ q t}) := by
      rw [← Finset.mul_sum, measure_biUnion_finset hd fun t _ => hm t]
    _ ≤ _ := mul_le_of_le_one_right zero_le prob_le_one

end

/-- **The bound on the space of paths.** -/
theorem law_bound (hk3 : 3 < k) (hk4 : k ≤ 4) (hρ : ρ = (k - 6) / 2) (T : Finset ℝ≥0) (θ : ℝ) {K : ℝ} (hK : 0 < K)
    {q : ℂ} (hq : 0 < q.im) : law k ρ {f | ∃ t ∈ T, ∃ σ, Fst T (sg f) σ θ q t ∧ ¬ Slow (sg f) σ K t} ≤ 2 * ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, X, hP, hXm, hX, H⟩ := exists_smp (k := k) (ρ := ρ) ⟨by linarith, hk4⟩ (by linarith)
  let E : Side → Set Sm := fun σ => ⋃ t ∈ T, {f | Fst T (sg f) σ θ q t} ∩ {f | ¬ Slow (sg f) σ K t}
  have hE : ∀ σ, law k ρ (E σ) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) := fun σ => by
    have hm : MeasurableSet (E σ) := Finset.measurableSet_biUnion _ fun t _ =>
      ((P288.upto t).fst T σ θ hq).inter (meas_slow P288.upto cont_gap σ K t).compl
    have hΨ : Measurable fun ω => (toPS 1 1 (X ω).toDrive : Sm) := meas_pr.comp hXm
    rw [law_eq hXm hX, Measure.map_apply hΨ hm]
    refine le_trans (measure_mono fun ω hω => ?_) (H.fst_bound hP hk3 hk4 hρ T θ hK hq σ)
    simp only [E, mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, H.sg_eq] at hω ⊢
    exact hω
  calc _ ≤ law k ρ (E .left ∪ E .right) := measure_mono fun f hf => by
        obtain ⟨t, ht, σ, h1, h2⟩ := hf
        cases σ
        · exact .inl (mem_iUnion₂.2 ⟨t, ht, h1, h2⟩)
        · exact .inr (mem_iUnion₂.2 ⟨t, ht, h1, h2⟩)
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (hE _) (hE _))
    _ = _ := (two_mul _).symm

end CriticalFK.P288
