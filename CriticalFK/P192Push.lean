import CriticalFK.S09DefsCouplings
import Mathlib.Probability.Kernel.CondDistrib

/-! P192: couplings which are good along a sequence, with weights for the first marginals.
The goodness relation is not assumed measurable. An almost sure property passes to an image
law because the source space is standard Borel (conditional law on the fibres). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192

/-- Images of almost sure properties, without measurability of the property. -/
theorem ae_map_push {W V : Type*} [MeasurableSpace W] [StandardBorelSpace W] [MeasurableSpace V]
    [MeasurableEq V] {R : Measure W} [IsFiniteMeasure R] {Φ : W → V} (hΦ : Measurable Φ)
    {P : V → Prop} (h : ∀ᵐ w ∂R, P (Φ w)) : ∀ᵐ v ∂R.map Φ, P v := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : R = 0 := Measure.eq_zero_of_isEmpty R
    simp [this]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hB : MeasurableSet {q : V × W | q.2 ∉ N ∧ Φ q.2 = q.1} :=
    (measurable_snd hNm.compl).inter
      (measurableSet_eq_fun (hΦ.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ q ∂R.map (fun w => (Φ w, w)), q.2 ∉ N ∧ Φ q.2 = q.1 := by
    refine (ae_map_iff (hΦ.prodMk measurable_id).aemeasurable hB).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with w hw using ⟨hw, rfl⟩
  have h2 : R.map (fun w => (Φ w, w)) = (R.map Φ) ⊗ₘ condDistrib id Φ R :=
    (compProd_map_condDistrib (μ := R) (X := Φ) (Y := id) hΦ.aemeasurable
      measurable_id.aemeasurable).symm
  rw [h2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with v hv
  obtain ⟨w, hw, hwv⟩ := hv.exists
  by_contra hc
  exact hw (hN (by change ¬ P (Φ w); rwa [hwv]))

abbrev Rec (E F : Type) := (ℕ → E) × F × (ℕ → ℝ≥0∞)

/-- A coupling with the full second marginal. The weight with index j is the part of the
coupling which keeps its place under the j-th first law; the weights tend to one. -/
structure Along {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (μ : ℕ → Measure E)
    (ν : Measure F) (good : (ℕ → E) → F → Prop) (d : ℕ → ℕ) (R : Measure (Rec E F)) : Prop where
  right : R.map (fun w => w.2.1) = ν
  le_one : ∀ᵐ w ∂R, ∀ j, w.2.2 j ≤ 1
  left : ∀ j, (R.withDensity (fun w => w.2.2 j)).map (fun w => w.1 j) ≤ μ (d j)
  keep : ∀ᵐ w ∂R, Tendsto w.2.2 atTop (𝓝 1)
  good : ∀ᵐ w ∂R, good w.1 w.2.1

/-- Goodness is a property of the tail, and passes to subsequences. -/
def TailGood {E F : Type} (good : (ℕ → E) → F → Prop) : Prop :=
  ∀ x y, good x y → ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
    ∀ x' : ℕ → E, (∀ᶠ j in atTop, x' j = x (t j)) → good x' y

variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]
  [StandardBorelSpace F] {μ : ℕ → Measure E} {ν : Measure F} {good : (ℕ → E) → F → Prop}

omit [StandardBorelSpace E] [StandardBorelSpace F] in
theorem Along.finite [IsFiniteMeasure ν] {d : ℕ → ℕ} {R : Measure (Rec E F)}
    (h : Along μ ν good d R) : IsFiniteMeasure R := by
  refine ⟨?_⟩
  have e := congrArg (fun m => m univ) h.right
  rw [Measure.map_apply measurable_snd.fst MeasurableSet.univ, preimage_univ] at e
  exact e ▸ measure_lt_top ν univ

theorem Along.reindex [IsFiniteMeasure ν] (hg : TailGood good) {d d' t : ℕ → ℕ}
    (ht : Tendsto t atTop atTop) (hd : ∀ᶠ j in atTop, d' j = d (t j))
    {R : Measure (Rec E F)} (h : Along μ ν good d R) : ∃ R', Along μ ν good d' R' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have := h.finite
  let Φ : Rec E F → Rec E F := fun w =>
    (fun j => w.1 (t j), w.2.1, fun j => if N ≤ j then w.2.2 (t j) else 0)
  have hΦ : Measurable Φ := by
    refine (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (Measurable.of_eval fun j => ?_))
    by_cases hj : N ≤ j
    · simp only [hj, ite_true]
      exact (measurable_pi_apply (t j)).comp measurable_snd.snd
    · simp only [hj, ite_false]
      exact measurable_const
  refine ⟨R.map Φ, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Measure.map_map measurable_snd.fst hΦ]; exact h.right
  · refine ae_map_push hΦ (h.le_one.mono fun w hw j => ?_)
    change (if N ≤ j then w.2.2 (t j) else 0) ≤ 1
    split_ifs
    · exact hw _
    · exact zero_le_one
  · intro j
    have hm : Measurable (fun w : Rec E F => w.2.2 j) := (measurable_pi_apply j).comp measurable_snd.snd
    have hm' : Measurable (fun w : Rec E F => w.1 j) := (measurable_pi_apply j).comp measurable_fst
    have e : (R.map Φ).withDensity (fun w => w.2.2 j) =
        (R.withDensity (fun w => (Φ w).2.2 j)).map Φ := by
      ext A hA
      rw [withDensity_apply _ hA, Measure.map_apply hΦ hA, withDensity_apply _ (hΦ hA),
        setLIntegral_map hA hm hΦ]
    rw [e, Measure.map_map hm' hΦ]
    by_cases hj : N ≤ j
    · rw [hN j hj]
      have : (fun w : Rec E F => (Φ w).2.2 j) = fun w => w.2.2 (t j) := by
        funext w; exact ite_eq_left hj
      rw [this]
      exact h.left (t j)
    · have : (fun w : Rec E F => (Φ w).2.2 j) = 0 := by
        funext w; exact ite_eq_right hj
      rw [this, withDensity_zero, Measure.map_zero]
      exact Measure.zero_le _
  · refine ae_map_push hΦ (h.keep.mono fun w hw => ?_)
    refine (hw.comp ht).congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (ite_eq_left hj).symm
  · exact ae_map_push hΦ (h.good.mono fun w hw => hg _ _ hw t ht _ (Eventually.of_forall fun _ => rfl))

end CriticalFK.P192
