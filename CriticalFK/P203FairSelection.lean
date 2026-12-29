import CriticalFK.P201Signs

/-! Fair labels after selecting finitely many cells from the unsigned layer.
The selector may depend on the whole trace. Its values are split into
countably many fibres before applying the fixed-index statement. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

theorem fair_selected_labels {U : Window} {c : ℝ}
    (hfair : S43.FairLabels U c) {n : ℕ}
    (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hBm : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k)) (ε : Fin n → Bool) :
    S43.signedLayerLaw U c {A | A ∈ B ∧
      ∀ k, A.label (I A k) = c + (if ε k then 2 else -2) * heightGap} =
      (1 / 2 : ℝ≥0∞) ^ n * S43.signedLayerLaw U c B := by
  let J (i : Fin n → ℕ) : Set Layer := {A | I A = i}
  let L (i : Fin n → ℕ) : Set Layer := {A | A ∈ B ∩ J i ∧
    ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * heightGap}
  have hJm (i : Fin n → ℕ) : MeasurableSet (J i) :=
    hIm (measurableSet_singleton i)
  have hLm (i : Fin n → ℕ) : MeasurableSet (L i) :=
    P201.fair_meas i ε (hBm.inter (hJm i))
  have hBJ : Pairwise (Function.onFun Disjoint fun i => B ∩ J i) := by
    intro i j hij
    exact disjoint_left.2 fun A hi hj => hij (hi.2.symm.trans hj.2)
  have hL : Pairwise (Function.onFun Disjoint L) := by
    intro i j hij
    exact (hBJ hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hB : B = ⋃ i, B ∩ J i := by
    ext A
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨I A, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hE : {A | A ∈ B ∧ ∀ k,
      A.label (I A k) = c + (if ε k then 2 else -2) * heightGap} = ⋃ i, L i := by
    ext A
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hA, he⟩
      exact ⟨I A, ⟨hA, rfl⟩, he⟩
    · rintro ⟨i, ⟨hA, hi⟩, he⟩
      exact ⟨hA, by simpa only [show I A = i from hi] using he⟩
  have hone (i : Fin n → ℕ) : S43.signedLayerLaw U c (L i) =
      (1 / 2 : ℝ≥0∞) ^ n * S43.signedLayerLaw U c (B ∩ J i) := by
    by_cases hi : Function.Injective i
    · apply hfair n i hi (B ∩ J i) (hBm.inter (hJm i))
      · intro A A' he
        exact and_congr (hBt A A' he) (by
          change I A = i ↔ I A' = i
          rw [hIt A A' he])
      · intro A hA k
        rw [← show I A = i from hA.2]
        exact hIa A hA.1 k
    · have hzero : B ∩ J i = ∅ := eq_empty_of_forall_notMem fun A hA => by
        apply hi
        rw [← show I A = i from hA.2]
        exact hIi A hA.1
      have hz : L i = ∅ := subset_empty_iff.1 (hzero ▸ fun A hA => hA.1)
      rw [hz, hzero, measure_empty, mul_zero]
  rw [hE, measure_iUnion hL hLm, hB,
    measure_iUnion hBJ (fun i => hBm.inter (hJm i)), ← ENNReal.tsum_mul_left]
  exact tsum_congr hone

/-- The observable sign is total even at inactive slots. Its law below is
asserted only on events where the selected slots really are cells. -/
def layerSign (c : ℝ) (A : Layer) (i : ℕ) : Bool := decide (c < A.label i)

theorem measurable_layerSign (c : ℝ) : Measurable (fun A : Layer => layerSign c A) := by
  apply measurable_pi_iff.2
  intro i
  exact P201.meas_dec (measurableSet_lt measurable_const (P201.meas_lab i))

theorem layerSign_iff {c a : ℝ} {ε : Bool}
    (ha : a = c - 2 * heightGap ∨ a = c + 2 * heightGap) :
    decide (c < a) = ε ↔ a = c + (if ε then 2 else -2) * heightGap := by
  have hg := heightGap_pos
  cases ε <;> rcases ha with rfl | rfl <;>
    simp [show ¬ c < c - 2 * heightGap by linarith,
      show c < c + 2 * heightGap by linarith] <;> linarith

theorem ae_layer_labelSteps {U : Window} (hU : IsDirichletDomain U) (c : ℝ) :
    ∀ᵐ A ∂S43.signedLayerLaw U c, ∀ i, CellIndex U A i →
      A.label i = c - 2 * heightGap ∨ A.label i = c + 2 * heightGap := by
  have hA := P201.two_map hU c
  have hP : MeasurableSet {A : Layer | ∀ i, CellIndex U A i →
      A.label i = c - 2 * heightGap ∨ A.label i = c + 2 * heightGap} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact (P201.meas_offR U (P201.meas_idx i)).imp
      (((P201.meas_lab i) (measurableSet_singleton _)).union
        ((P201.meas_lab i) (measurableSet_singleton _)))
  apply (ae_map_iff hA.1.aemeasurable hP).2
  exact (ae_of_ae_map (measurable_id.prodMk hA.1).aemeasurable hA.2.2.2.1).mono
    fun _ hh => hh.2.2.2

theorem measurable_selected_signs {n : ℕ} (c : ℝ)
    {I : Layer → Fin n → ℕ} (hI : Measurable I) :
    Measurable (fun A : Layer => fun k => layerSign c A (I A k)) := by
  apply measurable_pi_iff.2
  intro k
  exact P201.meas_diag (hI.eval (a := k))
    (fun i => (measurable_layerSign c).eval (a := i))

theorem fair_selected_signs {U : Window} (hU : IsDirichletDomain U) {c : ℝ}
    (hfair : S43.FairLabels U c) {n : ℕ}
    (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hBm : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k)) (ε : Fin n → Bool) :
    S43.signedLayerLaw U c {A | A ∈ B ∧ (fun k => layerSign c A (I A k)) = ε} =
      (1 / 2 : ℝ≥0∞) ^ n * S43.signedLayerLaw U c B := by
  rw [← fair_selected_labels hfair I hIm hIt hBm hBt hIi hIa ε]
  apply measure_congr
  filter_upwards [ae_layer_labelSteps hU c] with A hA
  apply propext
  refine and_congr_right fun hB => ?_
  rw [funext_iff]
  exact forall_congr' fun k => layerSign_iff (hA _ (hIa A hB k))

end CriticalFK.P203
