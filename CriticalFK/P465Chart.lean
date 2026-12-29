import CriticalFK.P465Null
import CriticalFK.P201Core
import CriticalFK.P202Fibre
import InteractingSLE.Foundations.Complex.Kernel
import QuantumZipper.Proofs.Complex.KernelBasic

/-! P465: the charts of the cells of a regular layer are Borel functions of the layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P465
open S10
open S05 (componentChart firstProbe)
open SupercriticalConformalCovariance

/-- The first rational point of a cell gives its number. -/
theorem probe_cell {A : Layer} {i : ℕ} (hi : CellIndex dWin A i) : firstProbe (points (S10.cell dWin A i)) = i := by
  have hs : S05.rationalPoint i ∈ points (S10.cell dWin A i) := by
    rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).1 hi)]
    exact P201.self_cmp hi.1
  have h : ∃ n, S05.rationalPoint n ∈ points (S10.cell dWin A i) := ⟨i, hs⟩
  unfold firstProbe
  rw [dite_eq_left h]
  refine le_antisymm (Nat.find_min' h hs) (not_lt.1 fun hlt => ?_)
  have h1 : S05.rationalPoint (Nat.find h) ∈ points (S10.cell dWin A i) := Nat.find_spec h
  generalize Nat.find h = m at h1 hlt
  rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).1 hi)] at h1
  exact hi.2 _ hlt h1

/-- The chart of a region is its normalised Riemann map. -/
theorem chart_unique {U : Set ℂ} {F : ℂ → ℂ} (hF : IsConformalBijection F (Metric.ball 0 1) U)
    (h0 : F 0 = S05.rationalPoint (firstProbe U)) (h1 : 0 < deriv F 0) : EqOn F (componentChart U) (Metric.ball 0 1) := by
  have h2 := Complex.pos_iff.1 h1
  have h : ∃ f : ℂ → ℂ, S05.IsComponentChart U f ∧ f 0 = S05.rationalPoint (firstProbe U) ∧
      (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := ⟨F, ⟨hF.1, hF.2⟩, h0, h2.2.symm, h2.1⟩
  unfold componentChart
  rw [dite_eq_left h]
  obtain ⟨g1, g2, g3, g4⟩ := h.choose_spec
  refine EqOn.trans ?_ (P112.radial_ball _).symm
  exact QuantumZipper.CA.Kernel.eqOn_of_image_eq_of_deriv_pos hF.1 hF.2.injOn g1.1 g1.2.injOn
    (hF.2.image_eq.trans g1.2.image_eq.symm) (h0.trans g2.symm) h1 (Complex.pos_iff.2 ⟨g4, g3.symm⟩)

/-- A cell of a regular layer. -/
theorem cell_facts {A : Layer} (hA : P201.Reg dWin A) {i : ℕ} (hi : P201.idx (P201.off dWin A) i) :
    IsConnected (points (S10.cell dWin A i)) ∧ IsSimplyConnected (points (S10.cell dWin A i)) ∧
      S05.rationalPoint i ∈ points (S10.cell dWin A i) := by
  have e : S10.cell dWin A i = P201.cmp (P201.off dWin A) i := (P201.cell_eq _ _ _).trans (P201.cel_idx hi)
  have e' : S10.cell dWin A i = P201.cel (P201.off dWin A) i := P201.cell_eq _ _ _
  have hc : IsConnected (points (S10.cell dWin A i)) := by
    rw [e]; exact isConnected_connectedComponentIn_iff.2 hi.1
  have hbo : Bornology.IsBounded (P201.off dWin A : Set ℂ) := by
    have : Bornology.IsBounded (points dWin) := by rw [pts]; exact Metric.isBounded_ball
    exact this.subset (P201.off_le _ _)
  have h1 : (P201.off dWin A : Set ℂ)ᶜ = A.trace ∪ (points dWin)ᶜ := by
    ext z
    show ¬ (z ∈ points dWin ∧ z ∉ A.trace) ↔ z ∈ A.trace ∨ ¬ z ∈ points dWin
    tauto
  have h2 : IsConnected (points (S10.cell dWin A i))ᶜ := by
    rw [e']; exact P201.cel_compl hbo (by rw [h1]; exact hA.2.2.2) i
  have hb : Bornology.IsBounded (points (S10.cell dWin A i)) := by rw [e']; exact hbo.subset (P201.cel_le _ _)
  refine ⟨hc, ?_, by rw [e]; exact P201.self_cmp hi.1⟩
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded (S10.cell dWin A i).isOpen hc fun b hb' h => ?_
  have h3 := (h.subset (h2.isPreconnected.subset_connectedComponentIn hb' Subset.rfl)).union hb
  rw [compl_union_self] at h3
  exact NormedSpace.unbounded_univ ℝ ℂ h3

theorem cell_in (A : Layer) (i : ℕ) : points (S10.cell dWin A i) ⊆ IGBlueprint.D := by
  rw [← pts, P201.cell_eq]; exact (P201.cel_le _ _).trans (P201.off_le _ _)

theorem cell_ne (A : Layer) (i : ℕ) : points (S10.cell dWin A i) ≠ univ := fun e => by
  have h1 := (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : ℂ) 1)).subset (cell_in A i)
  rw [e] at h1; exact NormedSpace.unbounded_univ ℝ ℂ h1

theorem cell_meas (i : ℕ) (K : Set ℂ) (hK : IsCompact K) : MeasurableSet {A : Layer | K ⊆ points (S10.cell dWin A i)} := by
  have mc : Measurable fun A : Layer => S10.cell dWin A i := by
    simp only [P201.cell_eq]; exact (P201.meas_cel i).comp P201.meas_offU
  exact mc (P201.meas_cpt hK)

/-- One cell. -/
theorem chart_one {G : Set Layer} (mG : MeasurableSet G) (hG : ∀ A ∈ G, P201.Reg dWin A) (i : ℕ) : ∃ χ : Layer → ℂ → ℂ,
      (∀ A, DifferentiableOn ℂ (χ A) (points dWin) ∧ InjOn (χ A) (points dWin) ∧ MapsTo (χ A) (points dWin) (points dWin)) ∧
      (∀ z ∈ points dWin, Measurable fun A => χ A z) ∧
      ∀ A ∈ G, CellIndex dWin A i → IsConformalBijection (χ A) (points dWin) (points (S10.cell dWin A i)) ∧
        EqOn (χ A) (componentChart (points (S10.cell dWin A i))) (points dWin) := by
  let Gi : Set Layer := G ∩ {A | P201.idx (P201.off dWin A) i}
  have mGi : MeasurableSet Gi := mG.inter (P201.meas_offU (P201.meas_idx i))
  have hf : ∀ A : Gi, _ := fun A => cell_facts (hG _ A.2.1) A.2.2
  obtain ⟨F, hF, hFm, -⟩ := InteractingSLE.exists_measurable_normalizedRiemannMap
    (U := fun A : Gi => points (S10.cell dWin A.1 i)) (a := S05.rationalPoint i) (fun A => (S10.cell dWin A.1 i).isOpen)
    (fun A => (hf A).1) (fun A => (hf A).2.1)
    (fun A => cell_ne A.1 i) (fun A => (hf A).2.2) (fun c r => measurable_subtype_coe (cell_meas i _ (isCompact_closedBall c r)))
  have hD' : points dWin = Metric.ball 0 1 := pts
  refine ⟨fun A => if h : A ∈ Gi then F ⟨A, h⟩ else id, fun A => ?_, fun z hz => ?_, fun A hA hi => ?_⟩
  · by_cases h : A ∈ Gi
    · simp only [h, dite_true]
      obtain ⟨h1, -, -⟩ := hF ⟨A, h⟩
      rw [hD']
      exact ⟨h1.1, h1.2.injOn, h1.2.mapsTo.mono_right (cell_in A i)⟩
    · simp only [h, dite_false]
      exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  · have e : (fun A => (if h : A ∈ Gi then F ⟨A, h⟩ else id) z) = fun A => if h : A ∈ Gi then F ⟨A, h⟩ z else z := by
      funext A; split_ifs <;> rfl
    rw [e]
    exact Measurable.dite (hFm z (by rw [← hD']; exact hz)) measurable_const mGi
  · have h : A ∈ Gi := ⟨hA, hi⟩
    simp only [h, dite_true]
    obtain ⟨h1, h2, h3⟩ := hF ⟨A, h⟩
    rw [hD']
    exact ⟨⟨h1.1, h1.2⟩, chart_unique ⟨h1.1, h1.2⟩ (by rw [probe_cell hi]; exact h2) h3⟩

/-- **The charts**, for the layers of a Borel set of regular ones. -/
theorem chart_family {G : Set Layer} (mG : MeasurableSet G) (hG : ∀ A ∈ G, P201.Reg dWin A) : ∃ χ : ℕ → Layer → ℂ → ℂ,
    (∀ i A, DifferentiableOn ℂ (χ i A) (points dWin) ∧ InjOn (χ i A) (points dWin) ∧ MapsTo (χ i A) (points dWin) (points dWin)) ∧
    (∀ i, ∀ z ∈ points dWin, Measurable fun A => χ i A z) ∧
    ∀ i, ∀ A ∈ G, CellIndex dWin A i → IsConformalBijection (χ i A) (points dWin) (points (S10.cell dWin A i)) ∧
      EqOn (χ i A) (componentChart (points (S10.cell dWin A i))) (points dWin) := by
  choose χ h1 h2 h3 using fun i => chart_one mG hG i
  exact ⟨χ, h1, h2, h3⟩

end CriticalFK.P465
