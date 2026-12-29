import CriticalFK.P201Good

/-! P201: windows with a connected complement, bounded or with bounded complement: a Borel set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- Connected bounded complements are recognised by finite unions of basis balls. -/
theorem connected_iff' {O : Window} (hO : Bornology.IsBounded (O : Set ℂ)ᶜ) :
    IsConnected (O : Set ℂ)ᶜ ↔ (O : Set ℂ)ᶜ.Nonempty ∧
      ¬ ∃ s : Finset ℕ, frontier (fu s : Set ℂ) ⊆ O ∧ ¬ fu s ≤ O ∧ ¬ (fu s : Set ℂ)ᶜ ⊆ O := by
  have hOc : IsClosed (O : Set ℂ)ᶜ := O.isOpen.isClosed_compl
  constructor
  · refine fun hc => ⟨hc.nonempty, ?_⟩
    rintro ⟨s, h1, h2, h3⟩
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
    obtain ⟨w, hw, hw'⟩ := not_subset.1 h3
    have hd : ∀ y ∈ (O : Set ℂ)ᶜ, y ∉ fu s → y ∈ (closure (fu s : Set ℂ))ᶜ := fun y hy hy' h =>
      hy (h1 ⟨h, by rwa [(fu s).isOpen.interior_eq]⟩)
    obtain ⟨v, hv, hv1, hv2⟩ := hc.isPreconnected _ _ (fu s).isOpen isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases h : y ∈ fu s
        · exact Or.inl h
        · exact Or.inr (hd y hy h)) ⟨z, hz', hz⟩ ⟨w, hw', hd w hw' hw⟩
    exact hv2 (subset_closure hv1)
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rw [isPreconnected_closed_iff]
    intro C D hC hD hCD h1 h2
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hK : IsCompact ((O : Set ℂ)ᶜ ∩ D) :=
      Metric.isCompact_of_isClosed_isBounded (hOc.inter hD) (hO.subset inter_subset_left)
    have hKo : (O : Set ℂ)ᶜ ∩ D ⊆ ((O : Set ℂ)ᶜ ∩ C)ᶜ := fun z hz h' => by
      have : z ∈ (O : Set ℂ)ᶜ ∩ (C ∩ D) := ⟨hz.1, h'.2, hz.2⟩
      rw [he] at this; exact this
    obtain ⟨L, hL, hKL, hLo⟩ := exists_compact_between hK (hOc.inter hC).isOpen_compl hKo
    obtain ⟨s, h1', h2'⟩ := compact_fu hK (O := ⟨interior L, isOpen_interior⟩) hKL
    have h2'' : (fu s : Set ℂ) ⊆ interior L := h2'
    have h3 : closure (fu s : Set ℂ) ⊆ L := closure_minimal (h2''.trans interior_subset) hL.isClosed
    refine h ⟨s, fun z hz => ?_, fun h4 => ?_, fun h4 => ?_⟩
    · by_contra hzO
      rcases hCD hzO with h5 | h5
      · exact hLo (h3 hz.1) ⟨hzO, h5⟩
      · have : z ∈ (fu s : Set ℂ) := h1' ⟨hzO, h5⟩
        exact hz.2 (by rwa [(fu s).isOpen.interior_eq])
    · obtain ⟨z, hz1, hz2⟩ := h2
      exact hz1 (h4 (h1' ⟨hz1, hz2⟩))
    · obtain ⟨z, hz1, hz2⟩ := h1
      exact hz1 (h4 fun h5 => hLo (h3 (subset_closure h5)) ⟨hz1, hz2⟩)

theorem meas_closed {K : Set ℂ} (hK : IsClosed K) : MeasurableSet {O : Window | K ⊆ points O} := by
  have e : {O : Window | K ⊆ points O} = ⋂ n : ℕ, {O : Window | K ∩ Metric.closedBall 0 n ⊆ points O} := by
    ext O
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => inter_subset_left.trans h, fun h z hz => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact h n ⟨hz, by simpa using hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => meas_cpt ((isCompact_closedBall _ _).inter_left hK)

theorem bdd_iff {S : Set ℂ} : Bornology.IsBounded S ↔ ∃ n : ℕ, S ⊆ Metric.ball 0 n := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := h.subset_ball 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, hR.trans (Metric.ball_subset_ball hn)⟩
  · rintro ⟨n, h⟩; exact Metric.isBounded_ball.subset h

theorem meas_cobdd : MeasurableSet {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ} := by
  have e : {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ} =
      ⋃ n : ℕ, {O : Window | (Metric.ball (0 : ℂ) n)ᶜ ⊆ points O} := by
    ext O
    simp only [mem_ofPred_eq, mem_iUnion, bdd_iff]
    exact exists_congr fun n => compl_subset_comm
  rw [e]
  exact MeasurableSet.iUnion fun n => meas_closed Metric.isOpen_ball.isClosed_compl

/-- Windows with connected complement which are bounded or have a bounded complement. -/
def Ring (O : Window) : Prop := IsConnected (O : Set ℂ)ᶜ ∧
  (Bornology.IsBounded (O : Set ℂ) ∨ Bornology.IsBounded (O : Set ℂ)ᶜ)

/-- The ball about the origin as a window. -/
def nball (n : ℕ) : Window := ⟨Metric.ball 0 n, Metric.isOpen_ball⟩

theorem meas_ring1 : MeasurableSet {O : Window | Bornology.IsBounded (O : Set ℂ) ∧ IsConnected (O : Set ℂ)ᶜ} := by
  have e : {O : Window | Bornology.IsBounded (O : Set ℂ) ∧ IsConnected (O : Set ℂ)ᶜ} =
      ⋃ n : ℕ, {O : Window | O ≤ nball n ∧ IsConnected (O : Set ℂ)ᶜ} := by
    ext O
    simp only [mem_ofPred_eq, mem_iUnion, bdd_iff, ← exists_and_right]; rfl
  rw [e]
  exact MeasurableSet.iUnion fun n => meas_conn (U := nball n) Metric.isBounded_ball

theorem meas_ring2 : MeasurableSet {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ ∧ IsConnected (O : Set ℂ)ᶜ} := by
  have e : {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ ∧ IsConnected (O : Set ℂ)ᶜ} =
      {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ} ∩ ({O : Window | univ ⊆ points O}ᶜ ∩
      (⋃ s : Finset ℕ, {O : Window | frontier (fu s : Set ℂ) ⊆ points O} ∩
        ({O : Window | (fu s : Set ℂ) ⊆ points O}ᶜ ∩ {O : Window | (fu s : Set ℂ)ᶜ ⊆ points O}ᶜ))ᶜ) := by
    ext O
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
    refine and_congr_right fun h => ?_
    rw [connected_iff' h, nonempty_compl, Ne, ← univ_subset_iff]
    rfl
  rw [e]
  refine meas_cobdd.inter ((meas_closed isClosed_univ).compl.inter
    (MeasurableSet.iUnion fun s => (meas_closed isClosed_frontier).inter
      ((meas_sub (fu s).isOpen).compl.inter (meas_closed (fu s).isOpen.isClosed_compl).compl)).compl)

theorem meas_ring : MeasurableSet {O : Window | Ring O} := by
  have e : {O : Window | Ring O} =
      {O : Window | Bornology.IsBounded (O : Set ℂ) ∧ IsConnected (O : Set ℂ)ᶜ} ∪
      {O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ ∧ IsConnected (O : Set ℂ)ᶜ} := by
    ext O; simp only [mem_ofPred_eq, mem_union, Ring]; tauto
  rw [e]
  exact meas_ring1.union meas_ring2

end CriticalFK.P201
