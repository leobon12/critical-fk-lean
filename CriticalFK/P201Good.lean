import CriticalFK.P201Cells
import IGBlueprint.Lib.N34_4BdryTopo
import Mathlib.MeasureTheory.Measure.Prod

/-! P201: the regular layers form a measurable set, jointly with the window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- The clauses on the trace in `TwoValuedCoupling`. -/
def Reg (V : Window) (A : Layer) : Prop :=
  frontier (points V) ⊆ A.trace ∧ A.trace ⊆ closure (points V) ∧
    volume (A.trace ∩ points V) = 0 ∧ IsConnected (A.trace ∪ (points V)ᶜ)

theorem compact_fu {K : Set ℂ} (hK : IsCompact K) {O : Window} (h : K ⊆ O) :
    ∃ s : Finset ℕ, K ⊆ fu s ∧ fu s ≤ O := by
  obtain ⟨s, h1, h2, h3⟩ := exists_fu O
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => (fu (s k) : Set ℂ)) (fun k => (fu (s k)).isOpen)
    (by rw [h3]; exact h) (directed_of_isDirected_le fun i j hij => h1 hij)
  exact ⟨s k, hk, h2 k⟩

theorem meas_cpt {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {O : Window | K ⊆ points O} := by
  have e : {O : Window | K ⊆ points O} =
      ⋃ s : {s : Finset ℕ // K ⊆ fu s}, {O : Window | (fu s.1 : Set ℂ) ⊆ points O} := by
    ext O
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · intro h; obtain ⟨s, h1, h2⟩ := compact_fu hK h; exact ⟨s, h1, h2⟩
    · rintro ⟨s, h1, h2⟩; exact h1.trans h2
  rw [e]
  exact MeasurableSet.iUnion fun s : {s : Finset ℕ // K ⊆ fu s} => meas_sub (fu s.1).isOpen

theorem bl_bdd (n : ℕ) : Bornology.IsBounded (bl n : Set ℂ) := by
  unfold bl; exact Metric.isBounded_ball

theorem fu_bdd (s : Finset ℕ) : Bornology.IsBounded (fu s : Set ℂ) := by
  have : (fu s : Set ℂ) = ⋃ n ∈ s, (bl n : Set ℂ) := by
    ext z; simp only [mem_iUnion, exists_prop]; exact mem_fu
  rw [this]
  exact (Bornology.isBounded_biUnion_finset s).2 fun n _ => bl_bdd n

theorem connected_iff {O : Window} (hO : Bornology.IsBounded (O : Set ℂ)) :
    IsConnected (O : Set ℂ)ᶜ ↔
      ¬ ∃ s : Finset ℕ, frontier (fu s : Set ℂ) ⊆ O ∧ ¬ fu s ≤ O := by
  obtain ⟨R, hR0, hR⟩ := hO.subset_ball_lt 0 0
  have hE : IsPreconnected (Metric.closedBall (0 : ℂ) R)ᶜ :=
    Lib.N34_4.isPreconnected_compl_closedBall 0 hR0.le
  have hEne : ∀ R' : ℝ, ∃ z : ℂ, R' < ‖z‖ := fun R' => by
    refine ⟨((|R'| + 1 : ℝ) : ℂ), ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R']
  have hEO : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (O : Set ℂ)ᶜ :=
    compl_subset_compl.2 (hR.trans Metric.ball_subset_closedBall)
  constructor
  · rintro hc ⟨s, h1, h2⟩
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
    obtain ⟨R', hR'0, hR'⟩ := (fu_bdd s).subset_ball_lt 0 0
    obtain ⟨w, hw⟩ := hEne (max R R')
    have hw1 : w ∈ (O : Set ℂ)ᶜ := hEO fun h => by
      rw [Metric.mem_closedBall, dist_zero_right] at h; linarith [le_max_left R R']
    have hw2 : w ∈ (closure (fu s : Set ℂ))ᶜ := fun h => by
      have := closure_minimal (hR'.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall h
      rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [le_max_right R R']
    obtain ⟨v, hv, hv1, hv2⟩ := hc.isPreconnected _ _ (fu s).isOpen isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases h : y ∈ closure (fu s : Set ℂ)
        · left
          by_contra h'
          exact hy (h1 ⟨h, by rwa [(fu s).isOpen.interior_eq]⟩)
        · exact Or.inr h) ⟨z, hz', hz⟩ ⟨w, hw1, hw2⟩
    exact hv2 (subset_closure hv1)
  · intro h
    obtain ⟨w, hw⟩ := hEne R
    have hw1 : w ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := fun h => by
      rw [Metric.mem_closedBall, dist_zero_right] at h; linarith
    refine ⟨⟨w, hEO hw1⟩, ?_⟩
    rw [isPreconnected_closed_iff]
    -- the bounded part of a splitting is covered by a finite union
    have key : ∀ C D : Set ℂ, IsClosed C → IsClosed D → (O : Set ℂ)ᶜ ⊆ C ∪ D →
        ((O : Set ℂ)ᶜ ∩ D).Nonempty → (O : Set ℂ)ᶜ ∩ (C ∩ D) = ∅ →
        (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ C → False := by
      intro C D hC hD hCD hDne he hEC
      have hOc : IsClosed (O : Set ℂ)ᶜ := O.isOpen.isClosed_compl
      have hK : IsCompact ((O : Set ℂ)ᶜ ∩ D) := by
        have hsub : (O : Set ℂ)ᶜ ∩ D ⊆ Metric.closedBall (0 : ℂ) R := by
          intro z hz
          by_contra h'
          have : z ∈ (O : Set ℂ)ᶜ ∩ (C ∩ D) := ⟨hz.1, hEC h', hz.2⟩
          rw [he] at this; exact this
        exact Metric.isCompact_of_isClosed_isBounded (hOc.inter hD)
          (Metric.isBounded_closedBall.subset hsub)
      have hKo : (O : Set ℂ)ᶜ ∩ D ⊆ ((O : Set ℂ)ᶜ ∩ C)ᶜ := fun z hz h' => by
        have : z ∈ (O : Set ℂ)ᶜ ∩ (C ∩ D) := ⟨hz.1, h'.2, hz.2⟩
        rw [he] at this; exact this
      obtain ⟨L, hL, hKL, hLo⟩ := exists_compact_between hK (hOc.inter hC).isOpen_compl hKo
      obtain ⟨s, h1, h2⟩ := compact_fu hK (O := ⟨interior L, isOpen_interior⟩) hKL
      have h2' : (fu s : Set ℂ) ⊆ interior L := h2
      have h3 : closure (fu s : Set ℂ) ⊆ L := closure_minimal (h2'.trans interior_subset) hL.isClosed
      refine h ⟨s, fun z hz => ?_, fun h4 => ?_⟩
      · by_contra hzO
        rcases hCD hzO with h5 | h5
        · exact hLo (h3 hz.1) ⟨hzO, h5⟩
        · have : z ∈ (fu s : Set ℂ) := h1 ⟨hzO, h5⟩
          exact hz.2 (by rwa [(fu s).isOpen.interior_eq])
      · obtain ⟨z, hz1, hz2⟩ := hDne
        exact hz1 (h4 (h1 ⟨hz1, hz2⟩))
    intro C D hC hD hCD h1 h2
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [isPreconnected_closed_iff] at hE
    by_cases h3 : ((Metric.closedBall (0 : ℂ) R)ᶜ ∩ D).Nonempty
    · by_cases h4 : ((Metric.closedBall (0 : ℂ) R)ᶜ ∩ C).Nonempty
      · obtain ⟨z, hz, hz'⟩ := hE C D hC hD (hEO.trans hCD) h4 h3
        have : z ∈ (O : Set ℂ)ᶜ ∩ (C ∩ D) := ⟨hEO hz, hz'⟩
        rw [he] at this; exact this
      · refine key D C hD hC (by rwa [union_comm]) h1 (by rwa [inter_comm D C]) fun z hz => ?_
        rcases hCD (hEO hz) with h5 | h5
        · exact absurd ⟨z, hz, h5⟩ h4
        · exact h5
    · refine key C D hC hD hCD h2 he fun z hz => ?_
      rcases hCD (hEO hz) with h5 | h5
      · exact h5
      · exact absurd ⟨z, hz, h5⟩ h3

theorem meas_conn {U : Window} (hU : Bornology.IsBounded (points U)) :
    MeasurableSet {O : Window | O ≤ U ∧ IsConnected (O : Set ℂ)ᶜ} := by
  have h1 : MeasurableSet {O : Window | O ≤ U} := by
    have e : {O : Window | O ≤ U} =
        ⋂ n : {n : ℕ // ¬ bl n ≤ U}, {O : Window | (bl n.1 : Set ℂ) ⊆ points O}ᶜ := by
      ext O
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, mem_compl_iff]
      constructor
      · intro h n hn h'; exact hn (h'.trans h)
      · intro h z hz
        obtain ⟨n, h1, h2⟩ := exists_bl O.isOpen hz
        by_contra h3
        exact h n (fun h4 => h3 (h4 h1)) h2
    rw [e]
    exact MeasurableSet.iInter fun n : {n : ℕ // ¬ bl n ≤ U} => (meas_sub (bl n.1).isOpen).compl
  have e : {O : Window | O ≤ U ∧ IsConnected (O : Set ℂ)ᶜ} = {O : Window | O ≤ U} ∩
      (⋃ s : Finset ℕ, {O : Window | frontier (fu s : Set ℂ) ⊆ points O} ∩
        {O : Window | (fu s : Set ℂ) ⊆ points O}ᶜ)ᶜ := by
    ext O
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
    refine and_congr_right fun h => ?_
    rw [connected_iff (hU.subset h)]
    rfl
  rw [e]
  refine h1.inter (MeasurableSet.iUnion fun s => (meas_cpt ?_).inter (meas_sub (fu s).isOpen).compl).compl
  exact Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    ((fu_bdd s).closure.subset frontier_subset_closure)

theorem meas_meet (n : ℕ) : MeasurableSet {V : Window | ((bl n : Set ℂ) ∩ points V).Nonempty} := by
  have e : {V : Window | ((bl n : Set ℂ) ∩ points V).Nonempty} =
      ⋃ m : {m : ℕ // bl m ≤ bl n}, {V : Window | (bl m.1 : Set ℂ) ⊆ points V} := by
    ext V
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨z, h1, h2⟩
      obtain ⟨m, h3, h4⟩ := exists_bl ((bl n).isOpen.inter V.isOpen) (z := z) ⟨h1, h2⟩
      exact ⟨m, fun w hw => (h4 hw).1, fun w hw => (h4 hw).2⟩
    · rintro ⟨m, h1, h2⟩; exact ⟨ctr m, h1 (ctr_mem m), h2 (ctr_mem m)⟩
  rw [e]
  exact MeasurableSet.iUnion fun m : {m : ℕ // bl m ≤ bl n} => meas_sub (bl m.1).isOpen

theorem meas_fr : MeasurableSet {q : Window × Layer | frontier (points q.1) ⊆ q.2.trace} := by
  have hf : ∀ n, MeasurableSet {q : Window × Layer | ((bl n : Set ℂ) ∩ points q.1).Nonempty} :=
    fun n => measurable_fst (meas_meet n)
  have hs : ∀ n, MeasurableSet {q : Window × Layer | (bl n : Set ℂ) ⊆ points q.1} :=
    fun n => measurable_fst (meas_sub (bl n).isOpen)
  have ht : ∀ n, MeasurableSet {q : Window × Layer | (q.2.trace ∩ bl n).Nonempty} :=
    fun n => measurable_snd (meas_hit (bl n).isOpen)
  have e : {q : Window × Layer | frontier (points q.1) ⊆ q.2.trace} =
      ⋂ n, ({q : Window × Layer | ((bl n : Set ℂ) ∩ points q.1).Nonempty} ∩
        {q : Window × Layer | (bl n : Set ℂ) ⊆ points q.1}ᶜ)ᶜ ∪
        {q : Window × Layer | (q.2.trace ∩ bl n).Nonempty} := by
    ext ⟨V, A⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, not_and_or, not_not]
    constructor
    · intro h n
      by_cases h1 : ((bl n : Set ℂ) ∩ points V).Nonempty
      · by_cases h2 : (bl n : Set ℂ) ⊆ points V
        · exact Or.inl (Or.inr h2)
        · right
          by_contra h3
          refine h2 ((bl_conn n).subset_of_closure_inter_subset V.isOpen h1 fun z hz => ?_)
          by_contra h4
          exact h3 ⟨z, h ⟨hz.1, fun h5 => h4 (interior_subset h5)⟩, hz.2⟩
      · exact Or.inl (Or.inl h1)
    · intro h z hz
      have hA : closure A.trace = A.trace := A.closed.isClosed.closure_eq
      rw [← hA, mem_closure_iff]
      intro O hO hzO
      obtain ⟨n, h1, h2⟩ := exists_bl hO hzO
      have h3 : ((bl n : Set ℂ) ∩ points V).Nonempty :=
        mem_closure_iff.1 hz.1 _ (bl n).isOpen h1
      have h4 : ¬ (bl n : Set ℂ) ⊆ points V := fun h4 =>
        hz.2 (mem_interior_iff_mem_nhds.2 (V.isOpen.mem_nhds (h4 h1)))
      rcases h n with (h5 | h5) | ⟨w, h5, h6⟩
      · exact absurd h3 h5
      · exact absurd h5 h4
      · exact ⟨w, h2 h6, h5⟩
  rw [e]
  exact MeasurableSet.iInter fun n => ((hf n).inter (hs n).compl).compl.union (ht n)

theorem meas_incl : MeasurableSet {q : Window × Layer | q.2.trace ⊆ closure (points q.1)} := by
  have hf : ∀ n, MeasurableSet {q : Window × Layer | ((bl n : Set ℂ) ∩ points q.1).Nonempty} :=
    fun n => measurable_fst (meas_meet n)
  have hs : ∀ n, MeasurableSet {q : Window × Layer | (bl n : Set ℂ) ⊆ points q.1} :=
    fun n => measurable_fst (meas_sub (bl n).isOpen)
  have ht : ∀ n, MeasurableSet {q : Window × Layer | (q.2.trace ∩ bl n).Nonempty} :=
    fun n => measurable_snd (meas_hit (bl n).isOpen)
  have e : {q : Window × Layer | q.2.trace ⊆ closure (points q.1)} =
      ⋂ n, {q : Window × Layer | (q.2.trace ∩ bl n).Nonempty}ᶜ ∪
        {q : Window × Layer | ((bl n : Set ℂ) ∩ points q.1).Nonempty} := by
    ext ⟨V, A⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h n
      by_cases h1 : (A.trace ∩ bl n).Nonempty
      · obtain ⟨z, hz, hz'⟩ := h1
        exact Or.inr (mem_closure_iff.1 (h hz) _ (bl n).isOpen hz')
      · exact Or.inl h1
    · intro h z hz
      rw [mem_closure_iff]
      intro O hO hzO
      obtain ⟨n, h1, h2⟩ := exists_bl hO hzO
      rcases h n with h5 | ⟨w, h5, h6⟩
      · exact absurd ⟨z, hz, h1⟩ h5
      · exact ⟨w, h2 h5, h6⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (ht n).compl.union (hf n)

theorem meas_nul : MeasurableSet {q : Window × Layer | volume (q.2.trace ∩ points q.1) = 0} := by
  have h1 : MeasurableSet {q : (Window × Layer) × ℂ | q.2 ∈ q.1.1 ∧ q.2 ∉ off q.1.1 q.1.2} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) meas_mem2).inter
      (((meas_off.comp measurable_fst).prodMk measurable_snd) meas_mem2).compl
  have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) h1
  have e : ∀ q : Window × Layer, q.2.trace ∩ points q.1 =
      Prod.mk q ⁻¹' {q : (Window × Layer) × ℂ | q.2 ∈ q.1.1 ∧ q.2 ∉ off q.1.1 q.1.2} := by
    intro q; ext z
    show z ∈ q.2.trace ∧ z ∈ q.1 ↔ z ∈ q.1 ∧ ¬ (z ∈ q.1 ∧ z ∉ q.2.trace)
    tauto
  simp only [e]
  exact h2 (measurableSet_singleton 0)

/-- **Regular layers are a measurable event of the window and the layer.** -/
theorem meas_reg {U : Window} (hU : Bornology.IsBounded (points U)) :
    MeasurableSet {q : Window × Layer | q.1 ≤ U ∧ Reg q.1 q.2} := by
  have hs : ∀ n, MeasurableSet {q : Window × Layer | (bl n : Set ℂ) ⊆ points q.1} :=
    fun n => measurable_fst (meas_sub (bl n).isOpen)
  have m1 := meas_fr
  have m2 := meas_incl
  have m3 := meas_nul
  have m4 : MeasurableSet {q : Window × Layer | off q.1 q.2 ≤ U ∧
      IsConnected (off q.1 q.2 : Set ℂ)ᶜ} := meas_off (meas_conn hU)
  have m5 : MeasurableSet {q : Window × Layer | q.1 ≤ U} := by
    have e : {q : Window × Layer | q.1 ≤ U} =
        ⋂ n : {n : ℕ // ¬ bl n ≤ U}, {q : Window × Layer | (bl n.1 : Set ℂ) ⊆ points q.1}ᶜ := by
      ext ⟨O, A⟩
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, mem_compl_iff]
      constructor
      · intro h n hn h'; exact hn (h'.trans h)
      · intro h z hz
        obtain ⟨n, h1, h2⟩ := exists_bl O.isOpen hz
        by_contra h3
        exact h n (fun h4 => h3 (h4 h1)) h2
    rw [e]
    exact MeasurableSet.iInter fun n : {n : ℕ // ¬ bl n ≤ U} => (hs n.1).compl
  have e : {q : Window × Layer | q.1 ≤ U ∧ Reg q.1 q.2} = {q : Window × Layer | q.1 ≤ U} ∩
      ({q : Window × Layer | frontier (points q.1) ⊆ q.2.trace} ∩
      ({q : Window × Layer | q.2.trace ⊆ closure (points q.1)} ∩
      ({q : Window × Layer | volume (q.2.trace ∩ points q.1) = 0} ∩
      {q : Window × Layer | off q.1 q.2 ≤ U ∧ IsConnected (off q.1 q.2 : Set ℂ)ᶜ}))) := by
    ext ⟨V, A⟩
    have h1 : (off V A : Set ℂ)ᶜ = A.trace ∪ (points V)ᶜ := by
      ext z
      show ¬ (z ∈ points V ∧ z ∉ A.trace) ↔ z ∈ A.trace ∨ ¬ z ∈ points V
      tauto
    simp only [mem_ofPred_eq, mem_inter_iff, h1, Reg]
    constructor
    · rintro ⟨h, h2, h3, h4, h5⟩; exact ⟨h, h2, h3, h4, (off_le _ _).trans h, h5⟩
    · rintro ⟨h, h2, h3, h4, -, h5⟩; exact ⟨h, h2, h3, h4, h5⟩
  rw [e]
  exact m5.inter (m1.inter (m2.inter (m3.inter m4)))

end CriticalFK.P201
