import CriticalFK.P223EdgeLaw
import CriticalFK.P214Event
import CriticalFK.P212Fibre
import CriticalFK.P201Cells
import CriticalFK.P201Dir

/-! P223: what holds for the first half-layer of every window holds for the layers of all live nodes; application:
no live node has a child which contains a neighbourhood of a rim point of the node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 P214

theorem outside_of_dirichlet {E : Window} (hE : IsDirichletDomain E) : Outside E := by
  rcases hE with h | h
  · obtain ⟨-, hb, hc⟩ := P201.dirichlet_iff1.1 h
    have hn : (points E)ᶜ.Nontrivial := by
      by_contra hn
      have hs := (not_nontrivial_iff.1 hn).finite.isBounded
      have := hb.union hs
      rw [union_compl_self] at this
      exact NormedSpace.unbounded_univ ℝ ℂ this
    obtain ⟨p, hp, q, hq, h⟩ := hn
    exact ⟨hc.isPreconnected, p, hp, q, hq, h⟩
  · obtain ⟨-, ⟨-, hc⟩, p, hp, q, hq, h⟩ := P201.dirichlet_iff2.1 h
    exact ⟨hc.isPreconnected, p, hp, q, hq, h⟩

/-- **All live nodes.** -/
theorem ev_null (h1 : U6_1a) {Z : Set (Window × Layer)} (hZ : MeasurableSet Z)
    (h0 : ∀ E, IsDirichletDomain E → ∀ m : ℝ, ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), (E, halfLayer E m h) ∉ Z) (c : ℝ) :
    ∀ n E, IsDirichletDomain E → ∀ m : ℝ, ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), h ∉ ev Z c n E m := by
  intro n
  induction n with
  | zero => intro E hE m; simp only [ev_zero]; exact h0 E hE m
  | succ n ih =>
    intro E hE m
    have hF := h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith)
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) := hF
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hE) (m * heightGap)
    have hs := famMeas_of h1
    have key : ∀ i, ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), (halfLayer E m T, T) ∉ restEv Z c n E i := by
      intro i
      refine P212.up (gffLaw E fun _ => m * heightGap) hF.1 (p := fun A T => (A, T) ∉ restEv Z c n E i)
        (measurable_restEv hs hZ c n E i).compl ?_
      filter_upwards [P212.ae_cells hE hF] with S hS
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨a1, -, a3⟩ := hS i hi
        have a4 := ih _ a1 ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← a3] at a4
        have a5 := ae_of_ae_map (P201.res_meas (P202.cell_le' E (halfLayer E m S) i)).aemeasurable a4
        exact a5.mono fun T hT h => hT h.2.2
      · exact ae_of_all _ fun T h => hi h.1
    filter_upwards [ae_all_iff.2 key] with T hT h
    obtain ⟨i, b1, b2, b3⟩ := (mem_ev_succ c n E m T).1 h
    exact hT i ⟨b1, b2, b3⟩

/-! ### Sets which touch the rim, in rational words -/

def RTouch (E K : Window) : Prop := ∀ k : ℕ, ∃ (q : ℕ) (ρ : ℚ), 0 < ρ ∧ (ρ : ℝ) < 1 / ((k : ℝ) + 1) ∧
  ball (rationalPoint q) (ρ : ℝ) ⊆ points K ∧ ¬ closedBall (rationalPoint q) (4 * (ρ : ℝ)) ⊆ points E

theorem RTouch.touch {E K : Window} (h : RTouch E K) : Touch E (points K) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨q, ρ, h1, h2, h3, h4⟩ := h k
  obtain ⟨y, hy, hyE⟩ := not_subset.1 h4
  exact ⟨_, ρ, by exact_mod_cast h1, h2.trans hk, h3, y, hyE, hy⟩

/-- The component with name `x` of the part of the window in a basic ball. -/
def piece (E : Window) (i x : ℕ) : Window := P201.cmp (E ⊓ P201.bl i) x

theorem piece_le (E : Window) (i x : ℕ) : piece E i x ≤ E := (P201.cmp_le _ _).trans inf_le_left

theorem measurable_piece (i x : ℕ) : Measurable fun E : Window => piece E i x :=
  (P201.meas_cmp x).comp (P201.meas_inf.comp (measurable_id.prodMk measurable_const))

theorem measurable_rtouch : MeasurableSet {q : Window × Window | RTouch q.1 q.2} := by
  have e : {q : Window × Window | RTouch q.1 q.2} = ⋂ k : ℕ, ⋃ (q : ℕ), ⋃ (ρ : ℚ),
      {W : Window × Window | 0 < ρ ∧ (ρ : ℝ) < 1 / ((k : ℝ) + 1)} ∩
        (Prod.snd ⁻¹' {W : Window | ball (rationalPoint q) (ρ : ℝ) ⊆ points W} ∩
          Prod.fst ⁻¹' {W : Window | closedBall (rationalPoint q) (4 * (ρ : ℝ)) ⊆ points W}ᶜ) := by
    ext ⟨E, K⟩
    simp only [RTouch, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, mem_compl_iff, and_assoc]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun ρ =>
    (MeasurableSet.const _).inter ((measurable_snd (P201.meas_sub isOpen_ball)).inter
      (measurable_fst (P201.meas_cpt (isCompact_closedBall _ _)).compl))

/-- A cell contains a piece which touches the rim. -/
def bad : Set (Window × Layer) :=
  {p | ∃ i x j : ℕ, RTouch p.1 (piece p.1 i x) ∧ CellIndex p.1 p.2 j ∧ piece p.1 i x ≤ cell p.1 p.2 j}

theorem measurable_bad : MeasurableSet bad := by
  have e : bad = ⋃ (i : ℕ), ⋃ (x : ℕ), ⋃ (j : ℕ), {p : Window × Layer | RTouch p.1 (piece p.1 i x)} ∩
      ({p : Window × Layer | CellIndex p.1 p.2 j} ∩ {p : Window × Layer | piece p.1 i x ≤ cell p.1 p.2 j}) := by
    ext p; simp only [bad, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun j => ?_
  have hp : Measurable fun p : Window × Layer => piece p.1 i x := (measurable_piece i x).comp measurable_fst
  refine ((measurable_fst.prodMk hp) measurable_rtouch).inter (MeasurableSet.inter ?_ ?_)
  · have : {p : Window × Layer | CellIndex p.1 p.2 j} = (fun p : Window × Layer => P201.off p.1 p.2) ⁻¹' {W | P201.idx W j} := by
      ext p; exact P201.cellIndex_iff _ _ _
    rw [this]; exact P201.meas_off (P201.meas_idx j)
  · have : {p : Window × Layer | piece p.1 i x ≤ cell p.1 p.2 j} =
        {p : Window × Layer | piece p.1 i x ⊓ cell p.1 p.2 j = piece p.1 i x} := by ext p; exact (inf_eq_left (a := piece p.1 i x) (b := cell p.1 p.2 j)).symm
    rw [this]
    have h2 := P201.meas_inf.comp (hp.prodMk (P201.meas_cell j))
    have e2 : {p : Window × Layer | piece p.1 i x ⊓ cell p.1 p.2 j = piece p.1 i x} =
        ⋂ k : ℕ, {p : Window × Layer | (P201.bl k : Set ℂ) ⊆ points (piece p.1 i x ⊓ cell p.1 p.2 j) ↔
          (P201.bl k : Set ℂ) ⊆ points (piece p.1 i x)} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h k; rw [h]
      · intro h
        apply TopologicalSpace.Opens.ext
        ext z
        constructor
        · intro hz
          obtain ⟨k, hk, hs⟩ := P201.exists_bl (piece p.1 i x ⊓ cell p.1 p.2 j).isOpen hz
          exact (h k).1 hs hk
        · intro hz
          obtain ⟨k, hk, hs⟩ := P201.exists_bl (piece p.1 i x).isOpen hz
          exact (h k).2 hs hk
    rw [e2]
    refine MeasurableSet.iInter fun k => ?_
    have s1 := h2 (P201.meas_sub (P201.bl k).isOpen)
    have s2 := hp (P201.meas_sub (P201.bl k).isOpen)
    exact (measurableSet_setOfPred.1 s1).iff (measurableSet_setOfPred.1 s2) |>.setOf

theorem bad_null (h1 : U6_1a) (E : Window) (hE : IsDirichletDomain E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), (E, halfLayer E m h) ∉ bad := by
  have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
    h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith)
  have hU := P202.admissible_of_dirichlet hE
  have key : ∀ i x : ℕ, RTouch E (piece E i x) → ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
      ∀ n, CellIndex E (halfLayer E m h) n → ¬ points (piece E i x) ⊆ points (cell E (halfLayer E m h) n) :=
    fun i x ht => no_big_cell hU (outside_of_dirichlet hE) (piece E i x).isOpen (piece_le E i x) ht.touch hF heightGap_pos heightGap_pos
  have key2 : ∀ i x : ℕ, ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), RTouch E (piece E i x) →
      ∀ n, CellIndex E (halfLayer E m h) n → ¬ points (piece E i x) ⊆ points (cell E (halfLayer E m h) n) := fun i x => by
    by_cases ht : RTouch E (piece E i x)
    · exact (key i x ht).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h ht
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key2 i)] with h hh
  rintro ⟨i, x, j, b1, b2, b3⟩
  exact hh i x b1 j b2 b3

end CriticalFK.P223
