import CriticalFK.P212Returns
import CriticalFK.P212Ordinary

/-! P212: E6.1, the root caller and the induction over the callers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

variable {V : Window}

theorem half_map (h1 : U6_1a) (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedMap V (c * heightGap) heightGap heightGap (halfLayer V c) :=
  (h1.2.1 V hV (c * heightGap) heightGap heightGap P202.heightGap_pos' P202.heightGap_pos'
    (by linarith)).1

theorem label_div {c l : ℝ} (h : l = c * heightGap - heightGap ∨ l = c * heightGap + heightGap) :
    l / heightGap = c - 1 ∨ l / heightGap = c + 1 := by
  have h0 := P202.heightGap_pos'
  rcases h with h | h
  · left; rw [h]; field_simp
  · right; rw [h]; field_simp

/-- The root caller. -/
theorem root_contain (h1 : U6_1a) (hD : D6_6_kernel) (hR : RimAvoidance) (hV : IsJordanWindow V)
    (c : ℝ) : ∀ᵐ k ∂gffLaw V (fun _ => c * heightGap), Contain c (rootNode V c k) := by
  have h0 := P202.heightGap_pos'
  have hVd := isDirichlet_of_jordan hV
  have := P202.isProbability_gff (P202.admissible_of_dirichlet hVd) (c * heightGap)
  have hF := half_map h1 hVd c
  have ht : ∀ᵐ k ∂gffLaw V (fun _ => c * heightGap), ∀ a, IsTerminal V c k a →
      closure (points (sweepNode V c k a).domain) ⊆ points V := by
    filter_upwards [(hD V hV c).2, hR V hV c] with k ha hb a hk
    obtain ⟨n, hn, he⟩ := ha.2.1 a hk
    rw [he]; exact hb n hn
  have hlab := (map_spec hF).1
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  let p : Layer → Fld V → Prop := fun A k => CellIndex V A i →
    (nextHalf c (cellNode V i (A, k)) j).present = true →
      (nextHalf c (cellNode V i (A, k)) j).mean = c →
        closure (points (nextHalf c (cellNode V i (A, k)) j).domain) ⊆ points V
  let pT : Layer → Fld V → Prop := fun A k => CellIndex V A i →
    (nextHalf c (cellNode V i (A, k)) j).present = true →
      (nextHalf c (cellNode V i (A, k)) j).mean = 2 * (A.label i / heightGap) - c →
        closure (points (nextHalf c (cellNode V i (A, k)) j).domain) ⊆ points V
  have hT : ∀ᵐ k ∂gffLaw V (fun _ => c * heightGap), pT (halfLayer V c k) k := by
    filter_upwards [ht, hlab] with k ha hb hi hp hm
    have hl := label_div (hb.2.2.2 i hi)
    have e := next_root c c k i hi (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
      (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
    have e2 : sweepNode V c k [i, j] = nextHalf c (cellNode V i (halfLayer V c k, k)) j := by
      rw [← e]; rfl
    have := ha [i, j] ⟨by rw [e2]; exact hp, ?_⟩
    · rwa [e2] at this
    · rw [e2]
      refine Bool.eq_false_iff.2 fun hact => ?_
      have hx := (of_decide_eq_true hact : _ ∧ _ ∧ _).2
      have hm' : (halfLayer (cellNode V i (halfLayer V c k, k)).domain
        (cellNode V i (halfLayer V c k, k)).mean (cellNode V i (halfLayer V c k, k)).field).label j /
          heightGap = 2 * ((halfLayer V c k).label i / heightGap) - c := hm
      rw [hm'] at hx
      rcases hl with h | h <;> rw [h] at hx
      · exact hx.1 (by ring)
      · exact hx.2 (by ring)
  have hmain : ∀ᵐ k ∂gffLaw V (fun _ => c * heightGap), p (halfLayer V c k) k := by
    refine up _ hF.1 ?_ ?_
    · have h2 := (mnode_cell (V := V) i).next h1.1 measurable_snd c j
      exact meas_imp ((P202.measurableSet_cellIndex i).preimage
        ((measurable_const (a := V)).prodMk measurable_fst))
        (meas_imp (meas_present h2) (meas_imp (meas_mean h2 c)
          (meas_closure_sub h2.dom measurable_const fun q => hV.2.subset (h2.le q))))
    · filter_upwards [down _ hF.1 hT, ae_cells hVd hF] with S hS hc
      by_cases hi : CellIndex V (halfLayer V c S) i
      swap
      · exact ae_of_all _ fun T h => absurd h hi
      obtain ⟨hW, -, hlaw⟩ := hc i hi
      set W := cell V (halfLayer V c S) i with hWdef
      set d := (halfLayer V c S).label i / heightGap with hd
      have hdl : (halfLayer V c S).label i = d * heightGap := by rw [hd]; field_simp
      rw [hdl] at hlaw
      have hr : Measurable (restrictField W : Fld V → Fld W) :=
        Lib.N2_3R.measurable_restrictField (P202.cell_le' _ _ _)
      have h2 := (mnode_root W d).next h1.1 measurable_id c j
      have hq : ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
          (nextHalf c (rootNode W d T) j).present = true →
          (nextHalf c (rootNode W d T) j).mean = 2 * d - c →
          closure (points (nextHalf c (rootNode W d T) j).domain) ⊆ points V := by
        rw [← hlaw]
        refine (ae_map_iff hr.aemeasurable ?_).2 (hS.mono fun T hT => hT hi)
        exact meas_imp (meas_present h2) (meas_imp (meas_mean h2 _)
          (meas_closure_sub h2.dom measurable_const fun q =>
            hV.2.subset ((h2.le q).trans (P202.cell_le' _ _ _))))
      have hq' := reflect_cell h1 hW d c j hq
      rw [← hlaw] at hq'
      exact (ae_of_ae_map hr.aemeasurable hq').mono fun T hT _ => hT
  filter_upwards [hmain, hlab] with k ha hb hp hm
  have hpar := P214.nextHalf_present_parent c (nextHalf c (rootNode V c k) i) j hp
  have hi : CellIndex V (halfLayer V c k) i := (of_decide_eq_true hpar.1 : _ ∧ _ ∧ _).2.2
  have hl := label_div (hb.2.2.2 i hi)
  have e := next_root c c k i hi (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
    (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
  have e2 : run c (rootNode V c k) [i, j] = nextHalf c (cellNode V i (halfLayer V c k, k)) j := by
    rw [← e]; rfl
  rw [e2] at hp hm ⊢
  exact ha hi hp hm

/-- All callers, by induction over the address. -/
theorem good_all (h1 : U6_1a) (hD : D6_6_kernel) (hR : RimAvoidance)
    (hJ : ∀ U : Window, IsJordanWindow U → ∀ c : ℝ, ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      ∀ n, CellIndex U (halfLayer U c h) n → IsJordanWindow (cell U (halfLayer U c h) n))
    (c : ℝ) (a : List ℕ) : ∀ V : Window, IsJordanWindow V → ∀ d : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Good c (rootNode V d k) a := by
  induction a with
  | nil =>
    intro V hV d
    by_cases hd : d = c
    · subst hd
      exact (root_contain h1 hD hR hV d).mono fun k hk _ _ _ => hk
    · exact ae_of_all _ fun k _ _ hm => absurd hm hd
  | cons i a ih =>
    intro V hV d
    have h0 := P202.heightGap_pos'
    have hVd := isDirichlet_of_jordan hV
    have := P202.isProbability_gff (P202.admissible_of_dirichlet hVd) (d * heightGap)
    have hF := half_map h1 hVd d
    have hmain : ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap),
        CellIndex V (halfLayer V d k) i → Good c (cellNode V i (halfLayer V d k, k)) a := by
      refine up (p := fun A k => CellIndex V A i → Good c (cellNode V i (A, k)) a) _ hF.1 ?_ ?_
      · exact meas_imp ((P202.measurableSet_cellIndex i).preimage
          ((measurable_const (a := V)).prodMk measurable_fst))
          (meas_good h1.1 measurable_snd hV.2 (mnode_cell i) c a)
      · filter_upwards [ae_cells hVd hF, hJ V hV d] with S hc hj
        by_cases hi : CellIndex V (halfLayer V d S) i
        swap
        · exact ae_of_all _ fun T h => absurd h hi
        obtain ⟨-, -, hlaw⟩ := hc i hi
        have hdl : (halfLayer V d S).label i =
            (halfLayer V d S).label i / heightGap * heightGap := by field_simp
        have h2 := ih _ (hj i hi) ((halfLayer V d S).label i / heightGap)
        rw [← hdl, ← hlaw] at h2
        exact (ae_of_ae_map (Lib.N2_3R.measurable_restrictField
          (P202.cell_le' _ _ _)).aemeasurable h2).mono fun T hT _ => hT
    filter_upwards [hmain] with k hk
    intro hp ha hm
    obtain ⟨h3, h4⟩ := run_live (N := nextHalf c (rootNode V d k) i) hp ha
    have h5 := (of_decide_eq_true h4 : _ ∧ _ ∧ _)
    have e := next_root c d k i h5.1.2.2 h5.2.1 h5.2.2
    have h6 := hk h5.1.2.2
    rw [← e] at h6
    exact h6 hp ha hm

/-- **E6.1**, p. 96, from the boundary avoidance of the full layer. From `D6_6_kernel` the terminal
identity and the value `c` at even callers are used, from `L6_5` the Jordan cells. -/
theorem E6_1_of_rim (h1 : U6_1a) (h2 : L6_5) (h3 : D6_6_kernel) (hR : RimAvoidance) : S10.E6_1 := by
  intro U hU c
  have hJ : ∀ U : Window, IsJordanWindow U → ∀ c : ℝ, ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      ∀ n, CellIndex U (halfLayer U c h) n → IsJordanWindow (cell U (halfLayer U c h) n) := by
    intro U hU c
    obtain ⟨x, y, hxy⟩ := exists_ordinary hU
    exact (h2.2.1.fixed hU c (fun _ => x) (fun _ => y) fun _ => hxy).mono fun h hh n hn =>
      (hh.2.2.1 n hn).1
  have hg := ae_all_iff.2 fun a => good_all h1 h3 hR hJ c a U hU c
  filter_upwards [hg, (h3 U hU c).2] with h ha hb a hev hp hact i j hp2 hm2
  have hm := hb.2.2 a hev hp hact
  have e : sweepNode U c h (a ++ [i, j]) = run c (run c (rootNode U c h) a) [i, j] :=
    run_concat c _ a [i, j]
  rw [e] at hp2 hm2 ⊢
  exact ha a hp hact hm i j hp2 hm2

end CriticalFK.P212
