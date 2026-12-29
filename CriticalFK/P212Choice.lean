import CriticalFK.P212Contact

/-! P212: in the root caller the cells of the full layer of a return touch the return only at the rim
of the first half-cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- For almost every field every live half-cell of the root is separated. -/
theorem sep_nodes (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) {U : Window} (hU : IsJordanWindow U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ i, (sweepNode U c h [i]).present = true →
      (sweepNode U c h [i]).active = true → Sep c (sweepNode U c h [i]) := by
  have hk := (P211.D6_6_kernel_of h1 h2 U hU c).2
  have hkeep : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a, (run c (rootNode U c h) a).present = true →
      (run c (rootNode U c h) a).active = true → Keeps (run c (rootNode U c h) a) := by
    refine ae_all_iff.2 fun a => nodes_all h1 (jordan_cells h3) c Keeps
      (fun Ω _ V h N hh _ hN => meas_keeps h1.1 hh hN) (fun V hV d => ?_) a U hU c
    exact (map_spec (full_map h1 (isDirichlet_of_jordan hV) d)).1.mono fun k hk => hk.1.2.1
  filter_upwards [hk, hkeep, full_disjoint h1 hU c,
    h2 U hU c _ Measure.AbsolutelyContinuous.rfl, P211.nodes_good (c := c) h1.1 (P211.dw_of_jordan hU)]
    with h ha hb hd he hg i hp hact j k l hjp hjm hkp hkm hl
  have ej : nextHalf c (sweepNode U c h [i]) j = sweepNode U c h [i, j] := rfl
  have ek : nextHalf c (sweepNode U c h [i]) k = sweepNode U c h [i, k] := rfl
  rw [ej] at hjp hjm hl ⊢
  rw [ek] at hkp hkm ⊢
  set C := sweepNode U c h [i, j] with hC
  have hja : C.active = true := by
    have h5 := (of_decide_eq_true hjp : _ ∧ _ ∧ _)
    have hm : (halfLayer (sweepNode U c h [i]).domain (sweepNode U c h [i]).mean
      (sweepNode U c h [i]).field).label j / heightGap = c := hjm
    refine decide_eq_true (⟨h5, ?_, ?_⟩ : _ ∧ _ ∧ _) <;>
      · show (halfLayer (sweepNode U c h [i]).domain (sweepNode U c h [i]).mean
          (sweepNode U c h [i]).field).label j / heightGap ≠ _
        rw [hm]; intro h; linarith
  -- the other child is terminal
  have hkt : IsTerminal U c h [i, k] := by
    refine ⟨hkp, Bool.eq_false_iff.2 fun hka => ?_⟩
    have := ha.2.2 [i, k] (by simp) hkp hka
    exact hkm this
  obtain ⟨n, hn, hnd⟩ := ha.2.1 _ hkt
  have hdis : Disjoint (points C.domain) (points (sweepNode U c h [i, k]).domain) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have := P214.sweepNode_address_unique U c h [i, j] [i, k] rfl hjp hkp z hz hz'
    rw [this] at hC
    exact hkm (hC ▸ hjm)
  -- the layer of the root inside the return
  have hin : points C.domain ∩ (fullLayer U c h).trace ⊆ (FL C).trace := by
    rintro z ⟨hz, hzT⟩
    by_contra hzn
    have hO : IsOpen (points C.domain \ (FL C).trace) := C.domain.isOpen.sdiff (FL C).closed.isClosed
    have hCi : points C.domain ⊆ points (sweepNode U c h [i]).domain := P214.nextHalf_domain_subset _ _ _
    have hzO : z ∈ points C.domain \ (FL C).trace := ⟨hz, hzn⟩
    have hdraw : Disjoint (points C.domain \ (FL C).trace) (drawnHalfLayers U c h 2) := by
      refine P211.closure_disj hO (disjoint_union_right.2 ⟨?_, ?_⟩)
      · refine disjoint_left.2 fun w hw hw' => (mem_fr.1 hw').2 ?_
        exact P214.sweepNode_domain_subset_root U c h [i, j] hw.1
      · refine disjoint_iUnion_right.2 fun e => disjoint_iUnion_right.2 fun hel =>
          disjoint_iUnion_right.2 fun hea => disjoint_left.2 fun w hw hw' => ?_
        match e, hel, hea, hw' with
        | [], _, _, hw' =>
          exact (P214.cell_subset _ _ _ (hCi hw.1)).2 hw'
        | [i'], _, hea, hw' =>
          by_cases hii : i' = i
          · subst hii; exact (P214.cell_subset _ _ _ hw.1).2 hw'
          · have hal : h ∈ P211.alv U c [i'] := hea
            have h7 := (hg [i'] hal).2.closure
            rw [P211.rec', ite_eq_left hal, P211.dom, ite_eq_left hal] at h7
            refine disjoint_left.1 (P211.closure_disj (sweepNode U c h [i]).domain.isOpen
              (disjoint_left.2 fun v hv hv' => hii ?_)) (hCi hw.1) (h7 hw')
            have := P214.sweepNode_address_unique U c h [i'] [i] rfl hea.1 hp v hv' hv
            simpa using this
        | _ :: _ :: _, hel, _, _ => simp only [List.length_cons] at hel; omega
    have hfull : Disjoint (points C.domain \ (FL C).trace) (completedHalfLayers U c h 2) := by
      refine P211.closure_disj hO (disjoint_union_right.2 ⟨hdraw, ?_⟩)
      refine disjoint_iUnion_right.2 fun e => disjoint_iUnion_right.2 fun hel =>
        disjoint_iUnion_right.2 fun hea => disjoint_left.2 fun w hw hw' => ?_
      by_cases hee : e = [i, j]
      · subst hee; exact hw.2 hw'
      · refine disjoint_left.1 (P211.closure_disj C.domain.isOpen
          (disjoint_left.2 fun v hv hv' => hee ?_)) hw.1 (hb e hea.1 hea.2 hw')
        exact P214.sweepNode_address_unique U c h e [i, j] hel hea.1 hjp v hv' hv
    have := he.2.1 1
    rw [mul_one] at this
    rw [← this] at hzT
    exact disjoint_left.1 hfull hzO hzT
  -- the cell of the return lies in a cell of the root
  set K := cell C.domain (FL C) l with hK
  have hq := P211.cell_nonempty hl
  have hKs : points K ⊆ points U \ (fullLayer U c h).trace := fun z hz => by
    have h8 := P214.cell_subset _ _ _ hz
    exact ⟨P214.sweepNode_domain_subset_root U c h [i, j] h8.1, fun ht => h8.2 (hin ⟨h8.1, ht⟩)⟩
  obtain ⟨m, hm⟩ := P202.exists_cell (hKs hq)
  have hmi := P202.index_of_mem hm
  have hKm : points K ⊆ points (cell U (fullLayer U c h) m) := by
    have h9 := (P211.cell_preconn C.domain (FL C) l).subset_connectedComponentIn hq hKs
    rw [P202.points_cell hmi] at hm ⊢
    rwa [connectedComponentIn_eq hm]
  have hnm : n ≠ m := fun hc => by
    subst hc
    refine disjoint_left.1 hdis (P214.cell_subset _ _ _ hq).1 ?_
    rw [hnd]; exact hm
  rw [hnd]
  exact (hd n m hn hmi hnm).mono_right (closure_mono hKm)

/-- A first half-cell with an almost surely separated fresh field. -/
theorem exists_first (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) {U : Window} (hU : IsJordanWindow U) (c : ℝ) :
    ∃ W d, IsJordanWindow W ∧ (d = c - 1 ∨ d = c + 1) ∧
      ∀ᵐ R ∂gffLaw W (fun _ => d * heightGap), Sep c (rootNode W d R) := by
  have h0 := P202.heightGap_pos'
  have hUd := isDirichlet_of_jordan hU
  have := P202.isProbability_gff (P202.admissible_of_dirichlet hUd) (c * heightGap)
  have hF := half_map h1 hUd c
  have hs : ∀ᵐ k ∂gffLaw U (fun _ => c * heightGap), ∀ i, CellIndex U (halfLayer U c k) i →
      Sep c (cellNode U i (halfLayer U c k, k)) := by
    filter_upwards [sep_nodes h1 h2 h3 hU c, (map_spec hF).1] with k ha hb i hi
    have hl := label_div (hb.2.2.2 i hi)
    have e := next_root c c k i hi (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
      (by rcases hl with h | h <;> rw [h] <;> intro h <;> linarith)
    have e2 : sweepNode U c k [i] = cellNode U i (halfLayer U c k, k) := by rw [← e]; rfl
    have := ha i (by rw [e2]; rfl) (by rw [e2]; rfl)
    rwa [e2] at this
  obtain ⟨S, hS, hc, hj, hb⟩ := ((down (p := fun A k => ∀ i, CellIndex U A i → Sep c (cellNode U i (A, k)))
    _ hF.1 hs).and ((ae_cells hUd hF).and ((jordan_cells h3 U hU c).and (map_spec hF).1))).exists
  -- the first layer has a cell
  obtain ⟨z, hz⟩ : (points U \ (halfLayer U c S).trace).Nonempty := by
    obtain ⟨n, hn⟩ : (points U).Nonempty := by
      obtain ⟨x, y, hxy⟩ := exists_ordinary hU
      by_contra hne
      have : onSphere U = ∅ := by rw [onSphere, not_nonempty_iff_eq_empty.1 hne, image_empty]
      have h4 := hxy.1
      rw [this, frontier_empty] at h4
      exact h4
    by_contra hne
    have h5 : points U ⊆ (halfLayer U c S).trace ∩ points U := fun z hz => by
      refine ⟨?_, hz⟩
      by_contra h; exact hne ⟨z, hz, h⟩
    exact (U.isOpen.measure_pos volume ⟨n, hn⟩).ne' (measure_mono_null h5 hb.2.1)
  obtain ⟨i, hzi⟩ := P202.exists_cell hz
  have hi := P202.index_of_mem hzi
  obtain ⟨-, hlab, hlaw⟩ := hc i hi
  set W := cell U (halfLayer U c S) i with hW
  set d := (halfLayer U c S).label i / heightGap with hd
  have hdl : (halfLayer U c S).label i = d * heightGap := by rw [hd]; field_simp
  refine ⟨W, d, hj i hi, label_div hlab, ?_⟩
  rw [hdl] at hlaw
  rw [← hlaw]
  have hr : Measurable (restrictField W : Fld U → Fld W) :=
    Lib.N2_3R.measurable_restrictField (P202.cell_le' _ _ _)
  refine (ae_map_iff hr.aemeasurable ?_).2 (hS.mono fun T hT => hT i hi)
  exact meas_sep h1.1 measurable_id (hj i hi).2 (mnode_root W d) c

end CriticalFK.P212
