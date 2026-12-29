import CriticalFK.P209Plate
import CriticalFK.P201Cells
import CriticalFK.P170Span
import CriticalFK.P209Window
import CriticalFK.P209LiftLoc

/-! P209: the first layer of the parent, cut with the side of the wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The part of a layer in the side of a wall, with the loop of the wall. -/
def cutL (s : Side) (W : Wall) (A : Layer) (m : ℕ → ℝ) : Layer :=
  ⟨⟨pt ⁻¹' W.loop.trace ∪ (closure (points (sw s W)) ∩ A.trace),
    ((isClosed_trace _).preimage hcoe.continuous).union (isClosed_closure.inter A.closed.isClosed)⟩, m⟩

theorem cutL_trace (s : Side) (W : Wall) (A : Layer) (m : ℕ → ℝ) :
    (cutL s W A m).trace = pt ⁻¹' W.loop.trace ∪ (closure (points (sw s W)) ∩ A.trace) := rfl

theorem closure_sw (s : Side) (W : Wall) : closure (points (sw s W)) ⊆ points (sw s W) ∪ pt ⁻¹' W.loop.trace := by
  unfold sw
  split_ifs with h
  · show closure (∅ : Set ℂ) ⊆ _; rw [closure_empty]; exact empty_subset _
  · rw [points_component, comp_plane (isClosed_trace _)]
    have hO : IsOpen (pt ⁻¹' W.loop.trace)ᶜ := ((isClosed_trace _).preimage hcoe.continuous).isOpen_compl
    intro z hz
    by_cases hzT : z ∈ pt ⁻¹' W.loop.trace
    · exact Or.inr hzT
    · left
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn (show z ∈ _ from hzT))
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzT

theorem meets_open {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {W : Wall | (pt ⁻¹' W.loop.trace ∩ O).Nonempty} := by
  have e : {W : Wall | (pt ⁻¹' W.loop.trace ∩ O).Nonempty} =
      ⋃ i : {i : ℕ × ℕ // cB i ⊆ O}, {W : Wall | (W.loop.trace ∩ pt '' cB i.1).Nonempty} := by
    ext W
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨z, hz, hzO⟩
      obtain ⟨F, h1, h2⟩ := exists_fb (isCompact_singleton (x := z)) hO (singleton_subset_iff.2 hzO)
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h1 rfl)
      exact ⟨i, (subset_iUnion₂ (s := fun i (_ : i ∈ F) => cB i) i hi).trans h2, pt z, hz,
        mem_image_of_mem pt (ball_subset_closedBall hzi)⟩
    · rintro ⟨i, hi, _, hx, z, hz, rfl⟩
      exact ⟨z, hx, hi hz⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => measurable_loop (P170.measurableSet_meets
    ((isCompact_closedBall _ _).image hcoe.continuous))

/-- The cut is a measurable function. -/
theorem measurable_cutL (s : Side) {X : Type} [MeasurableSpace X] {W : X → Wall} {A : X → Layer} {m : X → ℕ → ℝ}
    (hW : Measurable W) (hA : Measurable A) (hm : Measurable m) : Measurable fun x => cutL s (W x) (A x) (m x) := by
  refine P201.meas_layer (fun n => ?_) fun n => (measurable_pi_apply n).comp hm
  obtain ⟨O, hOdef⟩ : ∃ O : Set ℂ, O = (P201.bl n : Set ℂ) := ⟨_, rfl⟩
  have hO : IsOpen O := by rw [hOdef]; exact (P201.bl n).isOpen
  rw [← hOdef]
  have e : {x | ((cutL s (W x) (A x) (m x)).trace ∩ O).Nonempty} =
      {x | (pt ⁻¹' (W x).loop.trace ∩ O).Nonempty} ∪ ⋃ i : {i : ℕ × ℕ // cB i ⊆ O},
        ({x | cB i.1 ⊆ points (sw s (W x))} ∩ {x | ((A x).trace ∩ qBall i.1).Nonempty}) := by
    ext x
    simp only [cutL_trace, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Subtype.exists]
    constructor
    · rintro ⟨z, hz | ⟨hz, hzA⟩, hzO⟩
      · exact Or.inl ⟨z, hz, hzO⟩
      · rcases closure_sw s (W x) hz with h | h
        · right
          obtain ⟨F, h1, h2⟩ := exists_fb (isCompact_singleton (x := z)) (hO.inter (sw s (W x)).isOpen)
            (singleton_subset_iff.2 ⟨hzO, h⟩)
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h1 rfl)
          have h3 := (subset_iUnion₂ (s := fun i (_ : i ∈ F) => cB i) i hi).trans h2
          exact ⟨i, h3.trans inter_subset_left, h3.trans inter_subset_right, z, hzA, hzi⟩
        · exact Or.inl ⟨z, h, hzO⟩
    · rintro (⟨z, hz, hzO⟩ | ⟨i, hi, h1, z, hzA, hzi⟩)
      · exact ⟨z, Or.inl hz, hzO⟩
      · have h2 : z ∈ cB i := ball_subset_closedBall hzi
        exact ⟨z, Or.inr ⟨subset_closure (h1 h2), hzA⟩, hi h2⟩
  rw [e]
  refine (hW (meets_open hO)).union (MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_)
  · exact hW (measurableSet_sub_sw s (isCompact_closedBall _ _))
  · exact hA (measurable_layer_hit isOpen_ball)

theorem closure_pre (A : Set Sph) (_ : IsOpen A) : pt ⁻¹' closure A = closure (pt ⁻¹' A) :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage hcoe.continuous A

section
variable {J : AuxiliaryField} (hJ : Nice J) {W P : Wall} (hW : Occurs (walls false J) W)
  (hP : Occurs (walls true J) P) {s t : Side} (hE : Enc (walls true J) W s P t)

/-- The cut layer of the field at the wall `W` with the parent `P`, normalised at `W`. -/
def ld (J : AuxiliaryField) (s t : Side) (W P : Wall) : Layer :=
  cutL s W (lyr J P t) fun n => layerMean (sideWindow P t) (lyr J P t) (rationalPoint n) + gap J W P

include hJ hW hP hE

theorem ld_mem {z : ℂ} : z ∈ (ld J s t W P).trace ↔ pt z ∈ closure (W.side s) \ hol (walls true J) P t := by
  have hWv := valid_of (hJ.valid false) hW
  have hPv := valid_of (hJ.valid true) hP
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  have h1 := enc_trace (hJ.valid true) hWv hP hE hNC
  have h2 := enc_sub (hJ.valid true) hWv hP hE
  unfold ld
  rw [cutL_trace, sw_eq hWv, points_sideWindow hWv, ← closure_pre _ (side_open hWv s), mem_union, mem_inter_iff,
    mem_trace hJ hP, (sides hWv s).closureA]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨Or.inr h, disjoint_left.1 h1 h⟩
    · exact ⟨h, h'.2⟩
  · rintro ⟨h | h, h'⟩
    · exact Or.inr ⟨Or.inl h, subset_closure (h2 h), h'⟩
    · exact Or.inl h

theorem ld_off : points (offL (sideWindow W s) (ld J s t W P)) = pt ⁻¹' (W.side s ∩ hol (walls true J) P t) := by
  have hWv := valid_of (hJ.valid false) hW
  ext z
  rw [points_offL, Set.mem_sdiff, ld_mem hJ hW hP hE, points_sideWindow hWv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by_contra fun h3 => h2 ⟨subset_closure h1, h3⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h3.2 h2⟩

theorem ld_valid : ValidLayer (sideWindow W s) (ld J s t W P) := by
  have hWv := valid_of (hJ.valid false) hW
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  have h1 := enc_trace (hJ.valid true) hWv hP hE hNC
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun n hn => ?_, fun z hz => exists_cell hz, fun n m hnm => ?_⟩
  · have h2 : z ∈ closure (points (sideWindow W s)) ∧ z ∉ points (sideWindow W s) := by
      rw [frontier, show interior (points (sideWindow W s)) = points (sideWindow W s) from (sideWindow W s).isOpen.interior_eq] at hz; exact hz
    rw [points_sideWindow hWv, ← closure_pre _ (side_open hWv s)] at h2
    have h3 : pt z ∈ closure (W.side s) := h2.1
    refine (ld_mem hJ hW hP hE).2 ⟨h3, ?_⟩
    rw [(sides hWv s).closureA] at h3
    exact disjoint_left.1 h1 (h3.resolve_left h2.2)
  · rw [points_sideWindow hWv, ← closure_pre _ (side_open hWv s)]
    exact ((ld_mem hJ hW hP hE).1 hz).1
  · rw [points_cell hn]
    exact isConnected_connectedComponentIn_iff.2 (by rw [← points_offL]; exact points_offL _ _ ▸ hn.1)
  · rw [disjoint_left]
    exact fun z hz hz' => hnm (cell_unique hz hz')

theorem ld_null : volume ((ld J s t W P).trace ∩ points (sideWindow W s)) = 0 := by
  have hWv := valid_of (hJ.valid false) hW
  have h2 := enc_sub (hJ.valid true) hWv hP hE
  refine measure_mono_null (fun z hz => ?_) (hJ.null true P hP t)
  have h3 := (ld_mem hJ hW hP hE).1 hz.1
  have h4 : pt z ∈ W.side s := by have := hz.2; rwa [points_sideWindow hWv] at this
  exact ⟨(mem_trace hJ hP t).2 ⟨subset_closure (h2 h4), h3.2⟩, (mem_side hJ hP t).2 (h2 h4)⟩

/-- The complement of the pieces inside the side is connected in the plane. -/
theorem ld_conn : IsConnected ((ld J s t W P).trace ∪ (points (sideWindow W s))ᶜ) := by
  have hWv := valid_of (hJ.valid false) hW
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  set H := hol (walls true J) P t with hH
  have hC := (hJ.side true P hP t).conn
  rw [points_off hJ hP] at hC
  have e : (ld J s t W P).trace ∪ (points (sideWindow W s))ᶜ = (pt ⁻¹' (W.side s ∩ H))ᶜ := by
    rw [← ld_off hJ hW hP hE, points_offL]
    ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_union, not_and_or, not_not]; exact or_comm
  rw [e]
  have hsub : (pt ⁻¹' H)ᶜ ⊆ (pt ⁻¹' (W.side s ∩ H))ᶜ := compl_subset_compl.2 (preimage_mono inter_subset_right)
  obtain ⟨x, hx⟩ := hC.nonempty
  refine ⟨⟨x, hsub hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  by_cases hyH : pt y ∈ H
  swap
  · exact ⟨_, hsub, hx, hyH, hC.isPreconnected⟩
  obtain ⟨V₀, u₀, hV₀, hy₀⟩ := id hyH
  obtain ⟨V, u, hV, hVs⟩ := exists_edge (hJ.valid true) hP hV₀
  have hVv := valid_of (hJ.valid true) hV.1.1
  have hyV := hVs hy₀
  have hopp : V.side u ⊆ W.side s.opp := by
    rcases enc_hole (hJ.valid true) hWv hP hE hNC hV.1 with h | h
    · exact absurd ⟨h hyV, hyH⟩ hy
    · exact h
  -- the closed piece
  have hc1 : IsPreconnected (closure (pt ⁻¹' V.side u)) := by
    have h2 : pt ⁻¹' V.side u = connectedComponentIn (pt ⁻¹' V.loop.trace)ᶜ y := by
      rw [← points_sideWindow hVv u, sideWindow_eq hVv hyV, points_component]
      exact comp_plane (isClosed_trace _) y
    rw [h2]; exact isPreconnected_connectedComponentIn.closure
  have hc2 : closure (pt ⁻¹' V.side u) = pt ⁻¹' (V.side u ∪ V.loop.trace) := by
    rw [← closure_pre _ (side_open hVv u), (sides hVv u).closureA]
  rw [hc2] at hc1
  obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w ∈ V.loop.trace := by
    obtain ⟨v, hv⟩ := (trace_connected hVv).nonempty
    cases v using OnePoint.rec with
    | infty => exact (hJ.noPole true V hV.1.1 hv).elim
    | coe z => exact ⟨z, hv⟩
  refine ⟨(pt ⁻¹' H)ᶜ ∪ pt ⁻¹' (V.side u ∪ V.loop.trace), union_subset hsub ?_, Or.inl hx, Or.inr (Or.inl hyV),
    hC.isPreconnected.union w (disjoint_left.1 hV.2 hw) (Or.inr hw) hc1⟩
  rintro z (hz | hz) ⟨h1, h2⟩
  · exact (sides hWv s).disj.le_bot ⟨h1, hopp hz⟩
  · exact hV.2.le_bot ⟨hz, h2⟩

theorem ld_label {n : ℕ} (hn : CellIndex (sideWindow W s) (ld J s t W P) n) :
    (ld J s t W P).label n = P.datum t + gap J W P - 2 * heightGap ∨
      (ld J s t W P).label n = P.datum t + gap J W P + 2 * heightGap := by
  have h1 : rationalPoint n ∈ pt ⁻¹' (W.side s ∩ hol (walls true J) P t) := by
    rw [← ld_off hJ hW hP hE, points_offL]; exact hn.1
  have h2 := label_values hJ hP t h1.2
  have h3 : (ld J s t W P).label n = layerMean (sideWindow P t) (lyr J P t) (rationalPoint n) + gap J W P := rfl
  rw [h3]
  rcases h2 with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- The two means differ by the gap. -/
theorem ld_mean {z : ℂ} (hz : pt z ∈ W.side s ∩ hol (walls true J) P t) :
    layerMean (sideWindow W s) (ld J s t W P) z = layerMean (sideWindow P t) (lyr J P t) z + gap J W P := by
  have h1 : z ∈ points (sideWindow W s) \ (ld J s t W P).trace := by
    rw [← points_offL, ld_off hJ hW hP hE]; exact hz
  obtain ⟨n, hn⟩ := exists_cell h1
  have hi := index_of_mem hn
  rw [layerMean_of_mem hn]
  show layerMean _ _ (rationalPoint n) + _ = _
  congr 1
  -- both points lie in one cell of the parent
  have hsub : points (cell (sideWindow W s) (ld J s t W P) n) ⊆ points (offL (sideWindow P t) (lyr J P t)) := by
    intro w hw
    have h2 : w ∈ points (offL (sideWindow W s) (ld J s t W P)) := cell_le _ _ _ hw
    rw [ld_off hJ hW hP hE] at h2
    rw [points_off hJ hP]; exact h2.2
  have hz2 : z ∈ points (sideWindow P t) \ (lyr J P t).trace := by rw [← points_offL]; exact hsub hn
  obtain ⟨i, hi'⟩ := exists_cell hz2
  have hii := index_of_mem hi'
  have hr : rationalPoint n ∈ points (cell (sideWindow P t) (lyr J P t) i) := by
    rw [points_cell hii] at hi' ⊢
    rw [connectedComponentIn_eq hi']
    rw [points_cell hi] at hn hsub
    refine (isPreconnected_connectedComponentIn (F := points (sideWindow W s) \ (ld J s t W P).trace)
      (x := rationalPoint n)).subset_connectedComponentIn hn (fun w hw => ?_) (mem_connectedComponentIn hi.1)
    rw [← points_offL]; exact hsub hw
  rw [layerMean_of_mem hi', layerMean_of_mem hr]
end

end CriticalFK.P209
