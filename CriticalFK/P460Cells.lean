import CriticalFK.P460Loops
import CriticalFK.P460Descent

/-! P460: the cells of the layer are the final nodes of the tree, with closures. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (toRound)
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr S10

/-! ### The chart of the closed disk -/

/-- `dsk` on the closed half-plane of the sphere. -/
def dS (z : Sph) : ℂ := toRound (dilation (1 / 2) z)

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num

theorem dil_pt (z : ℂ) : dilation (1 / 2) (pt z) = pt (((1 / 2 : ℝ) : ℂ) * z) := rfl

theorem dil_half : MapsTo (dilation (1 / 2)) half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨((1 / 2 : ℝ) : ℂ) * z, ?_, rfl⟩
  have h : 0 < z.im := hz
  show 0 < (((1 / 2 : ℝ) : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; positivity

theorem dil_cont : Continuous (dilation (1 / 2)) := Lib.N17_2Rev.continuous_dilation half_pos'

theorem dil_cl : MapsTo (dilation (1 / 2)) (closure half) (closure half) := fun x hx =>
  (closure_mono (image_subset_iff.2 dil_half) : closure (dilation (1 / 2) '' half) ⊆ closure half)
    (dil_cont.continuousOn.image_closure ⟨x, hx, rfl⟩)

theorem dil_inj : Function.Injective (dilation (1 / 2)) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe z => induction y using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe w =>
      have h1 : ((1 / 2 : ℝ) : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * w := OnePoint.coe_injective h
      rw [mul_left_cancel₀ (by norm_num) h1]

theorem dS_cont : ContinuousOn dS (closure half) :=
  Lib.N5_3Fin.continuousOn_toRound.comp dil_cont.continuousOn dil_cl

theorem dS_inj : InjOn dS (closure half) := fun x hx y hy h =>
  dil_inj (Lib.N5_3Fin.injOn_toRound (dil_cl hx) (dil_cl hy) h)

theorem dS_ball {z : Sph} (hz : z ∈ half) : dS z ∈ ball (0 : ℂ) 1 := Lib.N5_3Fin.toRound_mem_ball (dil_half hz)

theorem dS_pt {z : ℂ} (hz : z ∈ H) : dS (pt z) = dsk z := by
  have hz' : 0 < z.im := hz
  have hw : dS (pt z) ∈ points dWin := P88.mem_disk.2 (mem_ball_zero_iff.1 (dS_ball ⟨z, hz, rfl⟩))
  refine toHalf_onto.2.injOn hw (dsk_mem hz) ?_
  rw [toHalf_dsk hz]
  have h0 : z + 2 * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have e : dS (pt z) = (z - 2 * Complex.I) / (z + 2 * Complex.I) := by
    show QuantumZipper.CA.cayley (((1 / 2 : ℝ) : ℂ) * z) = _
    unfold QuantumZipper.CA.cayley
    have h1 : ((1 / 2 : ℝ) : ℂ) * z + Complex.I ≠ 0 := fun h => h0 (by
      push_cast at h; linear_combination 2 * h)
    rw [div_eq_div_iff h1 h0]; push_cast; ring
  rw [e]; exact S44.toHalf_inv h0

theorem dS_sphere {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) : dS z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (Lib.N5_3Fin.norm_toRound (dil_cl hz)) (not_lt.1 fun h => hn ?_)
  have hw : dS z ∈ points dWin := P88.mem_disk.2 h
  have h1 : S44.toHalf (dS z) ∈ H := toHalf_onto.2.mapsTo hw
  have h2 : dS (pt (S44.toHalf (dS z))) = dS z := by rw [dS_pt h1, dsk_toHalf hw]
  rw [← dS_inj (subset_closure ⟨_, h1, rfl⟩) hz h2]
  exact ⟨_, h1, rfl⟩

theorem dS_closure {D : Set ℂ} (hD : D ⊆ H) : closure (dsk '' D) = dS '' closure (pt '' D) := by
  have h1 : pt '' D ⊆ closure half := (image_mono hD).trans subset_closure
  have h2 : closure (pt '' D) ⊆ closure half := closure_minimal h1 isClosed_closure
  have e : dsk '' D = dS '' (pt '' D) := by
    rw [image_image]; exact image_congr fun z hz => (dS_pt (hD hz)).symm
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (e ▸ image_mono subset_closure) ?_
    exact (isClosed_closure.isCompact.image_of_continuousOn (dS_cont.mono h2)).isClosed
  · rw [e]; exact (dS_cont.mono h2).image_closure

/-! ### The closed cell of a node -/

theorem gd_half {f : SphereMap} (hf : Gd f) : f '' half = pt '' V f := by
  unfold V; rw [image_image]
  show f '' (pt '' H) = _
  rw [image_image]
  exact image_congr fun z hz => (hf.coe hz).2

theorem gd_closure {f : SphereMap} (hf : Gd f) : f '' closure half = closure (pt '' V f) := by
  rw [← gd_half hf]
  exact Subset.antisymm hf.cont.image_closure (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hf.cont).isClosed)

theorem CC_eq (ν : Nd) (ω : Om) : CC ν ω = closure (pt '' V (TT.ch ν ω)) := gd_closure (tt_ok.gd ν ω)

theorem lf_disj {ω : Om} {ν ν' : Nd} (h : Lf ω ν) (h' : Lf ω ν') (hne : ν ≠ ν') :
    Disjoint (V (TT.ch ν ω)) (V (TT.ch ν' ω)) :=
  disjoint_left.2 fun _ hz hz' => hne (tt_ok.bd_eq h h' hz hz')

theorem H_conn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected

theorem V_conn {f : SphereMap} (hf : Gd f) : IsPreconnected (V f) :=
  H_conn.image _ hf.diff.continuousOn

/-- The cell of the layer at a point of a final cell. -/
theorem comp_eq {ω : Om} {ν : Nd} (h : Lf ω ν) {x : ℂ} (hx : x ∈ dsk '' V (TT.ch ν ω)) :
    connectedComponentIn (dsk '' RR ω) x = dsk '' V (TT.ch ν ω) := by
  have hs : ∀ ν, V (TT.ch ν ω) ⊆ H := fun ν => (tt_ok.gd ν ω).V_sub
  have ho : ∀ {D : Set ℂ}, IsOpen D → D ⊆ H → IsOpen (dsk '' D) := fun hD hDH => image_open hdsk hD hDH
  set W : Set ℂ := ⋃ μ, ⋃ _ : Lf ω μ ∧ μ ≠ ν, V (TT.ch μ ω) with hW
  have hWs : W ⊆ H := iUnion_subset fun μ => iUnion_subset fun _ => hs μ
  have hWo : IsOpen W := isOpen_iUnion fun μ => isOpen_iUnion fun _ => (tt_ok.gd μ ω).V_open
  have hsub : V (TT.ch ν ω) ⊆ RR ω := fun z hz => mem_iUnion₂.2 ⟨ν, h, hz⟩
  have hd : Disjoint (dsk '' V (TT.ch ν ω)) (dsk '' W) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have : b = a := hdsk.2.injOn (hWs hb) (hs ν ha) e
    subst this
    obtain ⟨μ, hμ, hb'⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (lf_disj h hμ.1 (Ne.symm hμ.2)) ha hb'
  refine Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho (tt_ok.gd ν ω).V_open (hs ν))
      (ho hWo hWs) hd ?_ ⟨x, mem_connectedComponentIn (image_mono hsub hx), hx⟩
    refine (connectedComponentIn_subset _ _).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨μ, hμ, hz'⟩ := mem_iUnion₂.1 hz
    by_cases e : μ = ν
    · left; exact ⟨z, e ▸ hz', rfl⟩
    · right; exact ⟨z, mem_iUnion₂.2 ⟨μ, ⟨hμ, e⟩, hz'⟩, rfl⟩
  · exact ((V_conn (tt_ok.gd ν ω)).image _ (hdsk.1.continuousOn.mono (hs ν))).subset_connectedComponentIn hx
      (image_mono hsub)

theorem LL_off (ω : Om) : points dWin \ (LL ω).trace = dsk '' RR ω :=
  mkL_off hdsk (tt_rgn.op ω) (tt_rgn.sub ω)

theorem index_congr {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    CellIndex dWin A n ↔ CellIndex dWin B n := by unfold CellIndex rawCell; rw [h]

theorem raw_cell {A : Layer} {n : ℕ} (hn : CellIndex dWin A n) :
    points (cell dWin A n) = connectedComponentIn (points dWin \ A.trace) (rationalPoint n) := by
  unfold cell
  rw [ite_eq_left hn]
  have ho : IsOpen (rawCell dWin A n) := (dWin.isOpen.sdiff A.closed.isClosed).connectedComponentIn
  exact ho.interior_eq

/-- **A cell is a final node.** -/
theorem cell_node {ω : Om} {h : HField} (hm : Mate ω h) {n : ℕ} (hn : CellIndex dWin (S44.loopLayer h) n) :
    ∃ ν, Lf ω ν ∧ points (cell dWin (S44.loopLayer h) n) = dsk '' V (TT.ch ν ω) ∧
      (S44.loopLayer h).label n = (ty0 p0 ν).x := by
  have hn' : CellIndex dWin (LL ω) n := (index_congr hm.trace n).2 hn
  have h1 := index_mem hdsk (tt_rgn.op ω) (tt_rgn.sub ω) hn'
  obtain ⟨⟨z, hz, e⟩, h2⟩ := h1
  obtain ⟨ν, hν, hz'⟩ := mem_iUnion₂.1 hz
  refine ⟨ν, hν, ?_, ?_⟩
  · rw [raw_cell hn, ← hm.trace, LL_off]
    exact comp_eq hν ⟨z, hz', e⟩
  · rw [← hm.label n hn', show (LL ω).label n = 0 + FF ω (ig dsk (rationalPoint n)) from
      mkL_label hdsk (tt_rgn.op ω) (tt_rgn.sub ω) n hn', ← e, ig_left hdsk (tt_rgn.sub ω hz), zero_add,
      show FF ω z = (TT.vl ν).1 from tt_ok.vf_eq (by rw [cl_eq hν]; exact hz'), vl_leaf hν]

/-- **A final node is a cell.** -/
theorem node_cell {ω : Om} {h : HField} (hm : Mate ω h) {ν : Nd} (hν : Lf ω ν) :
    ∃ n, CellIndex dWin (S44.loopLayer h) n ∧
      points (cell dWin (S44.loopLayer h) n) = dsk '' V (TT.ch ν ω) := by
  have hz : localCoord (TT.ch ν ω) Complex.I ∈ V (TT.ch ν ω) := ⟨_, show 0 < Complex.I.im by simp, rfl⟩
  have hx : dsk (localCoord (TT.ch ν ω) Complex.I) ∈ dsk '' RR ω :=
    ⟨_, mem_iUnion₂.2 ⟨ν, hν, hz⟩, rfl⟩
  rw [← LL_off, hm.trace] at hx
  obtain ⟨n, hn⟩ := P202.exists_cell hx
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, ?_⟩
  have h1 := raw_cell hi
  rw [h1] at hn
  rw [h1, connectedComponentIn_eq hn, ← hm.trace, LL_off]
  exact comp_eq hν ⟨_, hz, rfl⟩

theorem fill_node {h : HField} {n : ℕ} {ω : Om} {ν : Nd}
    (he : points (cell dWin (S44.loopLayer h) n) = dsk '' V (TT.ch ν ω)) :
    S44.filling h n = V (TT.ch ν ω) := by
  unfold S44.filling; rw [he]; exact toHalf_image (tt_ok.gd ν ω).V_sub

theorem closure_node {h : HField} {n : ℕ} {ω : Om} {ν : Nd}
    (he : points (cell dWin (S44.loopLayer h) n) = dsk '' V (TT.ch ν ω)) :
    closure (points (cell dWin (S44.loopLayer h) n)) = dS '' CC ν ω := by
  rw [he, dS_closure (tt_ok.gd ν ω).V_sub, CC_eq]

end CriticalFK.P460
