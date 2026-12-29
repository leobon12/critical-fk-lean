import CriticalFK.P1077Defs
import CriticalFK.P209SideOk
import CriticalFK.P202SideSmall
import CriticalFK.P38HeightShift

/-! P1110: the means of the cells of the first layer are read from the field, in every integer
shift of the field, on each side of a fixed wall. Only the S43 form of the two-valued sets is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1110
open S10 P202
open P209 (Tame Reads measurableSet_tame measurableSet_reads reads_ae restrict_read)

/-- `P209.fibre_reads` from the measurable family of two-valued sets alone. -/
theorem fibre_reads (ha : S43.U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    ∀ᵐ h ∂gffLaw V fun _ => c, ∀ i, CellIndex V (tv V c h) i → Tame (cell V (tv V c h) i) →
      Reads (cell V (tv V c h) i) h ((tv V c h).label i) := by
  have hg := heightGap_pos'
  have hT : TwoValuedMap V c (2 * heightGap) (2 * heightGap) (tv V c) :=
    ha.1.1 V hV c _ _ (by linarith) (by linarith) (by linarith)
  have hP : TwoValuedCoupling V c (2 * heightGap) (2 * heightGap) (pairLaw V c) := hT.2
  have := hP.1
  have hm : Measurable fun h : Fld V => (h, tv V c h) := measurable_id.prodMk hT.1
  let E : Set (Layer × Fld V) := {q | ∀ i, CellIndex V q.1 i → Tame (cell V q.1 i) →
    Reads (cell V q.1 i) q.2 (q.1.label i)}
  have hc : ∀ i, Measurable fun q : Layer × Fld V => cell V q.1 i := fun i =>
    (measurable_cell i).comp ((measurable_const (a := V)).prodMk measurable_fst)
  have hE : MeasurableSet E := by
    have e : E = ⋂ i, {q : Layer × Fld V | CellIndex V q.1 i}ᶜ ∪ ({q | Tame (cell V q.1 i)}ᶜ ∪
        {q | Reads (cell V q.1 i) q.2 (q.1.label i)}) := by
      ext q
      simp only [E, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun i => (meas_index V i).compl.union
      (((hc i) measurableSet_tame).compl.union
        ((((hc i).prodMk measurable_snd).prodMk ((measurable_label_apply i).comp measurable_fst))
          (measurableSet_reads V)))
  have h1 : ∀ᵐ x ∂pairLaw V c, ∀ᵐ h ∂fibre V (pairLaw V c) x.2, (x.2, h) ∈ E := by
    filter_upwards [hP.2.2.1, ae_bounded_trace hV hP,
      fibre_cell (admissible_of_dirichlet hV) hP] with x hx hb hf
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : CellIndex V x.2 i
    · by_cases ht : Tame (cell V x.2 i)
      · exact (reads_ae (cell_le' V x.2 i)
          (admissible_of_dirichlet (dirichlet_cell hV hx.2.2.1 hb hi)) ht (hf i hi)).mono
            fun _ h _ _ => h
      · exact ae_of_all _ fun _ _ h => absurd h ht
    · exact ae_of_all _ fun _ h => absurd h hi
  have h2 : ∀ᵐ A ∂(pairLaw V c).map Prod.snd, ∀ᵐ h ∂fibre V (pairLaw V c) A, (A, h) ∈ E := by
    have hs : MeasurableSet {A : Layer | ∀ᵐ h ∂fibre V (pairLaw V c) A, (A, h) ∈ E} := by
      have hk := Kernel.measurable_kernel_prodMk_left (κ := fibre V (pairLaw V c)) hE.compl
      exact hk (measurableSet_singleton 0)
    exact (ae_map_iff measurable_snd.aemeasurable hs).2 h1
  have h3 := Measure.ae_compProd_of_ae_ae hE h2
  rw [fibre_joint] at h3
  exact ae_of_ae_map hm.aemeasurable (ae_of_ae_map measurable_swap.aemeasurable h3)

/-- The whole-plane field with all heights raised by `d`. -/
def up (d : ℝ) (k : PlaneField) : PlaneField := P38.fieldHeightEquiv ⊤ d k

theorem measurable_up (d : ℝ) : Measurable (up d) := (P38.fieldHeightEquiv ⊤ d).measurable

theorem up_apply (d : ℝ) (k : PlaneField) (φ : PlaneTest) : up d k φ = k φ + d * mass φ :=
  P38.fieldHeightEquiv_apply ⊤ d k φ

theorem restrict_up (U : Window) (d : ℝ) (k : PlaneField) :
    restrictField U (up d k) = P38.fieldHeightEquiv U d (restrictField U k) := by
  refine Lib.N25_2Pin.fld_ext fun φ => ?_
  rw [P38.fieldHeightEquiv_apply, Lib.N2_3R.restrictField_apply le_top,
    Lib.N2_3R.restrictField_apply le_top, up_apply]
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ :=
    Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans (le_top : U ≤ ⊤))
  unfold mass
  rw [e]

/-- The first layer on a side, after raising the field and its boundary value by `d`. -/
def layUp (s : Side) (d : ℝ) (x : S10.Wall × PlaneField) : Layer :=
  firstLayer ⊤ (sw s x.1, x.1.datum s + d, up d x.2)

theorem layUp_eq {s : Side} {W : S10.Wall} (hW : W.Valid) (d : ℝ) (h : PlaneField) :
    layUp s d (W, h) =
      tv (sideWindow W s) (W.datum s + d) (restrictField (sideWindow W s) (up d h)) := by
  unfold layUp
  rw [firstLayer_of_le (U := ⊤) (p := (sw s W, W.datum s + d, up d h)) le_top]
  show twoValued (sw s W) _ _ _ (restrictField (sw s W) (up d h)) = _
  rw [sw_eq hW]

theorem measurable_layUp (ha : S43.U6_1a) (s : Side) (d : ℝ) : Measurable (layUp s d) :=
  (measurable_firstLayer ha.1 ⊤).comp (((measurable_sw s).comp measurable_fst).prodMk
    ((((measurable_datum s).comp measurable_fst).add_const d).prodMk
      ((measurable_up d).comp measurable_snd)))

/-- Measurability of the reading of all cells, for random windows, layers and fields. -/
theorem measurableSet_reading {α : Type} [MeasurableSpace α] {U : α → Window} {A : α → Layer}
    {k : α → PlaneField} (hU : Measurable U) (hA : Measurable A) (hk : Measurable k) :
    MeasurableSet {x | ∀ i, CellIndex (U x) (A x) i → Tame (cell (U x) (A x) i) →
      Reads (cell (U x) (A x) i) (k x) ((A x).label i)} := by
  have hc : ∀ i, Measurable fun x => cell (U x) (A x) i := fun i => P209.meas_cell hU hA i
  have hi : ∀ i, MeasurableSet {x | CellIndex (U x) (A x) i} := fun i =>
    (hU.prodMk hA) (measurableSet_cellIndex i)
  have hl : ∀ i, Measurable fun x => (A x).label i := fun i => (measurable_label_apply i).comp hA
  have hr : ∀ i, MeasurableSet {x | Reads (cell (U x) (A x) i) (k x) ((A x).label i)} := fun i =>
    (((hc i).prodMk hk).prodMk (hl i)) (measurableSet_reads ⊤)
  have ht : ∀ i, MeasurableSet {x | Tame (cell (U x) (A x) i)} := fun i =>
    (hc i) measurableSet_tame
  simp only [imp_iff_not_or, ofPred_forall]
  exact MeasurableSet.iInter fun i => (hi i).compl.union ((ht i).compl.union (hr i))

/-- The good event for the cells. -/
def cellEvent (s : Side) (d : ℝ) : Set (S10.Wall × PlaneField) :=
  {x | ∀ i, CellIndex (sw s x.1) (layUp s d x) i → Tame (cell (sw s x.1) (layUp s d x) i) →
    Reads (cell (sw s x.1) (layUp s d x) i) (up d x.2) ((layUp s d x).label i)}

theorem measurableSet_cellEvent (ha : S43.U6_1a) (s : Side) (d : ℝ) :
    MeasurableSet (cellEvent s d) :=
  measurableSet_reading (U := fun x : S10.Wall × PlaneField => sw s x.1) (A := layUp s d)
    (k := fun x => up d x.2) ((measurable_sw s).comp measurable_fst) (measurable_layUp ha s d)
    ((measurable_up d).comp measurable_snd)

/-- The event that the boundary value of a side is read. -/
def sideReads (s : Side) : Set (S10.Wall × PlaneField) :=
  {x | Tame (sw s x.1) → Reads (sw s x.1) x.2 (x.1.datum s)}

theorem measurableSet_sideReads (s : Side) : MeasurableSet (sideReads s) := by
  have hw : Measurable fun x : S10.Wall × PlaneField => sw s x.1 :=
    (measurable_sw s).comp measurable_fst
  have hd : Measurable fun x : S10.Wall × PlaneField => x.1.datum s :=
    (measurable_datum s).comp measurable_fst
  have e : sideReads s = {x | Tame (sw s x.1)}ᶜ ∪ {x | Reads (sw s x.1) x.2 (x.1.datum s)} := by
    ext x; exact imp_iff_not_or
  rw [e]
  exact (hw measurableSet_tame).compl.union
    (((hw.prodMk measurable_snd).prodMk hd) (measurableSet_reads ⊤))

section
variable {W : S10.Wall} (hW : W.Valid) (s : Side) {M : Measure PlaneField}
  (hM : M.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s)
include hW hM

theorem fixed_cells (ha : S43.U6_1a) (hp : pole ∉ W.loop.trace) (d : ℝ) :
    ∀ᵐ k ∂M, (W, k) ∈ cellEvent s d := by
  have hD : IsDirichletDomain (sideWindow W s) := side_dirichlet hW hp s
  have h1 := fibre_reads ha hD (W.datum s + d)
  rw [← P38.gff_map_fieldHeightEquiv (admissible_of_dirichlet hD), ← hM] at h1
  have h2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable
    (ae_of_ae_map (P38.fieldHeightEquiv _ d).measurable.aemeasurable h1)
  filter_upwards [h2] with k hk
  rw [← restrict_up] at hk
  show ∀ i, _
  simp only [layUp_eq hW, sw_eq hW]
  exact fun i hi ht => (restrict_read (cell_le' _ _ i) ht _ _).1 (hk i hi ht)

theorem fixed_side : ∀ᵐ k ∂M, (W, k) ∈ sideReads s := by
  by_cases ht : Tame (sideWindow W s)
  · filter_upwards [reads_ae le_top (P209.sideWindow_adm hW s) ht hM] with k hk
    show _ → _
    simp only [sw_eq hW]
    exact fun _ => hk
  · refine ae_of_all _ fun k => ?_
    show _ → _
    simp only [sw_eq hW]
    exact fun h => absurd h ht
end

#print axioms fibre_reads
#print axioms fixed_cells
#print axioms fixed_side
end CriticalFK.P1110
