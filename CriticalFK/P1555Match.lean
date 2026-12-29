import CriticalFK.P736Plan

/-! P1555: deterministic part. Cells of two layers which correspond under the chart of an exterior
window correspond; matching of finite trees is a Borel event. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1555
open S10 P211 P736

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ}

section cells
variable (P : P201.Punct D U q f g) {V W : Window} (hWU : W ≤ U)
  (hVW : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V) {A B : Layer} (hAB : LayerMatch U g A B)
include hVW hAB in
theorem off_iff {w : ℂ} (hw : w ∈ points U) : w ∈ points W \ B.trace ↔ g w ∈ points V \ A.trace :=
  and_congr (hVW w hw) (not_congr (hAB w hw))

include P hWU hVW hAB

/-- The image of a cell lies in one cell. -/
theorem cell_into {i j : ℕ} {x : ℂ} (hx : x ∈ points (cell W B j)) (hxi : g x ∈ points (cell V A i)) :
    ∀ w ∈ points (cell W B j), g w ∈ points (cell V A i) := by
  have hle : points (cell W B j) ⊆ points W \ B.trace := P214.cell_subset _ _ _
  have hs : g '' points (cell W B j) ⊆ points V \ A.trace := by
    rintro _ ⟨w, hw, rfl⟩
    exact (off_iff hVW hAB (hWU (hle hw).1)).1 (hle hw)
  obtain ⟨n, hn, h⟩ := conn_in_cell (V := V) (A := A) (E := g '' points (cell W B j)) ⟨g x, x, hx, rfl⟩
    ((cell_preconn W B j).image g (P.hg.1.continuousOn.mono fun w hw => hWU (hle hw).1)) hs
  have e : n = i := P202.cell_unique (h ⟨x, hx, rfl⟩) hxi
  subst e
  exact fun w hw => h ⟨w, hw, rfl⟩

/-- **Corresponding cells.** -/
theorem cell_iff (hVD : V ≤ D) {i j : ℕ} {x : ℂ} (hx : x ∈ points (cell W B j)) (hxi : g x ∈ points (cell V A i)) :
    ∀ w ∈ points U, w ∈ points (cell W B j) ↔ g w ∈ points (cell V A i) := by
  intro w hw
  refine ⟨cell_into P hWU hVW hAB hx hxi w, fun hwi => ?_⟩
  have hle : points (cell V A i) ⊆ points V \ A.trace := P214.cell_subset _ _ _
  have hxU : x ∈ points U := hWU (P202.cell_le' W B j hx)
  have hgn : ∀ u ∈ points U, g u ∈ P201.pn D q := fun u hu => P.hg.2.mapsTo hu
  have hs : f '' (points (cell V A i) \ {q}) ⊆ points W \ B.trace := by
    rintro _ ⟨z, ⟨hz, hzq⟩, rfl⟩
    have hzD : z ∈ P201.pn D q := ⟨hVD (hle hz).1, hzq⟩
    refine (off_iff hVW hAB (P.hf.2.mapsTo hzD)).2 ?_
    rw [P.gf z hzD]; exact hle hz
  obtain ⟨n, hn, h⟩ := conn_in_cell (V := W) (A := B) (E := f '' (points (cell V A i) \ {q}))
    ⟨f (g x), g x, ⟨hxi, (hgn x hxU).2⟩, rfl⟩
    ((P201.conn_punct (cell V A i).isOpen (cell_preconn V A i) q).image f
      (P.hf.1.continuousOn.mono fun z hz => ⟨hVD (hle hz.1).1, hz.2⟩)) hs
  have h1 := h ⟨g x, ⟨hxi, (hgn x hxU).2⟩, rfl⟩
  rw [P.fg x hxU] at h1
  have e : n = j := P202.cell_unique h1 hx
  subst e
  have h2 := h ⟨g w, ⟨hwi, (hgn w hw).2⟩, rfl⟩
  rwa [P.fg w hw] at h2

theorem exists_right (hVD : V ≤ D) {i : ℕ} (hi : CellIndex V A i) :
    ∃ j, CellIndex W B j ∧ g (rationalPoint j) ∈ points (cell V A i) := by
  have h0 := cell_nonempty hi
  have hD : rationalPoint i ∈ P201.pn D q := ⟨hVD (P202.cell_le' V A i h0), P.qr i⟩
  have hU : f (rationalPoint i) ∈ points U := P.hf.2.mapsTo hD
  have hg : g (f (rationalPoint i)) = rationalPoint i := P.gf _ hD
  have h1 : f (rationalPoint i) ∈ points W \ B.trace :=
    (off_iff hVW hAB hU).2 (by rw [hg]; exact hi.1)
  obtain ⟨j, hj⟩ := P202.exists_cell h1
  have hji := P202.index_of_mem hj
  exact ⟨j, hji, cell_into P hWU hVW hAB hj (by rw [hg]; exact h0) _ (cell_nonempty hji)⟩

omit P in
theorem exists_left {j : ℕ} (hj : CellIndex W B j) :
    ∃ i, CellIndex V A i ∧ g (rationalPoint j) ∈ points (cell V A i) := by
  obtain ⟨i, hi⟩ := P202.exists_cell ((off_iff hVW hAB (hWU hj.1.1)).1 hj.1)
  exact ⟨i, P202.index_of_mem hi, hi⟩
end cells

/-- The layer carried to the exterior window. -/
abbrev tl (P : P201.Punct D U q f g) (A : Layer) : Layer :=
  let _ := P; P201.tr D U (P201.pn D q) U f g A

theorem match_tl (P : P201.Punct D U q f g) (A : Layer) : LayerMatch U g A (tl P A) :=
  fun _ hw => P201.tr_mem P.toU hw

theorem match_iff (P : P201.Punct D U q f g) (A B : Layer) :
    LayerMatch U g A B ↔ P201.off U B = P201.off U (tl P A) := by
  constructor
  · intro h
    ext w
    exact and_congr_right fun hw => not_congr ((h w hw).trans (match_tl P A w hw).symm)
  · intro h w hw
    have h1 : w ∈ P201.off U B ↔ w ∈ P201.off U (tl P A) := by rw [h]
    rw [P201.mem_off, P201.mem_off] at h1
    have h2 := match_tl P A w hw
    have hw' : w ∈ U := hw
    tauto

/-- Only the part of the layer in the window counts for the cells. -/
theorem off_eq {W : Window} (hWU : W ≤ U) {A B C : Layer} (h1 : LayerMatch U g A B)
    (h2 : LayerMatch U g A C) : P201.off W B = P201.off W C := by
  ext w
  exact and_congr_right fun hw => not_congr ((h1 w (hWU hw)).trans (h2 w (hWU hw)).symm)

theorem index_eq {W : Window} {B C : Layer} (h : P201.off W B = P201.off W C) (j : ℕ) :
    CellIndex W B j ↔ CellIndex W C j := by
  rw [P201.cellIndex_iff, P201.cellIndex_iff, h]

theorem cells_eq {W : Window} {B C : Layer} (h : P201.off W B = P201.off W C) (j : ℕ) :
    cell W B j = cell W C j := by
  rw [P201.cell_eq, P201.cell_eq, h]

section meas
variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_match (P : P201.Punct D U q f g) {A B : Ω → Layer} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω | LayerMatch U g (A ω) (B ω)} := by
  simp only [match_iff P]
  have h1 : Measurable fun ω => P201.off U (B ω) := P201.meas_off.comp (measurable_const.prodMk hB)
  have h2 : Measurable fun ω => P201.off U (tl P (A ω)) :=
    P201.meas_off.comp (measurable_const.prodMk ((P201.meas_tr P.toU).comp hA))
  have e : {ω | P201.off U (B ω) = P201.off U (tl P (A ω))} =
      {ω | P201.off U (B ω) ≤ P201.off U (tl P (A ω))} ∩ {ω | P201.off U (tl P (A ω)) ≤ P201.off U (B ω)} := by
    ext ω; exact le_antisymm_iff
  rw [e]
  exact (P201.meas_wle h1 h2).inter (P201.meas_wle h2 h1)

variable {h : Ω → Fld D} {h' : Ω → Fld U} (hs : TwoValuedFamilySpec twoValuedFamily)
  (hh : Measurable h) (hh' : Measurable h')
include hs hh hh'

theorem meas_node (P : P201.Punct D U q f g) {N M : Ω → HalfNode} (hN : P212.MNode h N)
    (hM : P212.MNode h' M) : MeasurableSet {ω | NodeMatch U g (N ω) (M ω)} := by
  have hb : ∀ {A : Ω → Layer}, Measurable A → MeasurableSet {ω | P221.TraceBounds (M ω).domain (A ω)} :=
    fun hA => (hM.dom.prodMk hA) P221.measurableSet_traceBounds
  have e : {ω | NodeMatch U g (N ω) (M ω)} = {ω | (N ω).mean = (M ω).mean ∧ (M ω).domain ≤ U ∧
      P221.TraceBounds (M ω).domain (HL (M ω)) ∧ P221.TraceBounds (M ω).domain (FF (M ω)) ∧
      (∀ b, P221.TraceBounds (M ω).domain (AL (M ω) (sg b))) ∧
      LayerMatch U g (HL (N ω)) (HL (M ω)) ∧ LayerMatch U g (FF (N ω)) (FF (M ω)) ∧
      ∀ b, LayerMatch U g (AL (N ω) (sg b)) (AL (M ω) (sg b))} := by
    ext ω
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  rw [e]
  exact and_m (measurableSet_eq_fun hN.mean hM.mean) (and_m (P201.meas_wle hM.dom measurable_const)
    (and_m (hb (hM.layer hs hh')) (and_m (hb (hM.full hs hh')) (and_m
      (all_m fun b => hb (meas_two_valued hs hh' hM _ _))
      (and_m (meas_match P (hN.layer hs hh) (hM.layer hs hh'))
        (and_m (meas_match P (hN.full hs hh) (hM.full hs hh'))
          (all_m fun b => meas_match P (meas_two_valued hs hh hN _ _) (meas_two_valued hs hh' hM _ _))))))))

theorem meas_tree (P : P201.Punct D U q f g) (n : ℕ) : ∀ {N M : Ω → HalfNode}, P212.MNode h N →
    P212.MNode h' M → MeasurableSet {ω | TreeMatch U g n (N ω) (M ω)} := by
  induction n with
  | zero => exact fun hN hM => meas_node hs hh hh' P hN hM
  | succ n ih =>
    intro N M hN hM
    exact and_m (meas_node hs hh hh' P hN hM) (and_m
      (all_m fun i => P212.meas_imp (meas_index' hs hh hN i) (ex_m fun j => and_m (meas_index' hs hh' hM j)
        (ih (mnode_ch hs hh hN i) (mnode_ch hs hh' hM j))))
      (all_m fun j => P212.meas_imp (meas_index' hs hh' hM j) (ex_m fun i => and_m (meas_index' hs hh hN i)
        (ih (mnode_ch hs hh hN i) (mnode_ch hs hh' hM j)))))
end meas

end CriticalFK.P1555
