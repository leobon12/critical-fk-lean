import CriticalFK.P464Law
import CriticalFK.P460Cells

/-! P464, `Q13_grid`, 21: **the splitting belongs to the field**: head of the trunk, and all loops (`exists_mate3`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P201
open CriticalFK.S10 (Layer CellIndex rationalPoint heightGap)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- The layer of all cells. -/
def L3 (T : ℝ≥0) (x : X3) : Layer := mkL dWin P460.dsk 0 (rgn (A3 T) (F3 T) x) (val (A3 T) (F3 T) (fun q _ => lab3 q) x)

/-- The sample belongs to the field. -/
structure Mate3 (T : ℝ≥0) (x : X3) (h : HField) : Prop where
  line : sg w1 T x.1.1.1 = sg w1 T (S44.line h)
  trace : (L3 T x).trace = (S44.loopLayer h).trace
  label : ∀ n, CellIndex dWin (L3 T x) n → (L3 T x).label n = (S44.loopLayer h).label n

variable {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T)
include h0 hG

/-- **The old sample with its field, and all loops.** -/
theorem exists_mate3 (hT : P201.TV) : ∃ N : Kernel X2 HField, Fk (A2 T) (F2 T) (fun q _ => lab q) N ∧
    ∃ N3 : Kernel X3 HField, Fk (A3 T) (F3 T) (fun q _ => lab3 q) N3 ∧ (m3 ⊗ₘ N3).map (fun q => (q.1.1, q.2)) = m2 ⊗ₘ N ∧
      (m2 ⊗ₘ N).map Prod.snd = P460.zeroLaw ∧ ∀ᵐ q ∂m3 ⊗ₘ N3, Mate3 T q.1 q.2 := by
  obtain ⟨N0, hN0⟩ := (base_cls T).field
  obtain ⟨N1, hN1⟩ := (cut1 h0 hG).toCls.field
  obtain ⟨N2, hN2⟩ := (kcut h0 hG).toCls.field
  obtain ⟨N3, hN3⟩ := (fcut h0 hG).toCls.field
  have i0 := hN0.mar; have i1 := hN1.mar; have i2 := hN2.mar; have i3 := hN3.mar
  have e0 := head_law h0 hG hN0
  have e1 : (m1 ⊗ₘ N1).map (fun q => (q.1.1, q.2)) = (chordal 4 w1) ⊗ₘ N0 := glue_law (base_cls T) line_cut hN0 hN1
  have e2 : (m2 ⊗ₘ N2).map (fun q => (q.1.1, q.2)) = m1 ⊗ₘ N1 :=
    glue_law (ν := fun j : J1 => (Ts p1 (kt j.1 j.2)).P) (cut1 h0 hG).toCls (fun j => tree_shift j.1 j.2) hN1 hN2
  have e3 : (m3 ⊗ₘ N3).map (fun q => (q.1.1, q.2)) = m2 ⊗ₘ N2 :=
    glue_law (ν := fun q : J2 => (Ts p2 (ft q)).P) (kcut h0 hG).toCls fill_cut hN2 hN3
  have mm : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y], Measurable fun q : (X × Y) × HField => (q.1.1, q.2) := fun {_ _ _ _} =>
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hP : (Word.adjacent (-1) (-1)).ordered := Lib.N3_2.ordered_adj (-1) (-1)
  have mm3 : Measurable fun q : X3 × HField => (sg w1 T q.1.1.1.1, q.2) :=
    ((meas_sg T).comp (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).prodMk measurable_snd
  have e4 : (m3 ⊗ₘ N3).map (fun q => (sg w1 T q.1.1.1.1, q.2)) = hdLaw w1 T := by
    rw [← e0, ← e1, ← e2, ← e3, Measure.map_map mm mm, Measure.map_map (mm.comp mm) mm, Measure.map_map meas_hd ((mm.comp mm).comp mm)]; rfl
  have e5 : (hdLaw w1 T).map Prod.snd = P460.zeroLaw := by
    rw [← P460.field0, ← Lib.N37_3.paired_snd (show (0 : ℝ) < 4 by norm_num) hP]
    unfold hdLaw; rw [Measure.map_map measurable_snd meas_hd]; rfl
  have e6 : (m3 ⊗ₘ N3).map Prod.snd = P460.zeroLaw := by
    rw [← e5, ← e4, Measure.map_map measurable_snd mm3]; rfl
  refine ⟨N2, hN2, N3, hN3, e3, ?_, ?_⟩
  · rw [← e3, Measure.map_map measurable_snd mm, ← e6]; rfl
  have h3 : ∀ᵐ q ∂(m3 ⊗ₘ N3), sg w1 T q.1.1.1.1 = sg w1 T (S44.line q.2) := by
    have h := (Lib.N15_6.fieldGraph_graphPath (show (0 : ℝ) < 4 by norm_num) hP).2
    have hm : MeasurableSet {q : Curve × HField | q.1 = sg w1 T (S44.line q.2)} :=
      measurableSet_eq_fun measurable_fst ((meas_sg T).comp (P460.line_meas.comp measurable_snd))
    have h' : ∀ᵐ q ∂hdLaw w1 T, q.1 = sg w1 T (S44.line q.2) := by
      unfold hdLaw
      rw [ae_map_iff meas_hd.aemeasurable hm]
      filter_upwards [h] with q hq
      show sg w1 T q.1 = sg w1 T (S44.line q.2)
      congr 1; exact hq.symm
    rw [← e4] at h'
    exact ae_of_ae_map mm3.aemeasurable h'
  have hg := P201.gap_pos
  have hU := P201.bd_dWin
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hR := frgn h0 hG
  have hC := P460.coupling_of P460.hdsk hU hR 0 hN3.mar hN3.ch
  have hf : Measurable fun q : X3 × HField => (fU P460.hdsk 0 q.2, L3 T q.1) :=
    ((measurable_fU P460.hdsk 0).comp measurable_snd).prodMk ((hR.measL P460.hdsk 0).comp measurable_fst)
  have h4 := ae_of_ae_map hf.aemeasurable ((hT.2 dWin (Or.inl hU) 0 (2 * heightGap) (2 * heightGap)
    (by positivity) (by positivity) (by linarith)).2 _ hC)
  filter_upwards [h3, h4] with q a b
  refine ⟨a, ?_, ?_⟩
  · have := b.1; rw [P460.fU_eq] at this; exact this
  · have := b.2; rw [P460.fU_eq] at this; exact this

section
omit h0 hG
variable {x : X3} {h : HField}

theorem cls3 (T : ℝ≥0) : Cls (A3 T) (F3 T) (fun q _ => lab3 q) Real.pi := by
  have h1 : Cls (A1 T) (F1 T) (fun j => lu j.1 j.2) Real.pi := glue_cls (base_cls T) fun i => (line_cut i).toCls
  have h2 : Cls (A2 T) (F2 T) (fun q _ => lab q) Real.pi := glue_cls h1 fun j => (tree_shift j.1 j.2).toCls
  exact glue_cls h2 fun q => (fill_cut q).toCls

theorem cls2 (T : ℝ≥0) : Cls (A2 T) (F2 T) (fun q _ => lab q) Real.pi := by
  have h1 : Cls (A1 T) (F1 T) (fun j => lu j.1 j.2) Real.pi := glue_cls (base_cls T) fun i => (line_cut i).toCls
  exact glue_cls h1 fun j => (tree_shift j.1 j.2).toCls

theorem Wk.V_conn {f : ℂ → ℂ} (hf : Wk f) : IsPreconnected (Vw f) := P460.H_conn.image _ hf.diff.continuousOn

/-- The components of the union of the cells are the cells. -/
theorem comp_cel {X ι : Type} [MeasurableSpace X] {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ} (h : Cls A F u B) {x : X} {i : ι} {z : ℂ}
    (hz : z ∈ cel A F x i) : connectedComponentIn (rgn A F x) z = cel A F x i := by
  have hsub : cel A F x i ⊆ rgn A F x := subset_iUnion (cel A F x) i
  set W : Set ℂ := ⋃ j, ⋃ _ : j ≠ i, cel A F x j with hW
  have hWo : IsOpen W := isOpen_iUnion fun μ => isOpen_iUnion fun _ => h.cel_open x _
  have hd : Disjoint (cel A F x i) W := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨j, hj, hb⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (h.cel_disj x hj) hb ha
  refine Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (h.cel_open x i) hWo hd ?_ ⟨z, mem_connectedComponentIn (hsub hz), hz⟩
    refine (connectedComponentIn_subset _ _).trans fun a ha => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    by_cases e : j = i
    · left; exact e ▸ hj
    · right; exact mem_iUnion₂.2 ⟨j, e, hj⟩
  · have : IsPreconnected (cel A F x i) := by rw [cel_of hz.1]; exact (h.wk i x).V_conn
    exact this.subset_connectedComponentIn hz hsub

theorem L3_off (x : X3) : points dWin \ (L3 T x).trace = P460.dsk '' rgn (A3 T) (F3 T) x :=
  mkL_off P460.hdsk ((cls3 T).op x) ((cls3 T).sub x)

/-- The components in the disk. -/
theorem comp_dsk {z : ℂ} {q : J3} (hz : z ∈ cel (A3 T) (F3 T) x q) :
    connectedComponentIn (P460.dsk '' rgn (A3 T) (F3 T) x) (P460.dsk z) = P460.dsk '' cel (A3 T) (F3 T) x q := by
  have h := cls3 T
  have hsub : cel (A3 T) (F3 T) x q ⊆ rgn (A3 T) (F3 T) x := subset_iUnion (cel (A3 T) (F3 T) x) q
  have hzr := hsub hz
  have ho : ∀ {D : Set ℂ}, IsOpen D → D ⊆ H → IsOpen (P460.dsk '' D) := fun hD hDH => image_open P460.hdsk hD hDH
  set W : Set ℂ := ⋃ j, ⋃ _ : j ≠ q, cel (A3 T) (F3 T) x j with hW
  have hWs : W ⊆ H := iUnion₂_subset fun j _ => h.cel_sub x j
  have hWo : IsOpen W := isOpen_iUnion fun μ => isOpen_iUnion fun _ => h.cel_open x _
  have hd : Disjoint (P460.dsk '' cel (A3 T) (F3 T) x q) (P460.dsk '' W) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have : b = a := P460.hdsk.2.injOn (hWs hb) (h.cel_sub x q ha) e
    subst this
    obtain ⟨j, hj, hb⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (h.cel_disj x hj) hb ha
  refine Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho (h.cel_open x q) (h.cel_sub x q)) (ho hWo hWs) hd ?_
      ⟨_, mem_connectedComponentIn (mem_image_of_mem _ hzr), mem_image_of_mem _ hz⟩
    refine (connectedComponentIn_subset _ _).trans ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    by_cases e : j = q
    · left; exact ⟨a, e ▸ hj, rfl⟩
    · right; exact ⟨a, mem_iUnion₂.2 ⟨j, e, hj⟩, rfl⟩
  · have h1 : IsPreconnected (cel (A3 T) (F3 T) x q) := by rw [cel_of hz.1]; exact (h.wk q x).V_conn
    exact (h1.image _ (P460.hdsk.1.continuousOn.mono (h.cel_sub x q))).subset_connectedComponentIn (mem_image_of_mem _ hz) (image_mono hsub)

/-- **A loop is a cell.** -/
theorem loop_cel (hm : Mate3 T x h) {n : ℕ} (hn : CellIndex dWin (S44.loopLayer h) n) :
    ∃ q, x ∈ A3 T q ∧ points (S10.cell dWin (S44.loopLayer h) n) = P460.dsk '' cel (A3 T) (F3 T) x q ∧ S44.filling h n = cel (A3 T) (F3 T) x q ∧
      (S44.loopLayer h).label n = lab3 q := by
  have hC := cls3 T
  have hn' : CellIndex dWin (L3 T x) n := (P460.index_congr hm.trace n).2 hn
  obtain ⟨⟨z, hz, e⟩, h2⟩ := index_mem P460.hdsk (hC.op x) (hC.sub x) hn'
  obtain ⟨q, hz'⟩ := mem_iUnion.1 hz
  have h1 : points (S10.cell dWin (S44.loopLayer h) n) = P460.dsk '' cel (A3 T) (F3 T) x q := by
    rw [P460.raw_cell hn, ← hm.trace, L3_off, ← e]; exact comp_dsk hz'
  refine ⟨q, hz'.1, h1, ?_, ?_⟩
  · unfold S44.filling; rw [h1]; exact P460.toHalf_image (hC.cel_sub x q)
  · rw [← hm.label n hn', show (L3 T x).label n = 0 + val (A3 T) (F3 T) (fun q _ => lab3 q) x (ig P460.dsk (rationalPoint n)) from
      mkL_label P460.hdsk (hC.op x) (hC.sub x) n hn', ← e, ig_left P460.hdsk (hC.sub x hz), zero_add, hC.val_eq hz']

/-- **A cell is a loop.** -/
theorem cel_loop (hm : Mate3 T x h) {q : J3} (hq : x ∈ A3 T q) :
    ∃ n, CellIndex dWin (S44.loopLayer h) n ∧ points (S10.cell dWin (S44.loopLayer h) n) = P460.dsk '' cel (A3 T) (F3 T) x q ∧
      S44.filling h n = cel (A3 T) (F3 T) x q ∧ (S44.loopLayer h).label n = lab3 q := by
  have hC := cls3 T
  have hz : F3 T q x Complex.I ∈ cel (A3 T) (F3 T) x q := ⟨hq, _, show 0 < Complex.I.im by simp, rfl⟩
  have hx : P460.dsk (F3 T q x Complex.I) ∈ P460.dsk '' rgn (A3 T) (F3 T) x := ⟨_, mem_iUnion.2 ⟨q, hz⟩, rfl⟩
  rw [← L3_off, hm.trace] at hx
  obtain ⟨n, hn⟩ := P202.exists_cell hx
  have hi := P202.index_of_mem hn
  obtain ⟨q', hq', h1, h2, h3⟩ := loop_cel hm hi
  have e : q' = q := by
    by_contra hne
    rw [h1] at hn
    obtain ⟨a, ha, e⟩ := hn
    have := P460.hdsk.2.injOn (hC.cel_sub x q' ha) (hC.cel_sub x q hz) e
    exact disjoint_left.1 (hC.cel_disj x hne) ha (this ▸ hz)
  exact ⟨n, hi, e ▸ h1, e ▸ h2, e ▸ h3⟩
end

end CriticalFK.P464
