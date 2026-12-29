import CriticalFK.P874Cell
import CriticalFK.P874Level
import CriticalFK.P537Local
import CriticalFK.P874Names
import CriticalFK.P661Cylinder
import CriticalFK.P661Caller

/-! P874: a terminal at a fixed address, started at step 0, stays in an open set
around its closed limit cell; its perimeter and area converge to those of the node. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P874
open I01

theorem upperLimit_subset {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (hK : IsClosed K)
    (h : ∀ᶠ j in atTop, A j ⊆ K) : spatialUpperLimit A ⊆ K := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact (iInter_subset _ k).trans (closure_minimal (iUnion₂_subset hk) hK)

/-- Both lengths together are the perimeter up to the two tips. -/
theorem frame_lengths (l : List ℕ) (s t : ℕ) :
    (frameAt l s t).lengths.left + (frameAt l s t).lengths.right ≤ l.length ∧
      l.length ≤ (frameAt l s t).lengths.left + (frameAt l s t).lengths.right + 2 := by
  simp only [frameAt, S08.SlotFrame.lengths, List.length_reverse, List.length_drop,
    List.length_take, List.length_rotate]
  omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The node of an existing limit address is the limit of the finite nodes. -/
theorem node_limit {a : S12.Address} {v : S12.PrimaryNode} (hv : (p.limit ω).tree a = .inr v)
    (h : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    Tendsto (fun j => Sum.elim (fun _ => v) id
        (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)) atTop (𝓝 v) ∧
      ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c := by
  rw [hv] at h
  constructor
  · have hc : Continuous (Sum.elim (fun _ => v) id : Unit ⊕ S12.PrimaryNode → S12.PrimaryNode) :=
      continuous_const.sumElim continuous_id
    exact (hc.tendsto _).comp h
  · have ho : range (Sum.inr : S12.PrimaryNode → Unit ⊕ S12.PrimaryNode) ∈ 𝓝 (.inr v) :=
      isOpen_range_inr.mem_nhds ⟨v, rfl⟩
    filter_upwards [h ho] with j ⟨w, hw⟩
    exact (P505.finitePrimary_present _ _ _ _).1 ⟨w, hw.symm⟩

theorem start_cell {x : PalmSample} {a : S12.Address} {c} (hc : mosaicCaller x a = some c) :
    (stopPiece x a .start 0).cell = c.disk.cell := by
  rw [stop_cell (requestState_zero hc)]
  simp only [start]

/-- Points of the cell and of the star at a finite size. -/
theorem region_near {x : PalmSample} {a : S12.Address} {c} (hc : mosaicCaller x a = some c)
    (H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val → ST1.Sphere)
    {C K : Set ST1.Sphere} {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ z, ∀ w ∈ C, dist z w < δ → z ∈ K)
    (hin : ∀ z ∈ c.disk.cell, ∃ w ∈ C, dist (H z) w < δ/2)
    (hmesh : ∀ t r r', dist (H (ST1.flagInclusion _ t r)) (H (ST1.flagInclusion _ t r')) < δ/2) :
    H '' (stopPiece x a .start 0).cell ⊆ K ∧ H '' (stopPiece x a .start 0).star ⊆ K := by
  have hcl := start_cell hc
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    rw [hcl] at hz
    obtain ⟨w, hw, hd⟩ := hin z hz
    exact hK _ w hw (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    unfold MosaicPiece.star at hz
    obtain ⟨t, hz⟩ := mem_iUnion.mp hz
    obtain ⟨⟨l, hl⟩, r, rfl⟩ := mem_iUnion.mp hz
    rw [hcl] at hl
    obtain ⟨w, hw, hd⟩ := hin _ hl
    exact hK _ w hw ((dist_triangle _ _ _).trans_lt
      (lt_of_lt_of_eq (add_lt_add (hmesh t r (ST1.triangleCorner l)) hd) (add_halves δ)))

/-- Length of the first disk against the first value of the path. -/
theorem node_length {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c)
    {P : ℝ} (hP : 1 < P) (unit : ℝ) (v : S12.PrimaryNode) :
    let w := Sum.elim (fun _ => v) id (finitePrimary x P unit a)
    w.2.2.2.2.2.2.1 0 0 + w.2.2.2.2.2.2.1 0 1 ≤ (c.disk.filling.1 : ℝ) / P ∧
      (c.disk.filling.1 : ℝ) / P ≤ w.2.2.2.2.2.2.1 0 0 + w.2.2.2.2.2.2.1 0 1 + 2 / P := by
  have hp0 : (0:ℝ) < P := by linarith
  have hb := frame_lengths c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))
  rw [P656.boundary_length] at hb
  have e2 : P661.callerSides x.2.1 c 0 = S48.callerSplit x.2.1 c := by simp [P661.callerSides]
  have e3 : callerPath x.2.1 c P 0 = WithLp.toLp 2
      ![((S48.callerSplit x.2.1 c).left : ℝ) / P, ((S48.callerSplit x.2.1 c).right : ℝ) / P] := by
    rw [P661.callerPath_eq, P661.sidesPath_apply hP]
    simp [e2]
  have e4 : finitePrimary x P unit a =
      .inr (callerNode x.2.1 c (Encodable.encode a) P unit) := by simp only [finitePrimary, hc]
  dsimp only
  rw [e4]
  change callerPath x.2.1 c P 0 0 + callerPath x.2.1 c P 0 1 ≤ _ ∧
    _ ≤ callerPath x.2.1 c P 0 0 + callerPath x.2.1 c P 0 1 + 2 / P
  rw [e3]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← add_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hp0.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hb.2) hp0.le⟩

theorem node_area {x : PalmSample} {a a' : S12.Address} {c} (hc : finiteCaller x a = some c)
    (hm : mosaicCaller x a' = some c)
    (hg : Good c.disk) (P : ℝ) (v : S12.PrimaryNode) :
    (Sum.elim (fun _ => v) id (finitePrimary x P (pairAreaUnit P) a)).2.2.2.2.2.1 =
      (stopPiece x a' .start 0).area P := by
  have hcl := start_cell hm
  have hcard := hg.card_inside (P505.finiteCaller_injective _ _ hc)
  have e4 : finitePrimary x P (pairAreaUnit P) a =
      .inr (callerNode x.2.1 c (Encodable.encode a) P (pairAreaUnit P)) := by
    simp only [finitePrimary, hc]
  rw [e4]
  change ENNReal.ofReal (pairAreaUnit P * (S03.diskVolume c.disk.filling.2 : ℝ)) =
    ENNReal.ofReal (pairAreaUnit P * ((Finset.univ.filter (fun t : ST1.Flag (ST4.size x.1) =>
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆
        (stopPiece x a' .start 0).cell)).card : ℝ) / 2)
  rw [hcl, hcard]
  congr 1
  push_cast
  ring

/-- Perimeter of the finite disk at an address of the limit tree. -/
theorem length_limit {a : S12.Address} {v : S12.PrimaryNode}
    (hP : Tendsto p.scale atTop atTop) (hv : (p.limit ω).tree a = .inr v)
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) {F : ℕ → ℝ}
    (hF : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c →
      F j = (c.disk.filling.1 : ℝ) / p.scale j) :
    Tendsto F atTop (𝓝 ((p.limit ω).perimeter a)) := by
  obtain ⟨hlim, hex⟩ := node_limit hv hnode
  have hc1 : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) := by fun_prop
  have hat : ContinuousAt (fun t => v.2.2.2.2.2.2.1 t) 0 := by
    have hr : ContinuousWithinAt (fun t => v.2.2.2.2.2.2.1 t) (Ioi 0) 0 :=
      v.2.2.2.2.2.2.1.cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp hlim) hat
  have hpv : (p.limit ω).perimeter a = v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1 := by
    simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv]
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have hsum := (h0.tendsto _).comp hpath
  rw [hpv]
  have hup := hsum.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_
  · filter_upwards [hF, hex, hP.eventually_gt_atTop 1] with j hj ⟨c, hc⟩ hj1
    rw [hj c hc]; exact (node_length hc hj1 _ v).1
  · filter_upwards [hF, hex, hP.eventually_gt_atTop 1] with j hj ⟨c, hc⟩ hj1
    rw [hj c hc]; exact (node_length hc hj1 _ v).2

theorem perimeter_limit {h : ℕ} {m : MosaicMarks} {i : ℕ} {a a' : S12.Address}
    {v : S12.PrimaryNode}
    (hP : Tendsto p.scale atTop atTop) (hv : (p.limit ω).tree a = .inr v)
    (hname : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧
      mosaicCaller (p.finite j ω) a' = some c)
    (hpiece : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? =
      some (stopPiece (p.finite j ω) a' .start 0))
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    Tendsto (fun j => retainedPerimeter p j ω h m i) atTop (𝓝 ((p.limit ω).perimeter a)) := by
  refine length_limit hP hv hnode ?_
  filter_upwards [hpiece, hname] with j hj ⟨c, hc, hc'⟩ c' hc''
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc'')
  unfold retainedPerimeter mosaicPieceAt
  rw [hj]
  change ((mosaicState (p.finite j ω) a' 0).map _).getD 0 = _
  rw [requestState_zero hc']
  rfl

theorem area_limit {h : ℕ} {m : MosaicMarks} {i : ℕ} {a a' : S12.Address} {v : S12.PrimaryNode}
    (hv : (p.limit ω).tree a = .inr v)
    (hname : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧
      mosaicCaller (p.finite j ω) a' = some c)
    (hpiece : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? =
      some (stopPiece (p.finite j ω) a' .start 0))
    (hgood : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) a' = some c → Good c.disk)
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    Tendsto (fun j => retainedArea p j ω h m i) atTop (𝓝 ((p.limit ω).area a)) := by
  obtain ⟨hlim, -⟩ := node_limit hv hnode
  have hav : (p.limit ω).area a = v.2.2.2.2.2.1 := by
    simp [PrimaryLimit.area, PrimaryLimit.node, hv]
  have hc : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.1) := by fun_prop
  rw [hav]
  refine ((hc.tendsto _).comp hlim).congr' ?_
  filter_upwards [hpiece, hname, hgood] with j hj ⟨c, hc, hc'⟩ hg
  have e : retainedArea p j ω h m i = (stopPiece (p.finite j ω) a' .start 0).area (p.scale j) := by
    unfold retainedArea mosaicPieceAt
    rw [hj]; rfl
  rw [e]
  exact node_area hc hc' (hg c hc') _ v

theorem reserve_of {h : ℕ} {m : MosaicMarks} {i : ℕ} {a a' : S12.Address} {v : S12.PrimaryNode}
    {U : Set ST1.Sphere} (hU : IsOpen U) (hsub : closure ((p.limit ω).cell a) ⊆ U)
    (hP : Tendsto p.scale atTop atTop) (hv : (p.limit ω).tree a = .inr v)
    (hper : 0 < (p.limit ω).perimeter a) (har : 0 < (p.limit ω).area a)
    (hfin : (p.limit ω).area a < ⊤)
    (hterm : retainedTerminal h i = true)
    (hname : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧
      mosaicCaller (p.finite j ω) a' = some c)
    (hpiece : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? =
      some (stopPiece (p.finite j ω) a' .start 0))
    (hgood : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) a' = some c → Good c.disk)
    (hcell : ∀ ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a,
      ∃ w ∈ (p.limit ω).cell a, dist z w < ε)
    (hmesh : S09.placedFlagMesh
      (fun j => ⟨ST4.size (p.finite j ω).1,(p.finite j ω).2.1.1⟩) (p.placement ω))
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    P537.Reserve p ω h m U := by
  obtain ⟨δ, hδ, hδU⟩ := (isClosed_closure (s := (p.limit ω).cell a)).isCompact.exists_cthickening_subset_open
    hU hsub
  let K := Metric.cthickening δ (closure ((p.limit ω).cell a))
  have hK : IsClosed K := Metric.isClosed_cthickening
  have near : ∀ z, ∀ w ∈ (p.limit ω).cell a, dist z w < δ → z ∈ K := fun z w hw hd =>
    Metric.mem_cthickening_of_dist_le _ _ _ _ (subset_closure hw) hd.le
  have hreg : ∀ᶠ j in atTop, retainedCell p j ω h m i ⊆ K ∧ retainedStar p j ω h m i ⊆ K := by
    filter_upwards [hpiece, hname, hcell (δ/2) (half_pos hδ), hmesh (δ/2) (half_pos hδ)]
      with j hj ⟨c, hc, hc'⟩ hcj hmj
    have hfc : finitePrimaryCell p ω j a = p.placement ω j '' c.disk.cell := by
      simp only [finitePrimaryCell, hc]
    rw [hfc] at hcj
    rw [P537.retainedCell_of_getElem p j ω h m i _ hj, P537.retainedStar_of_getElem p j ω h m i _ hj]
    exact region_near hc' (p.placement ω j) hδ near (fun z hz => hcj _ ⟨z, hz, rfl⟩) hmj
  have hperT := perimeter_limit hP hv hname hpiece hnode
  have harT := area_limit hv hname hpiece hgood hnode
  have key : ∀ {r : S12.Retention 0 ST1.Sphere}, r.terminal i = true → r.pieces i ⊆ K →
      r.star i ⊆ K → 0 < r.perimeter i → 0 < r.area i → r.area i < ⊤ → P537.StrongReserve r U :=
    fun h1 h2 h3 h4 h5 h6 => ⟨i, h1, (union_subset h2 h3).trans hδU, h4, h5, h6⟩
  constructor
  · refine key hterm (upperLimit_subset hK (hreg.mono fun _ h => h.1))
      (upperLimit_subset hK (hreg.mono fun _ h => h.2)) ?_ ?_ ?_
    · change 0 < liminf _ _; rw [hperT.liminf_eq]; exact hper
    · change 0 < liminf _ _; rw [harT.liminf_eq]; exact har
    · change liminf _ _ < ⊤; rw [harT.liminf_eq]; exact hfin
  · filter_upwards [hreg, hperT.eventually_const_lt hper, harT.eventually_const_lt har,
      harT.eventually_lt_const hfin] with j h1 h2 h3 h4
    exact key hterm h1.1 h1.2 h2 h3 h4

end CriticalFK.P874
