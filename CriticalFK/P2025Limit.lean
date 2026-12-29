import CriticalFK.P1772
import CriticalFK.P1825Pair
import CriticalFK.P661Cylinder
import CriticalFK.P1771Joint
import CriticalFK.P1560Children
import CriticalFK.P1557

/-! P2025: along a run the finite rows of a block, divided by the perimeter unit, tend to `P1624.rowValue`; the rows `.left`, `.right` are the end of the
limit path of the sweep, and the row `.terminal` is the perimeter of the first node of its entry. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 S08 P1153 P1159 P560

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} {C : ChartCut c}

/-- The discrepancies vanish (`P1311.discrepancy_limit` for a track). -/
theorem discrepancy_limit {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (g : P1819.Fit p ω m)
    (hl : P1311.Legal p ω m c.key.requests) (i : Fin c.key.schema.chunks) :
    Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).e i : ℝ) / p.scale j) atTop (𝓝 0) := by
  rcases P1311.ranked c.key.requests MosaicRequest.isChunk i with h1 | ⟨n, r, h1, h2, h3⟩
  · refine tendsto_const_nhds.congr fun j => ?_
    simp [chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter, pieceWithChunk, h1]
  · refine (P1819.chunk_limit g hl h1 h2).2.congr fun j => ?_
    simp [chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter, pieceWithChunk, h3]

/-- **Every row of a block has its limit.** -/
theorem row_tendsto (hc : c.Compilable) (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) {b : Fin c.blocks} {q : SlotRowQuery}
    (hq : q ∈ c.rows[b]) : Tendsto (fun j => (((slotRowValue c.key (x j) (P j) m q).getD 0 : ℤ) : ℝ) / P j) atTop (𝓝 (P1624.rowValue c C.1 q)) := by
  set H : ∀ j, Placement (x j) := fun j => (h.place j).some
  have F := g.fit H
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  have h3 : ∀ i : Fin c.key.schema.chunks, Tendsto (fun j => ((chartCoordinates c.key (x j) (P j) m).e i : ℝ) / P j) atTop (𝓝 0) := fun i =>
    discrepancy_limit F (.of_forall fun j => (h.real j).1.2.1) i
  have h4 : ∀ i : Fin c.key.schema.first.length, Tendsto (fun j => ((chartCoordinates c.key (x j) (P j) m).Y i : ℝ) / P j) atTop (𝓝 (C.1.1 i)) := fun i => by
    have := tendsto_pi_nhds.1 h.cut.fst_nhds.fst_nhds (i : ℕ)
    refine this.congr fun j => ?_
    change (if h : (i : ℕ) < c.key.schema.first.length then _ else _) = _
    rw [dite_eq_left i.isLt]
  have h5 := P552.expression_scaled_tendsto (compiledRow c c.rows[b][i]) P _ _ (fun i => C.1.1 i) g.scale h4 h3
  refine h5.congr fun j => ?_
  have h6 := compiledRow_correct c _ (hc.2 b ⟨i, hi⟩) _ _ _ (h.real j)
  change slotRowValue c.key (x j) (P j) m c.rows[b][i] = _ at h6
  rw [h6]; rfl

/-! ### Ends of sweeps -/

/-- From some time on the path stands at z. -/
def EndsAt (γ : S12.SidePath) (z : EuclideanSpace ℝ (Fin 2)) : Prop := ∃ T : ℝ≥0, ∀ s ≥ T, γ s = z

theorem EndsAt.unique {γ : S12.SidePath} {z z' : EuclideanSpace ℝ (Fin 2)} (h : EndsAt γ z) (h' : EndsAt γ z') : z = z' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact (h _ (le_max_left T T')).symm.trans (h' _ (le_max_right T T'))

theorem EndsAt.convert {γ : S12.SidePath} {z : EuclideanSpace ℝ (Fin 2)} (h : EndsAt γ z) {r : ℝ} (hr : 0 < r) :
    EndsAt (convertPath r γ) (r⁻¹ • z) := by
  obtain ⟨T, h⟩ := h
  have hr' : r.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hr).ne'
  refine ⟨(r.toNNReal)⁻¹ * T, fun s hs => ?_⟩
  rw [P597.convertPath_apply r hr, h]
  calc T = r.toNNReal * ((r.toNNReal)⁻¹ * T) := by rw [mul_inv_cancel_left₀ hr']
    _ ≤ _ := by gcongr

theorem row_left (hc : c.Compilable) (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) {b : Fin c.blocks} {r : ℕ}
    (hq : SlotRowQuery.left r ∈ c.rows[b] ∧ SlotRowQuery.right r ∈ c.rows[b]) (hr : r ∈ (compiledLayout c b).sweeps) :
    EndsAt (C.1.2.2 r) (WithLp.toLp 2 ![P1624.rowValue c C.1 (.left r), P1624.rowValue c C.1 (.right r)]) := by
  obtain ⟨i, n, y, z, hi, rfl⟩ := P1772.run_ranks h b r hr
  obtain ⟨a, v, s, u, hv, hsu, hu, e1, e2⟩ := P1772.sweep_window g h hi
  have hP : Tendsto P atTop atTop := g.scale
  have hw := P1693.word_tendsto h (sweepRank (mosaicRequests c.key.requests) i)
  have he := tendsto_pi_nhds.1 h.cut.fst_nhds.snd_nhds.fst_nhds (sweepRank (mosaicRequests c.key.requests) i)
  refine ⟨u - s + 1, fun T hT => ?_⟩
  have hT' : u - s < T := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) hT
  have hc1 : ContinuousAt (fun r => C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) r) T := by
    rw [e2]
    have h0 : (fun r => P966.cutPath (P1153.path v) s u r) =ᶠ[𝓝 T] fun _ => P966.lft (P1153.path v) u - P1153.path v s := by
      filter_upwards [lt_mem_nhds hT'] with r hr
      exact P1772.cut_out (by rw [add_comm]; exact tsub_le_iff_right.1 hr.le)
    exact continuousAt_const.congr h0.symm
  have h1 := P661.tendsto_eval hw hc1
  refine tendsto_nhds_unique h1 ?_
  have l1 := row_tendsto hc g h hq.1
  have l2 := row_tendsto hc g h hq.2
  have l3 : Tendsto (fun j => (WithLp.toLp 2 ![(((slotRowValue c.key (x j) (P j) m (.left (sweepRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / P j,
      (((slotRowValue c.key (x j) (P j) m (.right (sweepRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / P j] : EuclideanSpace ℝ (Fin 2)))
      atTop (𝓝 (WithLp.toLp 2 ![P1624.rowValue c C.1 (.left (sweepRank (mosaicRequests c.key.requests) i)),
        P1624.rowValue c C.1 (.right (sweepRank (mosaicRequests c.key.requests) i))])) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun k => ?_)
    fin_cases k
    · exact l1
    · exact l2
  refine l3.congr' ?_
  have h7 : ∀ᶠ j in atTop, (finiteScales c (x j) (P j) m).2.1 (sweepRank (mosaicRequests c.key.requests) i) < T := by
    refine he.eventually_lt_const ?_
    rw [e1]; exact_mod_cast hT'
  filter_upwards [h7, hP.eventually_gt_atTop 1] with j h8 h9
  have hval := P1311.piece_mem (x := x j) (P := P j) (m := m) hi
  have h10 := P1117.sweep_change (x := x j) (P := P j) (m := m) (all := mosaicRequests c.key.requests) (i := i) (r := .sweep n y z) rfl
    ((h.real j).1.2.1 _ hval)
  have h11 := P1159.sweep_piece (x := x j) (P := P j) (m := m) hi rfl
  change _ = stepWordPath (P j) ((actualSweep (x j) (P j) c.key.requests m (sweepRank (mosaicRequests c.key.requests) i)).map Prod.fst) T
  rw [P966.stepWordPath_apply h9, P1693.word_some h11, List.take_of_length_le, h10]
  · simp only [slotRowValue, h11, Option.map_some, Option.getD_some]
  · rw [List.length_map, List.length_map, Nat.le_floor_iff zero_le]
    have hv := (h.real j).1.2.1 _ hval
    have h12 : (readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) m i (.sweep n y z)).events.length =
        (readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) m i (.sweep n y z)).last -
          (readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) m i (.sweep n y z)).first := hv.2.2.2.2.2.2
    have h13 : (finiteScales c (x j) (P j) m).2.1 (sweepRank (mosaicRequests c.key.requests) i) =
        ((readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) m i (.sweep n y z)).events.length : ℝ) / F05.peelingTime (P j) := by
      rw [h12]
      exact P1693.elapsed_eq (P := P) (x := x) (m := fun _ => m) hi j
    rw [h13, ← P966.mesh_mul h9, NNReal.coe_lt_coe] at h8
    exact (le_div_iff₀ (P163.clockMesh_pos h9)).2 h8.le

/-! ### Terminals -/

theorem frame_ge (B : List ℕ) (s t : ℕ) : B.length ≤ (frameAt B s t).left.length + (frameAt B s t).right.length + 2 := by
  rcases Nat.eq_zero_or_pos B.length with h | h
  · omega
  · have h1 := Nat.mod_lt (s + B.length - t % B.length) h
    simp only [frameAt, List.length_reverse, List.length_drop, List.length_take, List.length_rotate]
    omega

/-- The two sides of a caller have together the perimeter, up to two slots. -/
theorem node_perimeter {k : ℕ} {y : FiniteSample k} (d : FanCaller (ST1.representative y.1.1)) (n : ℕ) {Q : ℝ} (hQ : 1 < Q) (v : ℝ) :
    |P1624.nodePerimeter (.inr (callerNode y d n Q v)) - d.disk.filling.1 / Q| ≤ 2 / Q := by
  have hQ0 : 0 < Q := by linarith
  have h1 := P1560.perim_le (x := y) d n (unit := v) hQ
  have h2 : ((d.disk.filling.1 : ℕ) : ℝ) ≤ P1295.nodePerim (.inr (callerNode y d n Q v)) * Q + 2 := by
    change _ ≤ (callerPath y d Q 0 0 + callerPath y d Q 0 1) * Q + 2
    rw [P1557.path_zero]
    have h3 := frame_ge d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target y).getD d.active))
    rw [P656.boundary_length] at h3
    change _ ≤ (((S48.callerSplit y d).left : ℝ) / Q + ((S48.callerSplit y d).right : ℝ) / Q) * Q + 2
    rw [← add_div, div_mul_cancel₀ _ hQ0.ne']
    exact_mod_cast h3
  change |P1295.nodePerim (.inr (callerNode y d n Q v)) - _| ≤ _
  rw [abs_le]
  constructor
  · have h5 : d.disk.filling.1 / Q ≤ (P1295.nodePerim (.inr (callerNode y d n Q v)) * Q + 2) / Q := by gcongr
    rw [add_div, mul_div_cancel_right₀ _ hQ0.ne'] at h5
    linarith
  · have h4 : P1295.nodePerim (.inr (callerNode y d n Q v)) ≤ d.disk.filling.1 / Q := (le_div_iff₀ hQ0).2 h1
    have : 0 ≤ 2 / Q := by positivity
    linarith

theorem nodePerimeter_continuous : Continuous P1624.nodePerimeter := by
  have h : Continuous fun n : Unit ⊕ S12.PrimaryNode => P1624.nodePath n 0 := P1295.continuous_eval_zero.comp P1771.nodePath_continuous
  exact ((PiLp.continuous_apply 2 _ 0).comp h).add ((PiLp.continuous_apply 2 _ 1).comp h)

end CriticalFK.P2025
