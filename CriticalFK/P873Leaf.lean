import CriticalFK.P873Outline
import CriticalFK.P872Disk
import CriticalFK.P661Cylinder
import CriticalFK.P661Caller

/-! P873: a caller which is kept as a whole: one terminal at its birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P873
open I01

def leaf (n : S12.Address) : Block := ⟨[.terminal n .start], [0]⟩

theorem leaf_get {n : S12.Address} {i r} (h : (leaf n).q[i]? = some r) :
    i = 0 ∧ r = .terminal n .start := by
  rcases i with - | i
  · simpa [leaf, eq_comm] using h
  · simp [leaf] at h

theorem leaf_named (n : S12.Address) : (leaf n).Named n := by
  refine ⟨⟨rfl, fun i r h _ => ?_, by simp [leaf]⟩, ?_⟩
  · obtain ⟨rfl, -⟩ := leaf_get h
    rfl
  · simp [leaf, IsCentral, MosaicRequest.address]

/-- No marks. -/
theorem leaf_marks (n : S12.Address) (c : ℕ) : (leaf n).Marks c := by
  have h : ∀ r ∈ (leaf n).q, ∀ (lo hi : ℚ) (k : ℕ), MosaicTime.mark lo hi k ∉ r.times := by
    simp [leaf, MosaicRequest.times]
  exact ⟨fun i j a b hi hj _ _ _ _ _ h1 _ => absurd h1 (h a (List.mem_of_getElem? hi) _ _ _),
    fun r hr _ _ _ h1 => absurd h1 (h r hr _ _ _)⟩

/-- The first state of a caller. -/
def birth (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1)) :
    PeelState (ST1.representative x.2.1.1.1) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩

theorem state_zero {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) :
    mosaicState x n 0 = some (birth x c) := by
  simp [mosaicState, hc, birth]

section
variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}
  (hc : mosaicCaller x n = some c) (P : ℝ) (u : Seeds)
include hc

theorem leaf_after :
    ((leaf n).piece x P u 0 (.terminal n .start)).after = some (birth x c) := state_zero hc

theorem leaf_cell : ((leaf n).piece x P u 0 (.terminal n .start)).cell = c.disk.cell := by
  change ((mosaicState x n 0).map (·.disk.cell)).getD ∅ = _
  rw [state_zero hc]
  rfl

theorem leaf_darts : ((leaf n).piece x P u 0 (.terminal n .start)).ownedDarts =
    range c.disk.dart := by
  change ((mosaicState x n 0).map fun z => range z.disk.dart).getD ∅ = _
  rw [state_zero hc]
  rfl

/-- A whole disk is its own chart. -/
theorem leaf_chart (hP : 0 < P) (hg : P874.Good c.disk) (hl : 0 < c.disk.filling.1) :
    ChartAt x P u n (leaf n) ∅ where
  live := ⟨c, hc, hl⟩
  good :=
    { valid := fun i r hr => by
        obtain ⟨rfl, rfl⟩ := leaf_get hr
        have h := state_zero hc
        exact ⟨hP, Option.isSome_iff_exists.mpr ⟨_, h⟩, Option.isSome_iff_exists.mpr ⟨_, h⟩,
          ⟨trivial, by simp, by simp⟩, fun h => absurd rfl h⟩
      separate := fun i r j s hr hs hij =>
        absurd ((leaf_get hr).1.trans (leaf_get hs).1.symm) hij
      apart := fun i r j s hr hs hij =>
        absurd ((leaf_get hr).1.trans (leaf_get hs).1.symm) hij
      alive := fun i a t h => by
        obtain ⟨rfl, h⟩ := leaf_get h
        cases h
        exact ⟨_, leaf_after hc P u, hl⟩ }
  inside i r hr := by
    obtain ⟨rfl, rfl⟩ := leaf_get hr
    rw [stuff, leaf_cell hc, leaf_darts hc]
    have hn : nameDarts x n = range c.disk.dart := by simp [nameDarts, hc]
    rw [hn]
    refine union_subset subset_rfl ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hg.inside_iff t).mp ht
  cover z hz := by
    refine Or.inl ⟨0, _, rfl, ?_⟩
    rw [leaf_cell hc]
    simpa [nameCell, hc] using hz
  kids s hs := by simp at hs
  kids_apart s hs := by simp at hs
end

/-- Disks of primary callers. -/
theorem good_caller {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) :
    P874.Good c.disk := (P872.exact_caller x a h).2

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem frame_lengths (l : List ℕ) (s t : ℕ) :
    (frameAt l s t).lengths.left + (frameAt l s t).lengths.right ≤ l.length ∧
      l.length ≤ (frameAt l s t).lengths.left + (frameAt l s t).lengths.right + 2 := by
  simp only [frameAt, S08.SlotFrame.lengths, List.length_reverse, List.length_drop,
    List.length_take, List.length_rotate]
  omega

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

/-- The piece number `i` is the whole disk of the primary caller `a`. -/
def Keeps (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) (a : S12.Address) : Prop :=
  retainedTerminal h i = true ∧ ∀ᶠ j in atTop, ∃ c q z, finiteCaller (p.finite j ω) a = some c ∧
    (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = some q ∧
    q.cell = c.disk.cell ∧ q.after = some z ∧ z.disk = c.disk

/-- Perimeter and area of a kept disk converge to those of the node. -/
theorem kept_limits {h : ℕ} {m : MosaicMarks} {i : ℕ} {a : S12.Address} {v : S12.PrimaryNode}
    (hk : Keeps p ω h m i a) (hP : Tendsto p.scale atTop atTop)
    (hv : (p.limit ω).tree a = .inr v)
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    Tendsto (fun j => retainedPerimeter p j ω h m i) atTop (𝓝 ((p.limit ω).perimeter a)) ∧
    Tendsto (fun j => retainedArea p j ω h m i) atTop (𝓝 ((p.limit ω).area a)) := by
  obtain ⟨hlim, -⟩ := node_limit hv hnode
  constructor
  · have hc1 : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) := by fun_prop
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
    have key : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧
        retainedPerimeter p j ω h m i = (c.disk.filling.1 : ℝ) / p.scale j := by
      filter_upwards [hk.2] with j ⟨c, q, z, hc, hq, _, hz, hzc⟩
      refine ⟨c, hc, ?_⟩
      unfold retainedPerimeter mosaicPieceAt
      rw [hq, Option.bind_some, hz, Option.map_some, Option.getD_some, hzc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_
    · filter_upwards [key, hP.eventually_gt_atTop 1] with j ⟨c, hc, he⟩ hj1
      rw [he]; exact (node_length hc hj1 _ v).1
    · filter_upwards [key, hP.eventually_gt_atTop 1] with j ⟨c, hc, he⟩ hj1
      rw [he]; exact (node_length hc hj1 _ v).2
  · have hav : (p.limit ω).area a = v.2.2.2.2.2.1 := by
      simp [PrimaryLimit.area, PrimaryLimit.node, hv]
    have hc : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.1) := by fun_prop
    rw [hav]
    refine ((hc.tendsto _).comp hlim).congr' ?_
    filter_upwards [hk.2] with j ⟨c, q, z, hc, hq, hcell, _, _⟩
    have hcard := (good_caller hc).card_inside (P505.finiteCaller_injective _ _ hc)
    have e4 : finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a =
        .inr (callerNode (p.finite j ω).2.1 c (Encodable.encode a) (p.scale j)
          (pairAreaUnit (p.scale j))) := by
      simp only [finitePrimary, hc]
    simp only [Function.comp, e4]
    unfold retainedArea mosaicPieceAt
    rw [hq, Option.map_some, Option.getD_some]
    change ENNReal.ofReal (pairAreaUnit (p.scale j) * (S03.diskVolume c.disk.filling.2 : ℝ)) =
      ENNReal.ofReal (pairAreaUnit (p.scale j) *
        ((Finset.univ.filter (fun t : ST1.Flag (ST4.size (p.finite j ω).1) =>
        range (ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val t) ⊆
          q.cell)).card : ℝ) / 2)
    rw [hcell, hcard]
    congr 1
    push_cast
    ring

end CriticalFK.P873
