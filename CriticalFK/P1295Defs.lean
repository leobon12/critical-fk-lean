import CriticalFK.P1295Root
import CriticalFK.P1333Paths
import CriticalFK.P1289Readers

/-! P1295: the perimeter of a node, the hypothetical query run in the ORIGINAL map, and the
event that a window of positive size around the target survives the birth of a child. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

/-- Sum of the two side lengths at time zero; an absent node has perimeter zero. -/
def nodePerim : Unit ⊕ S12.PrimaryNode → ℝ
  | .inl _ => 0
  | .inr v => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1

theorem continuous_eval_zero : Continuous fun w : S12.SidePath => w 0 :=
  continuous_iff_seqContinuous.2 fun _ w h =>
    P443.tendsto_eval h (e := fun _ => 0) tendsto_const_nhds (P1333.right_zero w)

theorem continuous_nodePerim : Continuous nodePerim := by
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  have h : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 :=
    continuous_eval_zero.comp (by fun_prop)
  have h' (i : Fin 2) : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact ((h' 0).comp h).add ((h' 1).comp h)

theorem continuous_nodeArea : Continuous nodeArea :=
  continuous_sum_dom.2 ⟨continuous_const, by
    show Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1
    fun_prop⟩

/-- The perimeter is a coordinate of the shape. -/
theorem perim_of_shape {v w : Unit ⊕ S12.PrimaryNode} (h : nodeShape v = nodeShape w) :
    nodePerim v = nodePerim w := by
  cases v <;> cases w <;> simp only [nodeShape, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · rfl
  · simp only [nodePerim]
    rw [show _ = _ from h.2.2.2.2.2]

/-- The caller of `diskQueryCaller`, started in the disk D of the original map: source and
window are positions on the rim of D, the pool is the birth pool of D. -/
def mapQuery {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1))
    (q : DiskEntry) : FanCaller (ST1.representative x.1.1) :=
  { freshCaller x D true with
    sourceIndex := ((cyclicSlot D.filling.1 q.1).map Fin.val).getD 0
    originalRim := D.boundary
    eligible := D.boundary.filter fun a => q.Asks ((D.boundary.idxOf a : ℝ) / D.filling.1)
    fresh := false }

/-- The address a lies at or below the child k of the inherited caller c' (address b). The
child is detached by the event e of c'. All slots of the rim of the entry within η of some
interior position s stay on the survivor of e, none is its active slot or lies on the child. -/
def ArcGood (η P : ℝ) (x : PalmSample) (d : FanCaller (ST1.representative x.2.1.1.1))
    (a : S12.Address) : Prop :=
  d.disk.boundary.Nodup ∧ 1 / η + 2 ≤ d.disk.filling.1 ∧
  ∃ (b : S12.Address) (k : ℕ) (r : S12.Address) (c' : FanCaller (ST1.representative x.2.1.1.1))
    (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : ℝ),
    a = b ++ k :: r ∧ descendCaller x.2.1 d b = some c' ∧ c'.fresh = false ∧
    e ∈ callerTrace x.2.1 c' ∧
    (callerChildren x.2.1 c')[k]? = some (detachedCaller x.2.1 c' e) ∧
    (r ≠ [] → (detachedCaller x.2.1 c' e).fresh = true) ∧
    0 < e.child.filling.1 ∧
    η ≤ nodePerim (callerTree x.2.1 d P (pairAreaUnit P) (b ++ [k])) ∧
    2 * η ≤ s ∧ s ≤ 1 ∧
    ∀ g ∈ d.disk.boundary, |(d.disk.boundary.idxOf g : ℝ) / d.disk.filling.1 - s| ≤ η →
      (g ∈ e.after.disk.boundary ∧ g ≠ e.after.frame.active) ∧ g ∉ e.child.boundary

/-- Entry number i of block b in the finite map of size number j. -/
def finiteEntry {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (j i : ℕ) (z : Ω × MosaicMarks) :
    Option (FanCaller (ST1.representative (p.finite j z.1).2.1.1.1)) :=
  blockEntry c b (p.finite j z.1) (p.scale j) z.2 i

/-- The payload of block b in the finite map of size number j. -/
def finitePayload {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (b : Fin c.blocks) (j : ℕ) (z : Ω × MosaicMarks) : BlockPayload :=
  (actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)).2

/-- The number of the query with source zero and target window [l,r]. -/
def windowQuery (l r : ℚ) : ℕ := windowsCode [(l,r)]

theorem diskEntryQuery_window (l r : ℚ) : diskEntryQuery (windowQuery l r) = (0,[((l : ℝ),(r : ℝ))]) := by
  simp [windowQuery]

section reads
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (c : FiniteChartCode) (b : Fin c.blocks) (j i : ℕ) (z : Ω × MosaicMarks)

theorem finite_continuation : continuation c b i (finiteJointAt p F c j z) =
    ((finiteEntry p c b j i z).map fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
      (pairAreaUnit (p.scale j))).getD S12.emptyPrimary := rfl

theorem finite_payload : ((finiteJointAt p F c j z).2.1 b).2 = finitePayload p F c b j z := rfl

theorem finite_mode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 =
    (((finiteEntry p c b j i z).map (callerMode (p.finite j z.1).2.1)).getD freshMode).1 := rfl

theorem mode_entry (h : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 = false) :
    ∃ d, finiteEntry p c b j i z = some d ∧ d.fresh = false := by
  rw [finite_mode] at h
  cases hd : finiteEntry p c b j i z with
  | none => simp [hd, freshMode] at h
  | some d =>
    refine ⟨d, rfl, ?_⟩
    by_contra hf
    have hf' : d.fresh = true := by simpa using hf
    simp [hd, callerMode, hf'] at h
end reads

/-- The root area is a closed relation between payload and continuation, exact at finite size. -/
theorem finite_root {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (b : Fin c.blocks) (bound j i : ℕ) {z : Ω × MosaicMarks}
    (hz : z ∈ finiteChartEvent p c bound j) :
    nodeArea (continuation c b i (finiteJointAt p F c j z) []) =
      (((finiteJointAt p F c j z).2.1 b).2.1 i).2.1 := by
  have h := entry_area (b := b) hz.2 i
  exact h

end CriticalFK.P1295
