import CriticalFK.P492Geometry
import CriticalFK.P156Readout

/-! A countable reading of the cells, their charts, and their masses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

def Addr : ℕ → Type
  | 0 => Unit
  | d + 1 => ℕ × Addr d

instance addr_countable (d : ℕ) : Countable (Addr d) := by
  induction d with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ d ih => exact inferInstanceAs (Countable (ℕ × Addr d))

variable {Ω : Type} [MeasurableSpace Ω]

def node (T : TreeSpace Ω) : {d : ℕ} → Addr d → Ω → Ω
  | 0, _, ω => ω
  | _ + 1, a, ω => node T a.2 (T.shift a.1 ω)

def chart (T : TreeSpace Ω) : {d : ℕ} → Addr d → Ω → ℂ → ℂ
  | 0, _, _ => id
  | _ + 1, a, ω => T.map ω a.1 ∘ chart T a.2 (T.shift a.1 ω)

def scale (T : TreeSpace Ω) : {d : ℕ} → Addr d → Ω → ℝ
  | 0, _, _ => 1
  | _ + 1, a, ω => S07.jumpSize (T.path ω) a.1 * scale T a.2 (T.shift a.1 ω)

def active (T : TreeSpace Ω) : {d : ℕ} → Addr d → Ω → Prop
  | 0, _, _ => True
  | _ + 1, a, ω => 0 < S07.jumpSize (T.path ω) a.1 ∧ active T a.2 (T.shift a.1 ω)

def mass (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (ω : Ω) : ℝ :=
  scale T a ω ^ 2 * (T.disk (node T a ω)).totalArea

theorem jumpSize_eq {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω))
    {j : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) :
    S07.jumpSize (T.path ω) j = c.perimeter := by
  obtain ⟨a, ha, -, hp⟩ := piece_data h hc
  simp only [S07.jumpSize, ha]
  exact hp.symm

theorem piece_isSome_iff {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) (j : ℕ) :
    (T.piece ω j).isSome ↔ 0 < S07.jumpSize (T.path ω) j := by
  constructor
  · intro hj
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
    rw [jumpSize_eq h hc]
    exact piece_perimeter_pos h hc
  · intro hj
    apply h.2.2.2.2.2.2.2.2.1 j
    cases he : S07.jumpEnumeration (T.path ω) j with
    | none => simp [S07.jumpSize, he] at hj
    | some q => simp

theorem measurable_ext (f : S07.ClosureMap) : Measurable (ext f) := by
  have h := (continuousOn_ext f).measurable_piecewise
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℂ => (0 : ℂ)) _) Metric.isClosed_closedBall.measurableSet
  convert h using 1
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [Set.piecewise, S48.ext, hz]

theorem measurable_chart (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (ω : Ω) :
    Measurable (chart T a ω) := by
  induction d generalizing ω with
  | zero => exact measurable_id
  | succ d ih => exact (measurable_ext (T.shut ω a.1)).comp (ih a.2 (T.shift a.1 ω))

theorem measurable_node {T : TreeSpace Ω} (hT : IsDiskTree T) {d : ℕ} (a : Addr d) :
    Measurable (node T a) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih => exact (ih a.2).comp (hT.2.2.2.1 a.1)

theorem measurable_scale {T : TreeSpace Ω} (hT : IsDiskTree T) {d : ℕ} (a : Addr d) :
    Measurable (scale T a) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    exact ((P156.measurable_jumpSize a.1).comp hT.2.2.1).mul
      ((ih a.2).comp (hT.2.2.2.1 a.1))

theorem scale_nonneg (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (ω : Ω) : 0 ≤ scale T a ω := by
  induction d generalizing ω with
  | zero => exact zero_le_one
  | succ d ih =>
    apply mul_nonneg _ (ih a.2 _)
    unfold S07.jumpSize
    cases S07.jumpEnumeration (T.path ω) a.1 <;> simp

theorem scale_pos_iff (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (ω : Ω) :
    0 < scale T a ω ↔ active T a ω := by
  induction d generalizing ω with
  | zero => simp [scale, active]
  | succ d ih =>
    have hq : 0 ≤ S07.jumpSize (T.path ω) a.1 := by
      unfold S07.jumpSize; cases S07.jumpEnumeration (T.path ω) a.1 <;> simp
    simp only [scale, mul_pos_iff, not_lt.mpr hq, false_and, or_false, active, ih]

theorem chart_closed {T : TreeSpace Ω} {d : ℕ} {ω : Ω} (h : Her T d ω)
    (a : Addr d) (ha : active T a ω) :
    MapsTo (chart T a ω) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  induction d generalizing ω with
  | zero => exact mapsTo_id _
  | succ d ih =>
    exact (map_closed h.1 ((piece_isSome_iff h.1 a.1).2 ha.1)).comp
      (ih (h.2 a.1) a.2 ha.2)

theorem continuousOn_chart {T : TreeSpace Ω} {d : ℕ} {ω : Ω} (h : Her T d ω)
    (a : Addr d) (ha : active T a ω) : ContinuousOn (chart T a ω) (Metric.closedBall 0 1) := by
  induction d generalizing ω with
  | zero => exact continuous_id.continuousOn
  | succ d ih =>
    exact (continuousOn_ext (T.shut ω a.1)).comp
      (ih (h.2 a.1) a.2 ha.2) (chart_closed (h.2 a.1) a.2 ha.2)

theorem cells_eq {T : TreeSpace Ω} {d : ℕ} {ω : Ω} (h : Her T d ω) :
    cells T d ω = {K | ∃ a : Addr d, active T a ω ∧ K = chart T a ω '' Metric.closedBall 0 1} := by
  induction d generalizing ω with
  | zero => ext K; simp [cells, Addr, active, chart]
  | succ d ih =>
    ext K
    constructor
    · rintro ⟨j, hj, K', hK', rfl⟩
      rw [ih (h.2 j)] at hK'
      obtain ⟨a, ha, rfl⟩ := hK'
      refine ⟨(j, a), ⟨(piece_isSome_iff h.1 j).1 hj, ha⟩, ?_⟩
      exact image_image _ _ _
    · rintro ⟨⟨j, a⟩, hj, rfl⟩
      refine ⟨j, (piece_isSome_iff h.1 j).2 hj.1, chart T a (T.shift j ω) '' Metric.closedBall 0 1, ?_, ?_⟩
      · rw [ih (h.2 j)]; exact ⟨a, hj.2, rfl⟩
      · simpa only [chart, Function.comp_def] using
          (image_image (T.map ω j) (chart T a (T.shift j ω)) (Metric.closedBall 0 1)).symm

#print axioms cells_eq
end CriticalFK.P492
