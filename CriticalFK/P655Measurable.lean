import CriticalFK.P655Numbers
import CriticalFK.P655Frames
import CriticalFK.P482Frame

/-! P655: `S48.FanMeasurable`. Everything which sees the frame is a Borel relation of the sample and a code of the frame; the frame is projected out. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48 S07 ST3

local instance closedsMS_meas : MeasurableSpace (Closeds Sphere) := borel _
local instance closedsBS_meas : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem fresh_root (z : Z) : Φ.Fresh z [] ↔ Φ.start = none := by
  have : (Φ.rim z []).birth = [] := by
    change (startRim Φ.start).birth = []
    cases Φ.start <;> rfl
  simp [FanSpace.Fresh, this]

theorem rooted_root (z : Z) : Φ.rooted z [] =
    if Φ.start = none then turn (-Φ.marks z [] 0) (T.disk (Φ.node z [])) else T.disk (Φ.node z []) := by
  simp only [FanSpace.rooted, fresh_root]

theorem rooted_measurable (h : IsFan Φ) : Measurable fun z => Φ.rooted z [] := by
  simp only [rooted_root]
  have h1 : Measurable fun z => T.disk (Φ.node z []) := h.1.2.1.comp (h.2.2.2.2.1 [])
  split_ifs
  · exact P660.measurable_turn2.comp ((marks_measurable h [] 0).neg.prodMk h1)
  · exact h1

theorem regular_turn {y : LoopDisk} (h : RegularDisk y) (u : ℝ) : RegularDisk (turn u y) :=
  ⟨mem_sphere_zero_iff_norm.2 (P482.label_norm h u), h.2⟩

theorem rooted_regular (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, RegularDisk (Φ.rooted z []) := by
  filter_upwards [typical_ae h] with z hz
  have h1 : RegularDisk (T.disk (Φ.node z [])) := (hz []).1.1.1
  rw [rooted_root]
  split_ifs
  · exact regular_turn h1 _
  · exact h1

variable {D : S08.Filling}

/-- The clause of `CallersNear` on the cells. -/
def CellsIn (Φ : FanSpace T Z) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : I01.Seeds) (z : Z) (F : Frame D) : Prop :=
  ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, (i : ℝ) < 1 / ε) → ∀ c, fanFrom F.cap u w a = some c →
    ∀ p ∈ c.disk.cell, F.place p ∈ Metric.thickening ε (cellK Φ a z : Set Sphere)

/-- The other clauses. -/
def NumsNear (Φ : FanSpace T Z) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : I01.Seeds) (J : I01.JoinedDisk D.1 D.2) (z : Z) : Prop :=
  ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, (i : ℝ) < 1 / ε) → ∃ c, fanFrom J u w a = some c ∧
    Num Φ ε D.1 (areaUnit D.1) 1 (seeded J u) c z a (a.length < d)

theorem near_cell_iff (h : IsFan Φ) {z : Z} (hz : Typical Φ z) (a : List ℕ) (ε : ℝ) (s : Sphere) :
    (∃ w ∈ Metric.closedBall (0 : ℂ) 1, dist s (OnePoint.some (Φ.view z a w)) < ε) ↔
      s ∈ Metric.thickening ε (cellK Φ a z : Set Sphere) := by
  rw [cellK_eq h hz, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨w, hw, hd⟩; exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hd⟩
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hd⟩; exact ⟨w, hw, hd⟩

theorem callers_iff (h : IsFan Φ) {z : Z} (hz : Typical Φ z) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : I01.Seeds) (F : Frame D) :
    CallersNear Φ w d ε (D, u) F z ↔ NumsNear Φ w d ε u F.cap z ∧ CellsIn Φ w d ε u z F := by
  constructor
  · intro H
    refine ⟨fun a h1 h2 => ?_, fun a h1 h2 c hc p hp => ?_⟩
    · obtain ⟨c, hc, hn⟩ := H a h1 h2
      exact ⟨c, hc, ((callerNear_iff ..).1 hn).1⟩
    · obtain ⟨c', hc', hn⟩ := H a h1 h2
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
      exact (near_cell_iff h hz a ε _).1 (((callerNear_iff ..).1 hn).2 p hp)
  · rintro ⟨H1, H2⟩ a h1 h2
    obtain ⟨c, hc, hn⟩ := H1 a h1 h2
    exact ⟨c, hc, (callerNear_iff ..).2 ⟨hn, fun p hp => (near_cell_iff h hz a ε _).2 (H2 a h1 h2 c hc p hp)⟩⟩

theorem null_nums (h : IsFan Φ) (w : Option (ℕ × ℕ)) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (u : I01.Seeds) (J : I01.JoinedDisk D.1 D.2) :
    NullMeasurableSet {z | NumsNear Φ w d ε u J z} Φ.law := by
  refine P484.null_all fun a => P484.null_all fun _ => P484.null_all fun _ => ?_
  cases hc : fanFrom J u w a with
  | none => simpa using P484.null_const False
  | some c => simpa using null_num h hε D.1 (areaUnit D.1) 1 (seeded J u) c a (a.length < d)

theorem measurable_cellsIn (h : IsFan Φ) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : I01.Seeds) (F : Frame D) :
    MeasurableSet {p : Z × P493.FrameCode F | CellsIn Φ w d ε u p.1 (p.2.frame F)} := by
  refine P493.measurable_all fun a => P493.measurable_const_imp _ (P493.measurable_const_imp _ ?_)
  change MeasurableSet {p : Z × P493.FrameCode F | ∀ c, fanFrom F.cap u w a = some c →
    ∀ q ∈ c.disk.cell, (p.2.frame F).place q ∈ Metric.thickening ε (cellK Φ a p.1 : Set Sphere)}
  cases hc : fanFrom F.cap u w a with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, forall_eq']
    exact measurable_cell_near F Prod.snd measurable_snd (compact_cell c.disk) (fun p : Z × P493.FrameCode F => cellK Φ a p.1)
      ((measurable_cellK h a).comp measurable_fst) ε

theorem null_case (h : IsFan Φ) {I : Type} [Countable I] (R : I → Z → Set ℂ) (K : I → Z → Closeds Sphere) (hK : ∀ i, Measurable (K i))
    (hR : ∀ i z, (K i z : Set Sphere) = OnePoint.some '' R i z) (w : Option (ℕ × ℕ)) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (u : I01.Seeds)
    (J : I01.JoinedDisk D.1 D.2) (E : Z → Frame D → Prop)
    (hE : ∀ F : Frame D, MeasurableSet {p : Z × P493.FrameCode F | E p.1 (p.2.frame F)}) :
    NullMeasurableSet {z | ∃ F : Frame D, F.cap = J ∧ SpatialNear ε (range fun i => R i z) F (Φ.rooted z []) ∧ E z F ∧
      CallersNear Φ w d ε (D, u) F z} Φ.law := by
  have := h.2.2.2.1
  refine ((null_nums h w d hε u J).inter (null_frames Φ.law J (fun z => Φ.rooted z []) (rooted_measurable h) R K hK hR (rooted_regular h) ε
    (fun z F => E z F ∧ CellsIn Φ w d ε u z F) fun F _ => (hE F).inter (measurable_cellsIn h w d ε u F))).congr ?_
  filter_upwards [typical_ae h] with z hz
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, F, rfl, h2, h3, h4⟩
    exact ⟨F, rfl, h2, h3, (callers_iff h hz w d ε u F).2 ⟨h1, h4⟩⟩
  · rintro ⟨F, rfl, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := (callers_iff h hz w d ε u F).1 h4
    exact ⟨h5, F, rfl, h2, h3, h6⟩

/-- **T3′.** -/
theorem FanMeasurable_of : CriticalFK.S48.FanMeasurable := by
  rintro Ω Z _ _ T Φ h w d ε hε ⟨D, u⟩
  cases hJ : I01.joinedDisk D.2 with
  | none =>
    refine ⟨?_, ?_⟩
    · convert P484.null_const (μ := Φ.law) False using 1
      ext z
      simp only [mem_ofPred_eq, iff_false]
      rintro ⟨F, hF, -⟩
      exact absurd (hF.symm.trans hJ) (by simp)
    · convert P484.null_const (μ := Φ.law) False using 1
      ext z
      simp only [mem_ofPred_eq, iff_false]
      rintro ⟨F, hF, -⟩
      exact absurd (hF.symm.trans hJ) (by simp)
  | some J =>
    have hcap : ∀ F : Frame D, I01.joinedDisk D.2 = some F.cap ↔ F.cap = J := fun F => by
      rw [hJ, Option.some.injEq, eq_comm]
    constructor
    · refine (null_case h (I := {a : List ℕ // a.length = d}) (fun a z => vmap Φ z [] a.1 '' Metric.closedBall 0 1)
        (fun a => cellK Φ a.1) (fun a => measurable_cellK h a.1) (fun a z => cellK_coe h a.1 z) w d hε u J (fun _ _ => True)
        fun F => MeasurableSet.const True).congr ?_
      filter_upwards [typical_ae h] with z hz
      have hc : (range fun a : {a : List ℕ // a.length = d} => vmap Φ z [] a.1 '' Metric.closedBall 0 1) = Φ.cells d z := by
        ext S
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, ((view_eq hz a.1 []).image_eq).symm⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, ((view_eq hz a []).image_eq).symm⟩
      refine propext (exists_congr fun F => ?_)
      rw [hc, ← hcap F]
      simp only [true_and]
    · have hn := null_case h (I := Empty) (fun a _ => a.elim) (fun a _ => a.elim) (fun a => a.elim) (fun a _ => a.elim) none d hε u J
        (fun z F => AreaNear ε ∅ F (Φ.rooted z []))
        fun F => measurable_area_near F Prod.snd measurable_snd (fun p : Z × P493.FrameCode F => Φ.rooted p.1 [])
          ((rooted_measurable h).comp measurable_fst) hε.le
      convert hn using 1
      ext z
      refine exists_congr fun F => ?_
      rw [range_eq_empty, ← hcap F]

end CriticalFK.P655
#print axioms CriticalFK.P655.FanMeasurable_of
