import CriticalFK.P493AreaSplit
import CriticalFK.P156Readout

/-! The outside area is a measurable function of the path and unpicked disks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem component_perimeter {B : S07.Branch S05.D} (hM : S07.MatchedJumps B)
    {t : ℝ≥0} {a : S07.Side} {c : S05.PinchDisk S05.D}
    (hc : S07.jumpComponent B t a = some c) :
    c.perimeter = |S07.sideJump (S07.branchPath B) a t| := by
  unfold S07.jumpComponent at hc
  split_ifs at hc with he
  obtain ⟨c', h', ht, ha⟩ := Nat.find_spec he
  obtain rfl : c' = c := Option.some.inj (h'.symm.trans hc)
  obtain ⟨a', ha', -, hp, -⟩ := hM.1 _ c' h'
  have haa : a' = a := by cases a' <;> cases a <;> simp_all [S07.toBool]
  simpa only [ht, haa] using hp

theorem piece_jumpSize {S : StepData} (h : StepGeometry S) {n : ℕ}
    {c : S05.PinchDisk S05.D} (hc : S.piece n = some c) :
    c.perimeter = S07.jumpSize S.path n := by
  unfold StepData.piece at hc
  unfold S07.jumpSize
  cases he : S07.jumpEnumeration S.path n with
  | none => simp [he] at hc
  | some j =>
    simp only [he] at hc
    exact component_perimeter h.2.2.2.2.2.2.1 hc

theorem piece_none_jumpSize {S : StepData} (h : StepGeometry S) {n : ℕ}
    (hc : S.piece n = none) : S07.jumpSize S.path n = 0 := by
  unfold S07.jumpSize
  cases he : S07.jumpEnumeration S.path n with
  | none => rfl
  | some j =>
    have hh := h.2.2.2.2.2.2.2.2.1 n (by simp [he])
    simp [hc] at hh

def jumpArea (v : S07.CornerPath) (y : ℕ → LoopDisk) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (S07.jumpSize v n ^ 2) * (y n).area univ

theorem area_split_jumps {S : StepData} (h : StepGeometry S)
    (hk : ∀ n, RegularDisk (S.kids n)) :
    S.disk.area univ = ∑' n, jumpArea S.path S.kids n := by
  rw [area_split h hk]
  apply tsum_congr
  intro n
  cases hc : S.piece n with
  | none => simp [jumpArea, piece_none_jumpSize h hc]
  | some c => simp only [Option.elim_some, jumpArea, piece_jumpSize h hc]

theorem measurable_disk_area : Measurable fun y : LoopDisk => y.area univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp measurable_fst.fst.snd.fst)

theorem measurable_totalArea : Measurable LoopDisk.totalArea :=
  measurable_disk_area.ennreal_toReal

theorem measurable_jumpArea {X : Type*} [MeasurableSpace X]
    {v : X → S07.CornerPath} {y : X → ℕ → LoopDisk}
    (hv : Measurable v) (hy : ∀ n, Measurable fun x => y x n) (n : ℕ) :
    Measurable fun x => jumpArea (v x) (y x) n :=
  (((P156.measurable_jumpSize n).comp hv).pow_const 2).ennreal_ofReal.mul
    (measurable_disk_area.comp (hy n))

def outsideMass (v : S07.CornerPath) (y : ℕ → LoopDisk) (j : Option ℕ) : ℝ≥0∞ :=
  ∑' n, if j = some n then 0 else jumpArea v y n

def outsideArea (v : S07.CornerPath) (y : ℕ → LoopDisk) (j : Option ℕ) : ℝ :=
  (outsideMass v y j).toReal

theorem measurable_outsideArea {X : Type*} [MeasurableSpace X]
    {v : X → S07.CornerPath} {y : X → ℕ → LoopDisk} {j : X → Option ℕ}
    (hv : Measurable v) (hy : ∀ n, Measurable fun x => y x n) (hj : Measurable j) :
    Measurable fun x => outsideArea (v x) (y x) (j x) := by
  apply Measurable.ennreal_toReal
  apply Measurable.tsum
  intro n
  exact Measurable.ite (hj (measurableSet_singleton _)) measurable_const
    (measurable_jumpArea hv hy n)

theorem outsideMass_congr {v : S07.CornerPath} {y y' : ℕ → LoopDisk} {j : Option ℕ}
    (h : ∀ n, j ≠ some n → y n = y' n) : outsideMass v y j = outsideMass v y' j := by
  apply tsum_congr
  intro n
  by_cases hn : j = some n
  · simp [hn]
  · simp [hn, jumpArea, h n hn]

theorem area_split_outside {S : StepData} (h : StepGeometry S)
    (hk : ∀ n, RegularDisk (S.kids n)) (j : ℕ) :
    S.disk.totalArea = outsideArea S.path S.kids (some j) +
      S07.jumpSize S.path j ^ 2 * (S.kids j).totalArea := by
  classical
  have he := area_split_jumps h hk
  rw [ENNReal.tsum_eq_add_tsum_ite j] at he
  have he' : S.disk.area univ =
      jumpArea S.path S.kids j + outsideMass S.path S.kids (some j) := by
    refine he.trans (congrArg (fun t => jumpArea S.path S.kids j + t) ?_)
    apply tsum_congr
    intro n
    by_cases hn : n = j
    · subst n; simp
    · simp [hn, Ne.symm hn]
  haveI : IsFiniteMeasure S.disk.area := by unfold LoopDisk.area; infer_instance
  have hf : S.disk.area univ ≠ ∞ := measure_ne_top _ _
  have hm : outsideMass S.path S.kids (some j) ≠ ∞ := by
    rw [he', ENNReal.add_ne_top] at hf
    exact hf.2
  have hj : jumpArea S.path S.kids j ≠ ∞ := by
    rw [he', ENNReal.add_ne_top] at hf
    exact hf.1
  unfold LoopDisk.totalArea
  rw [he', ENNReal.toReal_add hj hm]
  simp only [jumpArea, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), outsideArea]
  exact add_comm _ _

#print axioms area_split_outside
#print axioms measurable_outsideArea
end CriticalFK.P493
