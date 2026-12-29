import CriticalFK.P38PointSurvival
import CriticalFK.P38ConformalRadius

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1093
open S10 P38

def step (b : Bool) : ℝ := (if b then 1 else -1) * (2 * heightGap)

def Cylinder (s : ℕ → Bool) (n : ℕ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ i < n, (pointState U c k 0 (i + 1)).2 = (pointState U c k 0 i).2 + step (s i)

def ambientPoint (W : Window) (p : Window × ℝ × Fld W) : ℕ → Window × ℝ
  | 0 => (p.1, p.2.1)
  | n + 1 =>
    let q := ambientPoint W p n
    let A := P202.firstLayer W (q.1, q.2, p.2.2)
    let i := cellIndexAt q.1 A 0
    (cell q.1 A i, A.label i)

theorem ambientPoint_le (W : Window) (p : Window × ℝ × Fld W) (n : ℕ) :
    (ambientPoint W p n).1 ≤ p.1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (P202.cell_le' _ _ _).trans ih

theorem ambientPoint_spec {W : Window} {p : Window × ℝ × Fld W} (hp : p.1 ≤ W)
    (n : ℕ) : ambientPoint W p n = pointState p.1 p.2.1 (restrictField p.1 p.2.2) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hq := (ambientPoint_le W p n).trans hp
    have he := P202.firstLayer_of_le
      (p := ((ambientPoint W p n).1, (ambientPoint W p n).2, p.2.2)) hq
    let next (q : Window × ℝ) : Window × ℝ :=
      let A := twoValued q.1 q.2 (2 * heightGap) (2 * heightGap)
        (restrictField q.1 p.2.2)
      (cell q.1 A (cellIndexAt q.1 A 0), A.label (cellIndexAt q.1 A 0))
    have hn : ambientPoint W p (n + 1) = next (ambientPoint W p n) := by
      simp only [ambientPoint, he, next]
    rw [hn, ih]
    dsimp only [next]
    rw [← P202.restrict_restrict hp
      (pointState_antitone p.1 p.2.1 (restrictField p.1 p.2.2) 0 (Nat.zero_le n))]
    rfl

theorem measurable_ambientPoint (hF : TwoValuedFamilySpec twoValuedFamily)
    (W : Window) (n : ℕ) : Measurable (fun p => ambientPoint W p n) := by
  induction n with
  | zero => exact measurable_fst.prodMk measurable_snd.fst
  | succ n ih =>
    have hA := (P202.measurable_firstLayer hF W).comp
      (ih.fst.prodMk (ih.snd.prodMk measurable_snd.snd))
    have hi := measurable_cellIndexAt.comp
      ((ih.fst.prodMk hA).prodMk (measurable_const (a := (0 : ℂ))))
    have hc : Measurable (fun p : (Window × Layer) × ℕ => cell p.1.1 p.1.2 p.2) :=
      measurable_from_prod_countable_left P202.measurable_cell
    have hl : Measurable (fun p : Layer × ℕ => p.1.label p.2) :=
      measurable_from_prod_countable_left P202.measurable_label_apply
    exact (hc.comp ((ih.fst.prodMk hA).prodMk hi)).prodMk (hl.comp (hA.prodMk hi))

theorem measurable_cylinder (hF : TwoValuedFamilySpec twoValuedFamily)
    (s : ℕ → Bool) (n : ℕ) : MeasurableLocalProperty (Cylinder s n) := by
  intro W
  have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have hc : MeasurableSet {p : Window × ℝ × Fld W | ∀ i < n,
      (ambientPoint W p (i + 1)).2 = (ambientPoint W p i).2 + step (s i)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_ambientPoint hF W (i + 1)).snd
        ((measurable_ambientPoint hF W i).snd.add_const _)
  convert hle.inter hc using 1
  ext p
  by_cases hp : p.1 ≤ W
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, Cylinder, ambientPoint_spec hp]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

theorem measurable_local_height_eq {R : (U : Window) → ℝ → Fld U → Prop}
    (hR : MeasurableLocalProperty R) (d : ℝ) :
    MeasurableLocalProperty (fun U c k => c = d ∧ R U c k) := by
  intro W
  convert (measurableSet_eq_fun measurable_snd.fst measurable_const).inter (hR W) using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

theorem pointChild_iff {R : (U : Window) → ℝ → Fld U → Prop}
    {U : Window} {c : ℝ} {k : Fld U}
    (hz : (0 : ℂ) ∈ points (pointState U c k 0 1).1) :
    PointChild R 0 U c k ↔ R (pointState U c k 0 1).1
      (pointState U c k 0 1).2 (restrictField (pointState U c k 0 1).1 k) := by
  let i := cellIndexAt U (rootLayer U c k) 0
  have he : pointState U c k 0 1 =
      (cell U (rootLayer U c k) i, (rootLayer U c k).label i) := by
    simp only [pointState, pointAddress, nodeState, nodeLayer, P202.restrict_self]
    rfl
  rw [he] at hz ⊢
  constructor
  · rintro ⟨j, hj, hr⟩
    rwa [P202.cell_unique hj hz] at hr
  · exact fun hr => ⟨i, hz, hr⟩

theorem cylinder_succ (s : ℕ → Bool) (n : ℕ) (U : Window) (c : ℝ) (k : Fld U) :
    Cylinder s (n + 1) U c k ↔
      (pointState U c k 0 1).2 = c + step (s 0) ∧
      Cylinder (fun i => s (i + 1)) n (pointState U c k 0 1).1
        (pointState U c k 0 1).2 (restrictField (pointState U c k 0 1).1 k) := by
  have ht : Cylinder (fun i => s (i + 1)) n (pointState U c k 0 1).1
      (pointState U c k 0 1).2 (restrictField (pointState U c k 0 1).1 k) ↔
      ∀ i < n, (pointState U c k 0 (i + 1 + 1)).2 =
        (pointState U c k 0 (i + 1)).2 + step (s (i + 1)) := by
    simp only [Cylinder, pointState_add]
  rw [ht]
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ n), fun i hi => h (i + 1) (by omega)⟩
  · rintro ⟨h0, ht⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact ht i (by omega)

theorem cylinder_probability (hF : TwoValuedFamilySpec twoValuedFamily)
    (n : ℕ) (s : ℕ → Bool) {U : Window} (hU : P25.BoundedDisk U)
    (hz : (0 : ℂ) ∈ points U) (c : ℝ) :
    (gffLaw U (fun _ => c)) {k | Cylinder s n U c k} = (1 / 2 : ℝ≥0∞) ^ n := by
  induction n generalizing U c s with
  | zero =>
    letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hU)) c
    simp [Cylinder]
  | succ n ih =>
    let R := fun (V : Window) (d : ℝ) (k : Fld V) =>
      d = c + step (s 0) ∧ Cylinder (fun i => s (i + 1)) n V d k
    have hm := measurable_local_height_eq (measurable_cylinder hF (fun i => s (i + 1)) n)
      (c + step (s 0))
    have he : (gffLaw U (fun _ => c)) {k | Cylinder s (n + 1) U c k} =
        (gffLaw U (fun _ => c)) {k | PointChild R 0 U c k} := by
      apply measure_congr
      filter_upwards [ae_pointAddress_valid hF hU c hz] with k hk
      exact propext ((cylinder_succ s n U c k).trans (pointChild_iff (R := R) (hk 1).2).symm)
    rw [he]
    change (gffLaw U (fun _ => c)) {k | (rootLayer U c k, k) ∈ pointRest R U 0} = _
    rw [pointRest_probability hF hU c hz hm (p := fun d =>
      if d = c + step (s 0) then (1 / 2 : ℝ≥0∞) ^ n else 0) (by
        intro V hV hzV d
        by_cases hd : d = c + step (s 0)
        · simpa only [R, hd, true_and, ite_true] using ih (fun i => s (i + 1)) hV hzV d
        · simp only [R, hd, false_and, ite_false, ofPred_false, measure_empty])]
    have hg := heightGap_pos
    have hne : c - 2 * heightGap ≠ c + 2 * heightGap := by linarith
    cases s 0 <;> simp only [step, Bool.false_eq_true, ite_false, ite_true,
      neg_one_mul, one_mul, ← sub_eq_add_neg, hne, hne.symm, if_false, if_true,
      mul_zero, add_zero, zero_add, pow_succ']

#print axioms cylinder_probability
end CriticalFK.P1093
