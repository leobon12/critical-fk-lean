import CriticalFK.P655Path
import CriticalFK.P655Views
import CriticalFK.P484Tree

/-! P655: all clauses of `S48.CallerNear` which do not see the placement are events up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48 S07 P912

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `CallerNear` without the clause on the cell. -/
def Num (Φ : FanSpace T Z) (ε P unit r : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (withPath : Prop) : Prop :=
  |(c.disk.filling.1 : ℝ) / P - r * Φ.size z a| < ε ∧
  |unit * S03.diskVolume c.disk.filling.2 - (r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε ∧
  c.fresh = decide (Φ.Fresh z a) ∧ c.positive = Φ.positive z a ∧
  (a ≠ [] → I01.callerDirection x c = Φ.rightward z a) ∧
  |I01.sourceSeed x.2 c.disk.key - Φ.marks z a 0| < ε ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → |I01.targetSeed x.2 c.poolKey j - Φ.marks z (Φ.rim z a).birth (j + 1)| < ε) ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → EntryNear Φ ε x c z a j) ∧
  (withPath → PathNearLate ε c.disk.filling.1 (callerSplit x c) (callerSteps x c) (Φ.path z a))

theorem callerNear_iff (Φ : FanSpace T Z) (ε P unit r : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (emb : ℂ → ST3.Sphere)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (withPath : Prop) :
    CallerNear Φ ε P unit r x place emb c z a withPath ↔ Num Φ ε P unit r x c z a withPath ∧
      ∀ p ∈ c.disk.cell, ∃ w ∈ Metric.closedBall (0 : ℂ) 1, dist (place p) (emb (Φ.view z a w)) < ε :=
  ⟨fun ⟨h1, h2, h3, h⟩ => ⟨⟨h1, h2, h⟩, h3⟩, fun ⟨⟨h1, h2, h⟩, h3⟩ => ⟨h1, h2, h3, h⟩⟩

variable {Φ : FanSpace T Z}

theorem null_pre {A : Type*} [MeasurableSpace A] {f : Z → A} {μ : Measure Z} (hf : AEMeasurable f μ) {S : Set A} (hS : MeasurableSet S) :
    NullMeasurableSet (f ⁻¹' S) μ := hf.nullMeasurableSet_preimage hS

theorem null_decide {μ : Measure Z} {P : Z → Prop} (h : NullMeasurableSet {z | P z} μ) (b : Bool) :
    NullMeasurableSet {z | b = decide (P z)} μ := by
  cases b
  · convert h.compl using 1; ext z; simp
  · convert h using 1; ext z; simp

theorem ranked_meas {Q : ℕ → CornerPath → Prop} (hQ : ∀ n, MeasurableSet {v | Q n v}) (h : IsFan Φ) (b : List ℕ) (i : ℕ) :
    NullMeasurableSet {z | Q (bySize (Φ.path z b) i) (Φ.path z b)} Φ.law := by
  have h1 : MeasurableSet {v | Q (rankM v i) v} := by
    have : {v | Q (rankM v i) v} = ⋃ n, (fun v => rankM v i) ⁻¹' {n} ∩ {v | Q n v} := by ext v; simp
    rw [this]; exact .iUnion fun n => (measurable_rankM i (measurableSet_singleton n)).inter (hQ n)
  refine (h1.preimage (measurable_path h b)).nullMeasurableSet.congr ?_
  filter_upwards [typical_ae h] with z hz
  change Q (rankM (Φ.path z b) i) (Φ.path z b) = Q (bySize (Φ.path z b) i) (Φ.path z b)
  rw [bySize_eq (hz b).2]

theorem size_aemeasurable (h : IsFan Φ) : ∀ a b, AEMeasurable (fun z => Φ.sizeFrom z b a) Φ.law
  | [], _ => aemeasurable_const
  | i :: a, b => by
      have h1 : Measurable fun v : CornerPath => jumpSize v (rankM v i) :=
        measurable_varying (f := fun v n => jumpSize v n) P156.measurable_jumpSize (measurable_rankM i)
      refine AEMeasurable.mul ((h1.comp (measurable_path h b)).aemeasurable.congr ?_) (size_aemeasurable h a (b ++ [i]))
      filter_upwards [typical_ae h] with z hz
      change jumpSize (Φ.path z b) (rankM (Φ.path z b) i) = _
      rw [bySize_eq (hz b).2]

theorem measurable_up (n : ℕ) : MeasurableSet {v : CornerPath | positiveJump v n} := by
  have : {v : CornerPath | positiveJump v n} = {v | (jumpEnumeration v n).isSome} ∩
      {v | 0 < sideJump v (P660.jumpAt v n).2 (P660.jumpAt v n).1} := by
    ext v
    simp only [positiveJump, P660.jumpAt, mem_ofPred_eq, mem_inter_iff]
    cases jumpEnumeration v n <;> simp
  rw [this]; exact (measurableSet_some n).inter (measurableSet_lt measurable_const (P660.measurable_height n))

theorem measurable_rightUp (n : ℕ) : MeasurableSet {v : CornerPath | (match jumpEnumeration v n with
    | none => false
    | some j => decide (0 < sideJump v j.2 j.1 ∧ j.2 = .right)) = true} := by
  have : {v : CornerPath | (match jumpEnumeration v n with
      | none => false
      | some j => decide (0 < sideJump v j.2 j.1 ∧ j.2 = .right)) = true} = {v | (jumpEnumeration v n).isSome} ∩
      ({v | 0 < sideJump v (P660.jumpAt v n).2 (P660.jumpAt v n).1} ∩ {v | (P660.jumpAt v n).2 = .right}) := by
    ext v
    simp only [P660.jumpAt, mem_ofPred_eq, mem_inter_iff]
    cases jumpEnumeration v n <;> simp
  rw [this]
  exact (measurableSet_some n).inter ((measurableSet_lt measurable_const (P660.measurable_height n)).inter
    ((P660.measurable_jumpAt n).snd (show MeasurableSet {a : Side | a = .right} from trivial)))

theorem null_fresh (h : IsFan Φ) (a : List ℕ) : NullMeasurableSet {z | Φ.Fresh z a} Φ.law :=
  (null_pre (birth_aemeasurable h a) (MeasurableSet.of_discrete (s := {a}))).inter (P484.null_const _)

theorem null_positive (h : IsFan Φ) (a : List ℕ) (b : Bool) : NullMeasurableSet {z | b = Φ.positive z a} Φ.law := by
  unfold FanSpace.positive
  cases a.getLast? with
  | none => exact (MeasurableSet.const (b = Φ.start.isNone)).nullMeasurableSet
  | some i => exact null_decide (ranked_meas (Q := fun n v => positiveJump v n) measurable_up h a.dropLast i) b

theorem null_rightward (h : IsFan Φ) (a : List ℕ) (b : Bool) : NullMeasurableSet {z | b = Φ.rightward z a} Φ.law := by
  have key : NullMeasurableSet {z | Φ.rightward z a = true} Φ.law := by
    unfold FanSpace.rightward
    cases a.getLast? with
    | none => exact (MeasurableSet.const (false = true)).nullMeasurableSet
    | some i => exact ranked_meas (Q := fun n v => (match jumpEnumeration v n with
        | none => false
        | some j => decide (0 < sideJump v j.2 j.1 ∧ j.2 = .right)) = true) measurable_rightUp h a.dropLast i
  cases b
  · convert key.compl using 1; ext z
    change false = Φ.rightward z a ↔ ¬ Φ.rightward z a = true
    cases Φ.rightward z a <;> decide
  · convert key using 1; ext z; exact eq_comm

/-- What `EntryNear` reads of the limit: rim, entry and source. -/
def EntryTest (s : Option (ℝ × ℝ)) (ε : ℝ) (a : List ℕ) {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) (j : ℕ)
    (q : Coord × ℝ × ℝ) : Prop :=
  (q.1.1 = [] → q.2.1 ∈ Ioo (startRim s).lo (startRim s).hi) →
  ∃ t, c.targetAt x j = some t ∧
    ((q.1.2.1 < q.2.1 ∧ q.2.1 < q.1.2.2.1 → t ∈ c.disk.boundary ∧ |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 -
        if q.1.1 = a ∧ (a = [] → s = none) then Int.fract (q.2.1 + q.2.2) else (q.2.1 - q.1.2.2.2.1) * q.1.2.2.2.2| < ε) ∧
      (¬ (q.1.2.1 < q.2.1 ∧ q.2.1 < q.1.2.2.1) → t ∉ c.disk.boundary))

theorem ite_inst {p : Prop} (d d' : Decidable p) (a b : ℝ) : @ite ℝ p d a b = @ite ℝ p d' a b := by
  rw [Subsingleton.elim d d']

theorem entryNear_iff (Φ : FanSpace T Z) (ε : ℝ) {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1))
    (z : Z) (a : List ℕ) (j : ℕ) : EntryNear Φ ε x c z a j ↔
      EntryTest Φ.start ε a x c j (toCoord (Φ.rim z a), entryAt Φ z a j, Φ.marks z a 0) := by
  unfold EntryNear EntryTest placeAt FanSpace.Fresh Rim.own
  refine imp_congr Iff.rfl (exists_congr fun t => and_congr_right fun _ => ?_)
  simp only [toCoord, mem_Ioo]
  by_cases h1 : (Φ.rim z a).lo < entryAt Φ z a j ∧ entryAt Φ z a j < (Φ.rim z a).hi
  · rw [ite_eq_left h1]
    exact ⟨fun h => ⟨fun _ => by convert h; exact ite_inst _ _ _ _, fun h2 => absurd h1 h2⟩, fun h => by convert h.1 h1; exact ite_inst _ _ _ _⟩
  · rw [ite_eq_right h1]
    exact ⟨fun h => ⟨fun h2 => absurd h2 h1, fun _ => h⟩, fun h => h.2 h1⟩

theorem measurable_entryTest (s : Option (ℝ × ℝ)) (ε : ℝ) (a : List ℕ) {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) (j : ℕ) :
    MeasurableSet {q | EntryTest s ε a x c j q} := by
  have himp {A : Type} [MeasurableSpace A] {P Q : A → Prop} (hP : MeasurableSet {q | P q}) (hQ : MeasurableSet {q | Q q}) :
      MeasurableSet {q | P q → Q q} := by
    have : {q | P q → Q q} = {q | P q}ᶜ ∪ {q | Q q} := by ext q; simp [imp_iff_not_or]
    rw [this]; exact hP.compl.union hQ
  have hb (b : List ℕ) : MeasurableSet {q : Coord × ℝ × ℝ | q.1.1 = b} :=
    (measurable_fst.fst : Measurable fun q : Coord × ℝ × ℝ => q.1.1) (MeasurableSet.of_discrete (s := {b}))
  have hI : MeasurableSet {q : Coord × ℝ × ℝ | q.1.2.1 < q.2.1 ∧ q.2.1 < q.1.2.2.1} :=
    (measurableSet_lt (f := fun q : Coord × ℝ × ℝ => q.1.2.1) (g := fun q => q.2.1) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun q : Coord × ℝ × ℝ => q.2.1) (g := fun q => q.1.2.2.1) (by fun_prop) (by fun_prop))
  unfold EntryTest
  refine himp (himp (hb []) ((measurable_snd.fst : Measurable fun q : Coord × ℝ × ℝ => q.2.1) measurableSet_Ioo)) ?_
  refine P493.measurable_ex fun t => (MeasurableSet.const _).inter ((himp hI ((MeasurableSet.const _).inter ?_)).inter
    (himp hI.compl (MeasurableSet.const _)))
  have hm : Measurable fun q : Coord × ℝ × ℝ => if q.1.1 = a ∧ (a = [] → s = none) then Int.fract (q.2.1 + q.2.2)
      else (q.2.1 - q.1.2.2.2.1) * q.1.2.2.2.2 :=
    Measurable.ite ((hb a).inter (MeasurableSet.const _)) (measurable_fract.comp (measurable_snd.fst.add measurable_snd.snd)) (by fun_prop)
  exact measurableSet_lt (measurable_const.sub hm).abs measurable_const

theorem marks_measurable (h : IsFan Φ) (a : List ℕ) (j : ℕ) : Measurable fun z => Φ.marks z a j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)

theorem null_num (h : IsFan Φ) {ε : ℝ} (hε : 0 < ε) (P unit r : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (c : I01.FanCaller (ST1.representative x.1.1)) (a : List ℕ) (withPath : Prop) :
    NullMeasurableSet {z | Num Φ ε P unit r x c z a withPath} Φ.law := by
  have := h.2.2.2.1
  have hs := size_aemeasurable h a []
  have hA : Measurable fun z => (T.disk (Φ.node z a)).totalArea := P484.measurable_totalArea.comp (h.1.2.1.comp (h.2.2.2.2.1 a))
  have hl : ∀ {f : Z → ℝ}, AEMeasurable f Φ.law → ∀ u, NullMeasurableSet {z | |u - f z| < ε} Φ.law := fun hf u =>
    null_pre hf (S := {y | |u - y| < ε}) (measurableSet_lt (by fun_prop) measurable_const)
  refine (hl (hs.const_mul r) _).inter ((hl (((hs.const_mul r).pow_const 2).mul hA.aemeasurable) _).inter
    ((null_decide (null_fresh h a) _).inter ((null_positive h a _).inter ((P484.null_all fun _ => null_rightward h a _).inter
      ((hl (marks_measurable h a 0).aemeasurable _).inter ((P484.null_all fun j => P484.null_all fun _ => hl (entry_aemeasurable h a (j + 1)) _).inter
        ((P484.null_all fun j => P484.null_all fun _ => ?_).inter (P484.null_all fun _ => null_pathNearLate (measurable_path h a) hε _ _ _))))))))
  simp only [entryNear_iff]
  exact null_pre ((rim_aemeasurable h a).prodMk ((entry_aemeasurable h a (j + 1)).prodMk (marks_measurable h a 0).aemeasurable))
    (measurable_entryTest Φ.start ε a x c j)

end CriticalFK.P655
#print axioms CriticalFK.P655.null_num
