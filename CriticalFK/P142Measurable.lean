import CriticalFK.P142Canonical
import MoT.S27F4E

/-! Joint measurability of the canonical contour, for all killed paths. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

lemma measurable_code (n : ℕ) : Measurable fun v : CornerPath => code (jumpEnumeration v n) :=
  measurable_option_iff.1 ((measurable_pi_apply n).comp isJumpEnumeration.1)

lemma slot_iff (o : Option (ℝ≥0 × Side)) (a : Side) (p : ℝ≥0 → Prop) :
    (∃ j, o = some j ∧ j.2 = a ∧ p j.1) ↔ (code o).1 = 1 ∧ (code o).2.2 = a ∧ p (code o).2.1 := by
  rcases o with _ | j <;> simp [code]

variable {Ω : Type*} [MeasurableSpace Ω] {V : Ω → CornerPath} {t : Ω → ℝ≥0}

lemma measurableSet_active (hV : Measurable V) (a : Side) (n : ℕ) :
    MeasurableSet {ω | (code (jumpEnumeration (V ω) n)).1 = 1} ∧
    MeasurableSet {ω | (code (jumpEnumeration (V ω) n)).2.2 = a} :=
  ⟨((measurable_code n).comp hV).fst (measurableSet_singleton 1),
    ((measurable_code n).comp hV).snd.snd (measurableSet_singleton a)⟩

lemma measurable_before (hV : Measurable V) (ht : Measurable t) (a : Side) :
    Measurable fun ω => contourBefore (V ω) a (t ω) := by
  unfold contourBefore durationBefore
  refine (measurable_const.add ht.coe_nnreal_real).add (Measurable.tsum fun n => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [fun ω => slot_iff (jumpEnumeration (V ω) n) a (fun r => r < t ω)]
  have m : Measurable fun ω => (code (jumpEnumeration (V ω) n)).2.1 := ((measurable_code n).comp hV).snd.fst
  have h : MeasurableSet {ω | (code (jumpEnumeration (V ω) n)).2.1 < t ω} := measurableSet_lt m ht
  exact (measurableSet_active hV a n).1.inter ((measurableSet_active hV a n).2.inter h)

lemma measurable_after (hV : Measurable V) (ht : Measurable t) (a : Side) :
    Measurable fun ω => contourAfter (V ω) a (t ω) := by
  unfold contourAfter durationAt
  refine (measurable_before hV ht a).add (Measurable.tsum fun n => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  have : ∀ ω, jumpEnumeration (V ω) n = some (t ω, a) ↔
      ∃ j, jumpEnumeration (V ω) n = some j ∧ j.2 = a ∧ j.1 = t ω := by
    intro ω
    constructor
    · intro h; exact ⟨_, h, rfl, rfl⟩
    · rintro ⟨⟨r, b⟩, h, rfl, rfl⟩; exact h
  simp only [this, fun ω => slot_iff (jumpEnumeration (V ω) n) a (fun r => r = t ω)]
  have m : Measurable fun ω => (code (jumpEnumeration (V ω) n)).2.1 := ((measurable_code n).comp hV).snd.fst
  have h : MeasurableSet {ω | (code (jumpEnumeration (V ω) n)).2.1 = t ω} := measurableSet_eq_fun m ht
  exact (measurableSet_active hV a n).1.inter ((measurableSet_active hV a n).2.inter h)

theorem measurable_end (a : Side) : Measurable fun v : CornerPath => contourEnd v a := by
  unfold contourEnd
  refine (measurable_const.add measurable_fst.ennreal_toReal).add (Measurable.tsum fun n => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  have : ∀ v : CornerPath, (∃ j, jumpEnumeration v n = some j ∧ j.2 = a) ↔
      (code (jumpEnumeration v n)).1 = 1 ∧ (code (jumpEnumeration v n)).2.2 = a := fun v => by
    simpa using slot_iff (jumpEnumeration v n) a (fun _ => True)
  simp only [this]
  exact (measurableSet_active measurable_id a n).1.inter (measurableSet_active measurable_id a n).2

lemma measurable_time (a : Side) : Measurable fun p : CornerPath × ℝ => contourTime p.1 a p.2 := by
  refine measurable_of_Iic fun c => ?_
  have : (fun p : CornerPath × ℝ => contourTime p.1 a p.2) ⁻¹' Iic c =
      {p | p.2 ≤ contourAfter p.1 a c} := by ext p; exact contourTime_le p.2 c
  rw [this]
  exact measurableSet_le measurable_snd (measurable_after measurable_fst measurable_const a)

lemma measurable_side_joint (a : Side) : Measurable fun q : CornerPath × ℝ≥0 => sidePath q.1 a q.2 :=
  MoT.S27F4.measurable_joint (X := fun t v => sidePath v a t) (measurable_side a) fun v => cadlag_side v a

lemma measurable_left_joint (a : Side) : Measurable fun q : CornerPath × ℝ≥0 => sideLeft q.1 a q.2 :=
  MoT.S27F4.measurable_joint_left (X := fun t v => sidePath v a t) (measurable_side a) fun v => cadlag_side v a

theorem measurable_height (a : Side) : Measurable fun p : CornerPath × ℝ => contourHeight p.1 a p.2 := by
  have mt := measurable_time a
  have mb := measurable_before (measurable_fst (α := CornerPath) (β := ℝ)) mt a
  have ma := measurable_after (measurable_fst (α := CornerPath) (β := ℝ)) mt a
  have mx : Measurable fun p : CornerPath × ℝ => sidePath p.1 a (contourTime p.1 a p.2) :=
    (measurable_side_joint a).comp (measurable_fst.prodMk mt)
  have ml : Measurable fun p : CornerPath × ℝ => sideLeft p.1 a (contourTime p.1 a p.2) :=
    (measurable_left_joint a).comp (measurable_fst.prodMk mt)
  unfold contourHeight jumpInterpolation sideJump
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (measurable_snd.mul ((measurable_side a 0).comp measurable_fst)) ?_
  refine Measurable.ite (measurableSet_le ((measurable_end a).comp measurable_fst) measurable_snd)
    measurable_const ?_
  refine Measurable.ite ((measurableSet_le mb measurable_snd).inter
    ((measurableSet_le measurable_snd ma).inter (measurableSet_lt mb ma))) ?_ mx
  exact ml.add (((measurable_snd.sub mb).div (ma.sub mb)).mul (mx.sub ml))

end CriticalFK.P142
