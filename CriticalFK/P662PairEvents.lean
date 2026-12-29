import CriticalFK.P662Events
import MoT.S32L4H

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04 S07

instance sideFintype : Fintype Side := ⟨{.left, .right}, by intro a; cases a <;> simp⟩

lemma measurable_jump_side : Measurable (fun p : RawPath × (ℝ≥0 × Side) =>
    jump p.1 p.2.2 p.2.1) := by
  have h a : Measurable (fun p : RawPath × (ℝ≥0 × Side) => jump p.1 a p.2.1) :=
    (measurable_jump a).comp (measurable_fst.prodMk measurable_snd.fst)
  classical
  have he : (fun p : RawPath × (ℝ≥0 × Side) => jump p.1 p.2.2 p.2.1) =
      fun p => if p.2.2 = .left then jump p.1 .left p.2.1 else jump p.1 .right p.2.1 := by
    funext p
    cases ha : p.2.2 <;> simp [ha]
  rw [he]
  exact Measurable.ite (measurable_snd.snd (measurableSet_singleton Side.left))
    (h .left) (h .right)

def JumpDistinct (w : RawPath) (H : ℝ≥0∞) : Prop :=
  Set.InjOn (fun j : ℝ≥0 × Side => |jump w j.2 j.1|) {j | IsJump (H, w) j}

lemma jumpDistinct_null (H : ℝ≥0∞) (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | JumpDistinct w H} μ := by
  have hj : MeasurableSet {p : RawPath × (ℝ≥0 × Side) | IsJump (H, p.1) p.2} :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_snd.fst.coe_nnreal_ennreal measurable_const).inter
        (measurableSet_eq_fun measurable_jump_side measurable_const).compl)
  have hs : Measurable (fun p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) =>
      jump p.1 p.2.1.2 p.2.1.1) :=
    measurable_jump_side.comp (measurable_fst.prodMk measurable_snd.fst)
  have ht : Measurable (fun p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) =>
      jump p.1 p.2.2.2 p.2.2.1) :=
    measurable_jump_side.comp (measurable_fst.prodMk measurable_snd.snd)
  have hne : MeasurableSet {p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) |
      p.2.1 ≠ p.2.2} := by
    have he : {p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) | p.2.1 = p.2.2} =
        {p | p.2.1.1 = p.2.2.1} ∩ {p | p.2.1.2 = p.2.2.2} := by ext p; simp [Prod.ext_iff]
    apply MeasurableSet.compl
    change MeasurableSet {p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) | p.2.1 = p.2.2}
    rw [he]
    apply (measurableSet_eq_fun measurable_snd.fst.fst measurable_snd.snd.fst).inter
    have he' : {p : RawPath × ((ℝ≥0 × Side) × (ℝ≥0 × Side)) | p.2.1.2 = p.2.2.2} =
        ⋃ a : Side, {p | p.2.1.2 = a} ∩ {p | p.2.2.2 = a} := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨_, h, h'⟩ => h.trans h'.symm⟩
    rw [he']
    exact MeasurableSet.iUnion fun a =>
      (measurable_snd.fst.snd (measurableSet_singleton a)).inter
        (measurable_snd.snd.snd (measurableSet_singleton a))
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ
    (Y := (ℝ≥0 × Side) × (ℝ≥0 × Side))
    (E := {p | IsJump (H, p.1) p.2.1 ∧ IsJump (H, p.1) p.2.2 ∧
      |jump p.1 p.2.1.2 p.2.1.1| = |jump p.1 p.2.2.2 p.2.2.1| ∧ p.2.1 ≠ p.2.2})
    ((hj.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      ((hj.preimage (measurable_fst.prodMk measurable_snd.snd)).inter
        ((measurableSet_eq_fun hs.abs ht.abs).inter hne)))
  convert h.compl using 1
  ext w
  simp only [JumpDistinct, Set.InjOn, mem_setOf_eq, mem_compl_iff, Prod.exists,
    not_exists, not_and, not_not]
  constructor
  · intro h s a t b hs ht; exact h hs ht
  · intro h s hs t ht; exact h s.1 s.2 t.1 t.2 hs ht

def sizes (w : RawPath) : Set ℝ :=
  (fun t => |jump w .left t|) '' {t | 0 < t ∧ jump w .left t ≠ 0}

lemma sizes_countable (w : RawPath) : (sizes w).Countable := by
  apply Set.Countable.image
  apply (MoT.S32L4.countable_jumps (P142.cadlag_side (0, w) .left)).mono
  intro t ht
  exact fun he => ht.2 (sub_eq_zero.2 he.symm)

lemma jump_lifetime (v : CornerPath) (a : Side) (t : ℝ≥0) :
    sideJump v a t = jump v.2 a t := rfl

lemma jump_stop {H t : ℝ≥0} (ht : t < H) (w : RawPath) (a : Side) :
    jump (P145.stopPath H w) a t = jump w a t := by
  simpa only [P149.shiftPath_zero] using P149.jump_shiftstop ht (0 : ℝ × ℝ) w a

lemma accum_congr_local {w q : RawPath} {H : ℝ≥0} (hH : 0 < H)
    (he : ∀ t < H, jump w .left t = jump q .left t) (h : Accum w) : Accum q := by
  intro n
  have hi := accum_infinite h (lt_min hH (eps_pos n))
  obtain ⟨t, ht, hj⟩ := hi.nonempty
  refine ⟨t, ⟨ht.1, (lt_min_iff.1 ht.2).2⟩, ?_⟩
  rwa [← he t (lt_min_iff.1 ht.2).1]

end CriticalFK.P662
