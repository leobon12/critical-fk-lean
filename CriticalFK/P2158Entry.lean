import CriticalFK.P2119Pair
import CriticalFK.P2118Modes
import CriticalFK.P1694Slots
import CriticalFK.P1598Walk

/-! P2158 (`P2119.Gap5`), entries of two maps which are a `P2119.Pair`: corresponding entries (`Rel`) have the same mode with N labels and the same
perimeter; the callers of the chart have the same signs; the disk after the last step of a caller and the disks cut off by its steps correspond. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2158
open I01 S08 S03 P2119
open P1302 (callers readsTarget stopStep childStep entered)
open P1984 (Kin Img Carries Alike Uses)
open P1980 (mapF)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample} {φ : Equiv.Perm ℕ} {a : S12.Address}

/-- The entry d' of y is the image of the entry d of x, as far as a mode with N labels sees it. -/
structure Rel (N : ℕ) (φ : Equiv.Perm ℕ) (d : FanCaller (ST1.representative x.2.1.1.1)) (d' : FanCaller (ST1.representative y.2.1.1.1)) : Prop where
  rim : d'.disk.boundary = d.disk.boundary.map φ
  fresh : d'.fresh = d.fresh
  pos : d'.positive = d.positive
  dir : callerDirection y.2.1 d' = callerDirection x.2.1 d
  tgt : d.fresh = false → ∀ j < N, d'.targetAt y.2.1 j = (d.targetAt x.2.1 j).map φ

section
variable {d : FanCaller (ST1.representative x.2.1.1.1)} {d' : FanCaller (ST1.representative y.2.1.1.1)}

theorem Rel.size (R : Rel N φ d d') : d'.disk.filling.1 = d.disk.filling.1 := by
  rw [← P656.boundary_length, ← P656.boundary_length, R.rim, List.length_map]

/-- **Corresponding entries have the same mode.** -/
theorem Rel.mode (R : Rel N φ d d') : cutMode N (callerMode y.2.1 d') = cutMode N (callerMode x.2.1 d) := by
  cases hf : d.fresh with
  | true => rw [callerMode_fresh _ _ hf, callerMode_fresh _ _ (R.fresh.trans hf), R.pos, R.dir]
  | false =>
    have hf' := R.fresh.trans hf
    have ht := R.tgt hf
    unfold callerMode cutMode
    simp only [hf, hf', Bool.false_eq_true, ite_false, callerNode, R.pos, R.dir]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · dsimp only
      split_ifs with h
      · rw [ht j h]
        cases d.targetAt x.2.1 j with
        | none => rfl
        | some v => simp only [Option.map_some]; rw [R.rim, P1984.idxOf_map, R.size]
      · rfl
    · dsimp only
      split_ifs with h
      · rw [ht _ h.1, ht _ h.2]
        cases d.targetAt x.2.1 j.unpair.1 with
        | none => rfl
        | some v =>
          cases d.targetAt x.2.1 j.unpair.2 with
          | none => rfl
          | some w => simp only [Option.map_some]; rw [R.rim, P1984.idxOf_map, P1984.idxOf_map]
      · rfl
end

/-- Both entries are missing, or they correspond. -/
def Same (N : ℕ) (φ : Equiv.Perm ℕ) (o : Option (FanCaller (ST1.representative x.2.1.1.1))) (o' : Option (FanCaller (ST1.representative y.2.1.1.1))) : Prop :=
  (o = none ∧ o' = none) ∨ ∃ d d', o = some d ∧ o' = some d' ∧ Rel N φ d d'

theorem Same.mode {o o'} (h : Same (x := x) (y := y) N φ o o') :
    cutMode N ((o'.map (callerMode y.2.1)).getD freshMode) = cutMode N ((o.map (callerMode x.2.1)).getD freshMode) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨d, d', rfl, rfl, R⟩
  · rfl
  · exact R.mode

theorem Same.size {o o'} (h : Same (x := x) (y := y) N φ o o') : o'.map (·.disk.filling.1) = o.map (·.disk.filling.1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨d, d', rfl, rfl, R⟩
  · rfl
  · exact congrArg some R.size

/-- What is known of the two maps. -/
structure Two (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) (φ : Equiv.Perm ℕ) : Prop where
  gx : Good c P m x
  gy : Good c P m y
  bx : x.2.2.2 = false
  hy : y.2.2.2 = false
  pair : Pair c P m N x y
  car : Carries c x y φ

variable (T : Two c P m N x y φ)
include T

theorem Two.both (ha : a ∈ callers c) : ∃ d d', mosaicCaller x a = some d ∧ mosaicCaller y a = some d' ∧ Img c x y (seen c N x) φ a d d' := by
  obtain ⟨d, hd⟩ := caller_some T.gx ha
  obtain ⟨d', hd'⟩ := caller_some T.gy ha
  exact ⟨d, d', hd, hd', T.pair.kin.img T.car ha hd hd'⟩

/-- The two maps make the same step. -/
theorem Two.step (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) :
    ∃ e e', (mosaicTrace x a)[t]? = some e ∧ (mosaicTrace y a)[t]? = some e' ∧ e'.step = e.step := by
  obtain ⟨e, e', he, he', -⟩ := T.pair.kin.step a ha t ht
  exact ⟨e, e', he, he', T.pair.same a ha t ht e e' he he'⟩

/-- At least N entries of a list which is used are compared. -/
theorem Two.room (ha : a ∈ callers c) (hu : Uses c x a) : N ≤ seen c N x (poolBirth x a) := by
  have key : (poolBirth x a, 0) ∈ c.key.marks := by
    rcases hu with h | h
    · exact P1920.birth_mark T.gx.1 h
    · have hf : P1920.freshAt x a = false := by
        rw [← Bool.not_eq_true]; exact fun h' => h ((birth_iff T.gx ha).1 h')
      obtain ⟨h1, h2, h3⟩ := birth_up T.gx ha hf
      rw [h3]
      exact P1920.birth_mark T.gx.1 (child_reads T.gx ha h1 h2)
  unfold seen
  rw [ite_eq_left key]
  exact le_max_right _ _

theorem Two.entry_at (ha : a ∈ callers c) (hu : Uses c x a) {d d'} (I : Img c x y (seen c N x) φ a d d') :
    ∀ j < N, d'.targetAt y.2.1 j = (d.targetAt x.2.1 j).map φ :=
  fun _ hj => I.target_at hu (hj.trans_le (T.room ha hu))

/-- **A disk cut off by a step which is seen.** -/
theorem Two.child (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {d d' e e'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d')
    (he : (mosaicTrace x a)[t]? = some e) (he' : (mosaicTrace y a)[t]? = some e') :
    Rel N φ (detachedCaller x.2.1 d e) (detachedCaller y.2.1 d' e') := by
  have hr : Uses c x a := .inl (step_reads T.gx (by omega))
  have I := T.pair.kin.img T.car ha hd hd'
  have hs := T.pair.same a ha t ht e e' he he'
  obtain ⟨z, z', hz, hz', hf⟩ := T.pair.kin.frames T.car ha hr ht.le
  have hal : Alike e.step e'.step := by
    obtain ⟨e1, e1', h1, h1', h2, -⟩ := T.pair.kin.step a ha t ht
    cases he.symm.trans h1
    cases he'.symm.trans h1'
    exact h2
  have hrim := (P1984.step_rel T.car ha hd hd' hz hz' he he' hal hf).2.1 (by rw [hs])
  have htg := T.entry_at ha hr I
  cases h2 : e.step with
  | face σ r =>
    have h3 := hs.trans h2
    have g : detachedCaller x.2.1 d e = freshCaller x.2.1 e.child true := by unfold detachedCaller; rw [h2]
    have g' : detachedCaller y.2.1 d' e' = freshCaller y.2.1 e'.child true := by unfold detachedCaller; rw [h3]
    rw [g, g']
    refine ⟨hrim, rfl, rfl, ?_, fun h => by cases h⟩
    change (true && _) = (true && _)
    rw [Bool.true_and, Bool.true_and]
    obtain ⟨w, w1, w2⟩ := P2118.event_at T.bx hd he
    obtain ⟨w', w1', w2'⟩ := P2118.event_at T.hy hd' he'
    have k := P2118.side_dir w1 w2 h2
    have k' := P2118.side_dir w1' w2' h3
    rw [k] at k'
    change physicalDirection y.2.1 e'.child.outerFlag = physicalDirection x.2.1 e.child.outerFlag
    revert k'
    cases physicalDirection x.2.1 e.child.outerFlag <;> cases physicalDirection y.2.1 e'.child.outerFlag <;> simp
  | bridge σ j =>
    have h3 := hs.trans h2
    have hel : d'.eligible.filter (· ∈ e'.child.boundary) = (d.eligible.filter (· ∈ e.child.boundary)).map φ := by
      rw [I.elig, hrim, List.filter_map]
      congr 1
      refine List.filter_congr fun t _ => ?_
      simp only [Function.comp_apply, List.mem_map_of_injective φ.injective]
    by_cases h4 : d.eligible.filter (· ∈ e.child.boundary) = []
    · have g : detachedCaller x.2.1 d e = freshCaller x.2.1 e.child false := by unfold detachedCaller; rw [h2]; exact ite_eq_left h4
      have g' : detachedCaller y.2.1 d' e' = freshCaller y.2.1 e'.child false := by
        unfold detachedCaller; rw [h3]; exact ite_eq_left (by rw [hel, h4]; rfl)
      rw [g, g']
      exact ⟨hrim, rfl, rfl, rfl, fun h => by cases h⟩
    · have g : detachedCaller x.2.1 d e = ⟨e.child, d.poolKey, d.originalRim, d.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
        unfold detachedCaller; rw [h2]; exact ite_eq_right h4
      have g' : detachedCaller y.2.1 d' e' = ⟨e'.child, d'.poolKey, d'.originalRim, d'.eligible.filter (· ∈ e'.child.boundary), 0, false, false⟩ := by
        unfold detachedCaller; rw [h3]; exact ite_eq_right (by rw [hel]; simpa using h4)
      rw [g, g']
      exact ⟨hrim, rfl, rfl, rfl, fun _ => htg⟩

omit T in
/-- Both roots have the direction of the marked loop. -/
theorem root_dir {d} (hr : a = [] ∨ a = [0]) (hd : mosaicCaller x a = some d) : d.positive = true ∧ callerDirection x.2.1 d = physicalDirection x.2.1 x.2.2 := by
  obtain ⟨p, hp, h1, h2⟩ := P1984.root_callers hd
  obtain ⟨l1, l2⟩ := P2118.root_loop hp
  rcases hr with rfl | rfl
  · obtain rfl := Option.some.inj (hd.symm.trans h1)
    refine ⟨rfl, ?_⟩
    change (true && _) = _
    rw [Bool.true_and]; exact P661.direction_of_loop x l1
  · obtain rfl := Option.some.inj (hd.symm.trans h2)
    refine ⟨rfl, ?_⟩
    change (true && _) = _
    rw [Bool.true_and]; exact P661.direction_of_loop x l2

/-- **The callers of the chart have the same sign and direction.** -/
theorem Two.sign (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    d'.positive = d.positive ∧ callerDirection y.2.1 d' = callerDirection x.2.1 d := by
  by_cases hr : a = [] ∨ a = [0]
  · obtain ⟨h1, h2⟩ := root_dir hr hd
    obtain ⟨h1', h2'⟩ := root_dir hr hd'
    exact ⟨h1'.trans h1.symm, by rw [h2, h2', T.pair.coin]⟩
  · obtain ⟨h1, h2⟩ := not_or.1 hr
    obtain ⟨k, l, e, g1, g2, g3, g4⟩ := child_some T.gx ha h1 h2
    obtain ⟨k', l', e', g1', g2', g3', g4'⟩ := child_some T.gy ha h1 h2
    obtain rfl : l' = l := by
      have := T.pair.kin.born a ha h1 h2
      rw [g2, g2'] at this; exact Option.some.inj this
    have hl := T.pair.kin.low a ha h1 h2 l' g2
    have R := T.child (P1596.drop_mem ha h1 h2) hl g1 g1' (by rw [P1921.trace_eq g1]; exact g3) (by rw [P1921.trace_eq g1']; exact g3')
    cases hd.symm.trans g4
    cases hd'.symm.trans g4'
    exact ⟨R.pos, R.dir⟩

end CriticalFK.P2158
