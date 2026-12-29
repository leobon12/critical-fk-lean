import CriticalFK.P800Plan
import CriticalFK.P961Track
import CriticalFK.P961Positions

/-! P961: the root tags are a function of the split, the word and the root numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P961
open I01 S03 S08 S48 P490 P656 P657 P799 P800

/-- Number of the source slot; `m` is the integer part of (source number) * perimeter. -/
def startNum (w : Window) (k m : ℕ) : ℕ :=
  match w with
  | none => m % k
  | some _ => 0

/-- Number, on the rooted rim, of the slot named by one entry of the list. -/
def placeNum (w : Window) (k m r : ℕ) : ℕ :=
  match w with
  | none => (r % k + m % k) % k
  | some _ => r % k

/-- The tag of one entry, read from split, word and two integers. -/
def tag (w : Window) (q : Word) (m r : ℕ) : ℕ :=
  sInf {i | ∃ i', i = i' + 1 ∧ ∃ a h, cutsAt q.1 q.1 q.2 i' a h ∧
    ((frameAt (List.range q.1.perimeter) (startNum w q.1.perimeter m)
      ((startNum w q.1.perimeter m + q.1.left + 1) % q.1.perimeter)).sideList a)[h]? =
        some (placeNum w q.1.perimeter m r)}

def scaled (q : Word) (y : ℝ) : ℕ := ⌊y * (q.1.perimeter : ℝ)⌋₊

def recode (w : Window) (q : Observation) : Record :=
  (q.1.1, q.1.2, q.2.1, fun j => tag w q.1 (scaled q.1 q.2.1) (scaled q.1 (q.2.2 j)))

theorem tag_nil (w : Window) (b : SideLengths) (m r : ℕ) : tag w (b, []) m r = 0 := by
  simp [tag, cutsAt]

theorem floors_measurable (G : ℕ → ℕ → ℕ) (c : ℝ) :
    Measurable (fun p : ℝ × ℝ => G ⌊p.1 * c⌋₊ ⌊p.2 * c⌋₊) := by
  have h1 : Measurable (fun p : ℝ × ℝ => (⌊p.1 * c⌋₊, ⌊p.2 * c⌋₊)) :=
    (measurable_fst.mul_const c).nat_floor.prodMk (measurable_snd.mul_const c).nat_floor
  have h2 : Measurable (fun p : ℕ × ℕ => G p.1 p.2) := measurable_of_countable _
  exact h2.comp h1

theorem tag_fixed_measurable (w : Window) (c : Word) :
    Measurable (fun p : ℝ × ℝ => tag w c (scaled c p.1) (scaled c p.2)) :=
  floors_measurable (tag w c) (c.1.perimeter : ℝ)

theorem tag_joint_measurable (w : Window) :
    Measurable (fun p : Word × (ℝ × ℝ) => tag w p.1 (scaled p.1 p.2.1) (scaled p.1 p.2.2)) :=
  measurable_from_prod_countable_right (tag_fixed_measurable w)

theorem recode_measurable (w : Window) : Measurable (recode w) := by
  have h1 : Measurable (fun q : Observation => q.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : Observation => q.1.2) := measurable_snd.comp measurable_fst
  have h3 : Measurable (fun q : Observation => q.2.1) := measurable_fst.comp measurable_snd
  have h4 (j : ℕ) : Measurable (fun q : Observation => q.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have h5 (j : ℕ) : Measurable (fun q : Observation => (q.1, (q.2.1, q.2.2 j))) :=
    measurable_fst.prodMk (h3.prodMk (h4 j))
  have h6 : Measurable (fun q : Observation => fun j : ℕ =>
      tag w q.1 (scaled q.1 q.2.1) (scaled q.1 (q.2.2 j))) :=
    measurable_pi_iff.2 fun j => (tag_joint_measurable w).comp (h5 j)
  exact h1.prodMk (h2.prodMk (h3.prodMk h6))

theorem cyclicSlot_pos {p : ℕ} (hp : 0 < p) (y : ℝ) :
    cyclicSlot p y = some ⟨⌊y * p⌋₊ % p, Nat.mod_lt _ hp⟩ := by
  simp only [cyclicSlot, hp, dite_true]

theorem start_index {D : Filling} (hD : 0 < D.1) (J : JoinedDisk D.1 D.2) (u : Seeds)
    (w : Window) : (startCaller J u w).sourceIndex =
      startNum w D.1 ⌊sourceSeed u J.interior.key * (D.1 : ℝ)⌋₊ := by
  cases w with
  | none =>
    change ((cyclicSlot D.1 (sourceSeed u J.interior.key)).map Fin.val).getD 0 = _
    rw [cyclicSlot_pos hD]
    rfl
  | some w => rfl

theorem target_at {D : Filling} (hD : 0 < D.1) (J : JoinedDisk D.1 D.2) (u : Seeds)
    (w : Window) (j : ℕ) : (startCaller J u w).targetAt (seeded J u) j =
      J.interior.boundary[placeNum w D.1 ⌊sourceSeed u J.interior.key * (D.1 : ℝ)⌋₊
        ⌊targetSeed u J.interior.key j * (D.1 : ℝ)⌋₊]? := by
  have hlen : J.interior.boundary.length = D.1 := boundary_length J.interior
  cases w with
  | none =>
    have hs := start_index hD J u none
    change ((cyclicSlot (J.interior.boundary.rotate (startCaller J u none).sourceIndex).length
      (targetSeed u J.interior.key j)).bind fun i =>
        (J.interior.boundary.rotate (startCaller J u none).sourceIndex)[i.val]?) = _
    rw [hs, List.length_rotate, hlen, cyclicSlot_pos hD, Option.bind_some,
      List.getElem?_rotate (by rw [hlen]; exact Nat.mod_lt _ hD), hlen]
    rfl
  | some w =>
    change ((cyclicSlot J.interior.boundary.length (targetSeed u J.interior.key j)).bind
      fun i => J.interior.boundary[i.val]?) = _
    rw [hlen, cyclicSlot_pos hD, Option.bind_some]
    rfl

theorem placeNum_lt {k : ℕ} (hk : 0 < k) (w : Window) (m r : ℕ) : placeNum w k m r < k := by
  cases w <;> exact Nat.mod_lt _ hk

/-- The tags of a trace which has a target. -/
theorem tag_eq {D : Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) {t : ℕ}
    (ht : (startCaller J u w).target (seeded J u) = some t) (j : ℕ) :
    sInf {i | ∃ i' ev t, i = i' + 1 ∧
        (callerTrace (seeded J u) (startCaller J u w))[i']? = some ev ∧
        (startCaller J u w).targetAt (seeded J u) j = some t ∧ t ∈ ev.child.boundary} =
      tag w (callerSplit (seeded J u) (startCaller J u w),
          callerSteps (seeded J u) (startCaller J u w))
        ⌊sourceSeed u J.interior.key * (D.1 : ℝ)⌋₊
        ⌊targetSeed u J.interior.key j * (D.1 : ℝ)⌋₊ := by
  have hc : CallerValid (x := seeded J u) (startCaller J u w) := fan_valid D J u w [] rfl
  have hdisk : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  have hD : 0 < D.1 := by
    have h2 := target_perimeter hc (by simp [ht])
    rw [hdisk] at h2
    exact lt_of_lt_of_le (by decide) h2
  have hz := caller_initial hc ht
  have hper := valid_perimeter hz
  have hlen : J.interior.boundary.length = D.1 := boundary_length J.interior
  have hspec := target_spec ht
  have htm := hc.2.1 t hspec.1
  have hnodup : J.interior.boundary.Nodup := hdisk ▸ boundary_nodup _ hc.1
  have hsrc : (startCaller J u w).sourceIndex < D.1 := by
    have h := hc.2.2
    rw [hdisk] at h
    exact h.resolve_right (Nat.pos_iff_ne_zero.mp hD)
  have hne : (startCaller J u w).sourceIndex ≠ J.interior.boundary.idxOf t := by
    intro he
    apply hspec.2
    rw [hdisk] at htm
    simp only [FanCaller.active, hdisk, he, List.getElem?_idxOf htm, Option.getD_some]
  rw [hdisk] at hz hper htm
  have hti : J.interior.boundary.idxOf t < J.interior.boundary.length :=
    List.idxOf_lt_length_iff.mpr htm
  set s := (startCaller J u w).sourceIndex with hs
  set b := frameAt J.interior.boundary s (J.interior.boundary.idxOf t) with hb
  have hsplit : callerSplit (seeded J u) (startCaller J u w) = b.lengths := by
    simp only [callerSplit, ht, Option.getD_some, hdisk, ← hs, ← hb]
  have htrace : callerTrace (seeded J u) (startCaller J u w) =
      peelTrace (seeded J u) (6 * (J.index + 1) + 1) ⟨J.interior, b⟩ := by
    simp only [callerTrace, ht, hdisk, routeTrace, ← hs, ← hb]
  have hp : b.lengths.perimeter = D.1 := hper.symm
  have hidx : (s + b.lengths.left + 1) % D.1 = J.interior.boundary.idxOf t := by
    have h := target_index (l := J.interior.boundary) (by rwa [hlen]) hti hne
    rwa [hlen] at h
  have hlt := placeNum_lt hD w ⌊sourceSeed u J.interior.key * (D.1 : ℝ)⌋₊
    ⌊targetSeed u J.interior.key j * (D.1 : ℝ)⌋₊
  have hat := target_at hD J u w j
  set p := placeNum w D.1 ⌊sourceSeed u J.interior.key * (D.1 : ℝ)⌋₊
    ⌊targetSeed u J.interior.key j * (D.1 : ℝ)⌋₊ with hpdef
  rw [← hlen] at hlt
  have hget : J.interior.boundary[p]? = some J.interior.boundary[p] :=
    List.getElem?_eq_getElem hlt
  rw [hget] at hat
  have ho : OldBoundary J.interior.boundary J.interior :=
    oldBoundary_of_subset hz.1 (fun _ h => h)
  have hn : SidePrefix J.interior.boundary b b.lengths := by
    intro a
    rw [lengths_get]
    refine ⟨le_rfl, fun i hi => iff_of_true ?_ hi⟩
    exact frameAt_mem (List.getElem_mem hi)
  have hcuts (i : ℕ) := trace_cuts (seeded J u) (List.getElem_mem hlt)
    (6 * (J.index + 1) + 1) ⟨J.interior, b⟩ b.lengths ho hn (fun _ _ _ => rfl) i
  have hrange : List.range J.interior.boundary.length = List.range D.1 :=
    congrArg List.range hlen
  have hpos (a : F14.Side) (h : ℕ) := side_position hnodup hget s
    (J.interior.boundary.idxOf t) a h
  simp only [hrange] at hpos
  unfold tag
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, callerSteps]
  rw [hsplit, htrace, hp, ← start_index hD J u w, ← hs, hidx, ← hpdef]
  simp only [hat, Option.some.injEq]
  constructor
  · rintro ⟨i', ev, v, hi, hev, rfl, hv⟩
    obtain ⟨a, h, hcut, hh⟩ := (hcuts i').1 ⟨ev, hev, hv⟩
    exact ⟨i', hi, a, h, hcut, (hpos a h).1 hh⟩
  · rintro ⟨i', hi, a, h, hcut, hh⟩
    obtain ⟨ev, hev, hv⟩ := (hcuts i').2 ⟨a, h, hcut, (hpos a h).2 hh⟩
    exact ⟨i', ev, _, hi, hev, rfl, hv⟩

/-- The identity holds at every point, for every disk and all real seeds. -/
theorem rootRecord_eq (w : Window) (x : FanInput) :
    rootRecord w x = recode w (observation w x) := by
  obtain ⟨D, u⟩ := x
  cases hJ : joinedDisk D.2 with
  | none => simp [observation, rootRecord, rootNumbers, hJ, recode, wordOf, tag_nil]
  | some J =>
    simp only [observation, rootRecord, rootNumbers, hJ, recode, wordOf]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun j => ?_)))
    cases ht : (startCaller J u w).target (seeded J u) with
    | none =>
      have hnil : callerTrace (seeded J u) (startCaller J u w) = [] := by
        simp only [callerTrace, ht]
      simp [callerSteps, hnil, tag_nil]
    | some t =>
      have hc : CallerValid (x := seeded J u) (startCaller J u w) :=
        fan_valid D J u w [] rfl
      have hp : (callerSplit (seeded J u) (startCaller J u w)).perimeter = D.1 := by
        have h := valid_perimeter (caller_initial hc ht)
        have hdisk : (startCaller J u w).disk.filling.1 = D.1 := by cases w <;> rfl
        simp only [callerSplit, ht, Option.getD_some]
        exact h.symm.trans hdisk
      simp only [scaled, hp]
      exact tag_eq J u w ht j

theorem Gap3_of : CriticalFK.P800.Gap3 := fun _ _ w _ =>
  ⟨recode w, recode_measurable w, fun _ => rfl,
    Filter.Eventually.of_forall (rootRecord_eq w)⟩

end CriticalFK.P961

#print axioms CriticalFK.P961.Gap3_of
