import CriticalFK.P956Tape
import CriticalFK.P956Geometry
import MoT.S06P8D

/-! P956: the child tapes and the root record as functions of the trace, of the root
numbers and of the raw tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 S48 P657 P842

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window)

abbrev Ev := PeelEvent (ST1.representative J.sample.1)

/-- The eligible slots at the root; they do not depend on the seeds. -/
def elig : List ℕ := match w with
  | none => J.interior.boundary
  | some p => (J.interior.boundary.take p.2).drop p.1

theorem start_eligible (u : Seeds) : (startCaller J u w).eligible = elig J w := by
  cases w <;> rfl

theorem start_disk (u : Seeds) : (startCaller J u w).disk = J.interior := by
  cases w <;> rfl

theorem start_pool (u : Seeds) : (startCaller J u w).poolKey = J.interior.key := by
  cases w <;> rfl

def kept (ev : Ev J) : List ℕ := match ev.step with
  | .face _ _ => []
  | .bridge _ _ => (elig J w).filter (· ∈ ev.child.boundary)

theorem kept_mem {ev : Ev J} {t : ℕ} (h : t ∈ kept J w ev) : t ∈ elig J w ∧ t ∈ ev.child.boundary := by
  unfold kept at h
  split at h
  · simp at h
  · simpa using h

theorem kept_iff {ev : Ev J} (h : kept J w ev ≠ []) (t : ℕ) :
    t ∈ kept J w ev ↔ t ∈ elig J w ∧ t ∈ ev.child.boundary := by
  unfold kept at h ⊢
  split at h <;> rename_i hs
  · exact absurd rfl h
  · simp

theorem detached_kept (u : Seeds) (ev : Ev J) :
    ((detachedCaller (seeded J u) (startCaller J u w) ev).fresh = false ↔ kept J w ev ≠ []) ∧
    (kept J w ev ≠ [] →
      (detachedCaller (seeded J u) (startCaller J u w) ev).eligible = kept J w ev ∧
      ∀ j, (detachedCaller (seeded J u) (startCaller J u w) ev).targetAt (seeded J u) j =
        (startCaller J u w).targetAt (seeded J u) j) := by
  unfold detachedCaller kept
  cases ev.step with
  | face s r => simp [freshCaller]
  | bridge s r =>
    dsimp only
    rw [start_eligible]
    by_cases h : (elig J w).filter (· ∈ ev.child.boundary) = []
    · simp [h, freshCaller]
    · rw [ite_eq_right h]
      exact ⟨by simp [h], fun _ => ⟨rfl, fun j => rfl⟩⟩

/-- The slot number `t` in the numbering of the child. -/
def place (ev : Ev J) (t : ℕ) : ℕ := match sideOption ev.child with
  | none => 0
  | some A => A.cap.interior.boundary.idxOf (A.names.symm t)

def planOf (ev : Ev J) : Option Plan := match sideOption ev.child with
  | none => none
  | some A => if 0 < ev.child.filling.1 ∧ kept J w ev ≠ [] then
      some ⟨A.cap.interior.key, ev.child.filling.1, ((kept J w ev).map (place J ev)).toFinset⟩ else none

/-- The entries of the root list which are kept by the child. -/
def streamOf (u : Seeds) (ev : Ev J) (m : ℕ) : ℕ := if planOf J w ev = none then 0 else
  place J ev (((startCaller J u w).targetAt (seeded J u) (Nat.nth (fun j =>
    ∃ t, (startCaller J u w).targetAt (seeded J u) j = some t ∧ t ∈ kept J w ev) m)).getD 0)

def plans (tr : List (Ev J)) (i : ℕ) : Option Plan := (tr[i]?).bind (planOf J w)

def streams (u : Seeds) (tr : List (Ev J)) (i : ℕ) : ℕ → ℕ := match tr[i]? with
  | none => 0
  | some ev => streamOf J w u ev

def trace (u : Seeds) : List (Ev J) := callerTrace (seeded J u) (startCaller J u w)

def tapesT (u : Seeds) (tr : List (Ev J)) (r : Tapes) : Tapes :=
  fun i => applyPlan (plans J w tr i) (streams J w u tr i) (r i)

theorem childTapes_eq (hJ : joinedDisk D.2 = some J) (u : Seeds) (r : Tapes) :
    childTapes w (D,u) r = tapesT J w u (trace J w u) r := by
  funext i q
  simp only [childTapes, hJ, tapesT, plans, streams, trace]
  cases (callerTrace (seeded J u) (startCaller J u w))[i]? with
  | none => rfl
  | some ev =>
    obtain ⟨h1, h2⟩ := detached_kept J w u ev
    simp only [Option.bind_some, h1]
    cases hs : sideOption ev.child with
    | none => simp only [planOf, hs, applyPlan]
    | some A =>
      by_cases h : 0 < ev.child.filling.1 ∧ kept J w ev ≠ []
      · obtain ⟨he, ht⟩ := h2 h.2
        have hp : planOf J w ev = some ⟨A.cap.interior.key, ev.child.filling.1,
            ((kept J w ev).map (place J ev)).toFinset⟩ := by
          simp only [planOf, hs, ite_eq_left h]
        have hpl : place J ev = fun t => A.cap.interior.boundary.idxOf (A.names.symm t) := by
          funext t; simp only [place, hs]
        simp only [hp, applyPlan]
        by_cases hq : q.1 = 2 ∧ q.2.1 = A.cap.interior.key
        · rw [ite_eq_left ⟨h.1, h.2, hq⟩, ite_eq_left hq, he]
          congr 1
          · rw [hpl]
          · funext m
            simp only [streamOf, hp, entry, he, ht, hpl]
            simp
        · rw [ite_eq_right (fun h' => hq h'.2.2), ite_eq_right hq]
      · have hp : planOf J w ev = none := by simp only [planOf, hs, ite_eq_right h]
        simp only [hp, applyPlan]
        rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- The trace stored in a history. -/
def evs {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J) (e : Events D) : List (Ev J) :=
  cast (by unfold Events; rw [hJ]) e

theorem evs_history {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J) (u : Seeds) :
    evs hJ (history w (D,u)).2 = trace J w u := by
  unfold evs history trace
  dsimp only
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  dsimp only [id, Events]
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  generalize joinedDisk D.2 = X at *
  subst hJ
  intros
  rfl

def coarse (tr : List (Ev J)) (o : Option ℕ) : ℕ :=
  sInf {i | ∃ i' ev t, i = i' + 1 ∧ tr[i']? = some ev ∧ o = some t ∧ t ∈ ev.child.boundary}

def fillT (tr : List (Ev J)) (i : ℕ) : S08.Filling :=
  ((tr[i]?).map fun ev => ev.child.filling).getD ⟨0,S03.pointDisk⟩

def recT (u : Seeds) (tr : List (Ev J)) : Record × (ℕ → S08.Filling) :=
  ((callerSplit (seeded J u) (startCaller J u w), tr.map (·.step), sourceSeed u J.interior.key,
    fun j => coarse J tr ((startCaller J u w).targetAt (seeded J u) j)), fillT J tr)

theorem rec_eq (hJ : joinedDisk D.2 = some J) (u : Seeds) :
    (rootRecord w (D,u), fillings w (D,u)) = recT J w u (trace J w u) := by
  refine Prod.ext ?_ ?_
  · simp only [rootRecord, hJ]
    rfl
  · funext i
    simp only [fillings, hJ]
    rfl

/-! Only the root numbers are read. -/

def seedsOf (key : List ℕ) (z : ℝ × (ℕ → ℝ)) : Seeds := fun q =>
  if q.2.1 = key then if q.1 = 1 then z.1 else if q.1 = 2 then z.2 q.2.2 else 0 else 0

theorem seedsOf_source (key z) : sourceSeed (seedsOf key z) key = z.1 := by
  simp [sourceSeed, seedsOf]

theorem seedsOf_target (key z) : targetSeed (seedsOf key z) key = z.2 := by
  funext j; simp [targetSeed, seedsOf]

theorem seedsOf_measurable (key : List ℕ) : Measurable (seedsOf key) := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold seedsOf
  split_ifs
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_const
  · exact measurable_const

variable {u v : Seeds}

theorem start_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key) :
    startCaller J u w = startCaller J v w := by
  cases w with
  | none => simp only [startCaller, freshCaller, hs]
  | some p => rfl

theorem targetAt_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key)
    (ht : targetSeed u J.interior.key = targetSeed v J.interior.key) (j : ℕ) :
    (startCaller J u w).targetAt (seeded J u) j = (startCaller J v w).targetAt (seeded J v) j := by
  rw [start_congr J w hs]
  simp only [FanCaller.targetAt, start_pool, ht]

theorem target_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key)
    (ht : targetSeed u J.interior.key = targetSeed v J.interior.key) :
    (startCaller J u w).target (seeded J u) = (startCaller J v w).target (seeded J v) := by
  have h := targetAt_congr J w hs ht
  have ha : (startCaller J u w).active = (startCaller J v w).active := by rw [start_congr J w hs]
  unfold FanCaller.target
  simp only [h, ha, start_eligible]

theorem recT_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key)
    (ht : targetSeed u J.interior.key = targetSeed v J.interior.key) (tr : List (Ev J)) :
    recT J w u tr = recT J w v tr := by
  simp only [recT, targetAt_congr J w hs ht, hs, callerSplit, target_congr J w hs ht]
  rw [start_congr J w hs]

theorem tapesT_congr (hs : sourceSeed u J.interior.key = sourceSeed v J.interior.key)
    (ht : targetSeed u J.interior.key = targetSeed v J.interior.key) (tr : List (Ev J)) :
    tapesT J w u tr = tapesT J w v tr := by
  funext r i
  simp only [tapesT, streams]
  cases tr[i]? with
  | none => rfl
  | some ev =>
    have : streamOf J w u ev = streamOf J w v ev := by
      funext m
      simp only [streamOf, targetAt_congr J w hs ht]
    simp only [this]

/-! Measurability for a fixed trace. -/

/-- The old rim, given the slot of the source. -/
def rim (n : ℕ) : List ℕ := match w with
  | none => J.interior.boundary.rotate n
  | some _ => J.interior.boundary

theorem start_rim (u : Seeds) :
    (startCaller J u w).originalRim = rim J w (slot D.1 (sourceSeed u J.interior.key)) := by
  cases w <;> rfl

def readSlot (l : List ℕ) (n : ℕ) : Option ℕ := if 0 < l.length then l[n]? else none

theorem targetAt_eq (u : Seeds) (j : ℕ) : (startCaller J u w).targetAt (seeded J u) j =
    readSlot (rim J w (slot D.1 (sourceSeed u J.interior.key)))
      (slot (rim J w (slot D.1 (sourceSeed u J.interior.key))).length
        (targetSeed u J.interior.key j)) := by
  rw [← start_rim]
  simp only [FanCaller.targetAt, start_pool, readSlot]
  by_cases h : 0 < (startCaller J u w).originalRim.length
  · rw [ite_eq_left h, slot_eq h]
    simp only [cyclicSlot, h, dite_true]
    rfl
  · rw [ite_eq_right h]
    simp only [cyclicSlot, h, dite_false]
    rfl

theorem comp_nat {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] {g : ℕ → X → β}
    (hg : ∀ n, Measurable (g n)) {n : X → ℕ} (hn : Measurable n) : Measurable fun x => g (n x) x :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × X => g q.1 q.2) hg).comp
    (hn.prodMk measurable_id)

theorem readSlot_measurable {β : Type*} [MeasurableSpace β] (f : Option ℕ → β) (l : List ℕ)
    (q : SeedKey) : Measurable fun u : Seeds => f (readSlot l (slot l.length (u q))) := by
  have h1 : Measurable fun m : ℕ => f (readSlot l m) := measurable_of_countable _
  exact h1.comp ((slot_measurable l.length).comp (measurable_pi_apply q))

theorem targetAt_measurable {β : Type*} [MeasurableSpace β] (f : Option ℕ → β) (j : ℕ) :
    Measurable fun u : Seeds => f ((startCaller J u w).targetAt (seeded J u) j) := by
  have he : (fun u : Seeds => f ((startCaller J u w).targetAt (seeded J u) j)) = fun u : Seeds =>
      f (readSlot (rim J w (slot D.1 (u (1, J.interior.key, 0))))
        (slot (rim J w (slot D.1 (u (1, J.interior.key, 0)))).length
          (u (2, J.interior.key, j)))) := by
    funext u; rw [targetAt_eq]; rfl
  rw [he]
  have hn : Measurable fun u : Seeds => slot D.1 (u (1, J.interior.key, 0)) :=
    (slot_measurable D.1).comp (measurable_pi_apply _)
  exact comp_nat (g := fun n (u : Seeds) => f (readSlot (rim J w n)
    (slot (rim J w n).length (u (2, J.interior.key, j)))))
    (fun n => readSlot_measurable f (rim J w n) _) hn

theorem streams_measurable (tr : List (Ev J)) : Measurable fun u : Seeds => streams J w u tr := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold streams
  cases tr[i]? with
  | none => exact measurable_const
  | some ev =>
    refine measurable_pi_iff.2 fun m => ?_
    unfold streamOf
    by_cases h : planOf J w ev = none
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h, ite_false]
      let K : ℕ → Seeds → Prop := fun j u =>
        ∃ t, (startCaller J u w).targetAt (seeded J u) j = some t ∧ t ∈ kept J w ev
      have hK : ∀ j, MeasurableSet {u | K j u} := fun j => by
        have := targetAt_measurable J w (fun o => decide (∃ t, o = some t ∧ t ∈ kept J w ev)) j
          (measurableSet_singleton true)
        simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using this
      have hn : Measurable fun u : Seeds => Nat.nth (fun j => K j u) m :=
        MoT.S06P8.measurable_nth (p := K) hK m
      exact comp_nat (g := fun n u => place J ev (((startCaller J u w).targetAt (seeded J u) n).getD 0))
        (fun n => targetAt_measurable J w (fun o => place J ev (o.getD 0)) n) hn

theorem tapesT_measurable (tr : List (Ev J)) :
    Measurable fun q : Seeds × Tapes => tapesT J w q.1 tr q.2 :=
  measurable_pi_iff.2 fun i => (applyPlan_measurable (plans J w tr i)).comp
    (((measurable_pi_apply i).comp ((streams_measurable J w tr).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem recT_measurable (hJ : joinedDisk D.2 = some J) (hr : Measurable (rootRecord w))
    (tr : List (Ev J)) : Measurable fun u : Seeds => recT J w u tr := by
  have h1 : Measurable fun u : Seeds => callerSplit (seeded J u) (startCaller J u w) := by
    have : (fun u : Seeds => callerSplit (seeded J u) (startCaller J u w)) =
        fun u => (rootRecord w (D,u)).1 := by funext u; simp only [rootRecord, hJ]
    rw [this]
    exact measurable_fst.comp (hr.comp measurable_prodMk_left)
  refine Measurable.prodMk (h1.prodMk (measurable_const.prodMk (Measurable.prodMk
    (measurable_pi_apply _) ?_))) measurable_const
  exact measurable_pi_iff.2 fun j =>
    targetAt_measurable J w (coarse J tr) j

end CriticalFK.P956

#print axioms CriticalFK.P956.childTapes_eq
#print axioms CriticalFK.P956.recT_measurable
