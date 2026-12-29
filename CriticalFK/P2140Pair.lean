import CriticalFK.P2140Along
import CriticalFK.P1825Pair
import CriticalFK.P1825Match
import CriticalFK.P2139Cap

/-! P2140: a caller c below an entry d with its own labels, and the caller below the copy d' of the entry which reads approximate labels: both
take their first label on the rim, with the same number. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291
open P1825 (Arc target_first)

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}

/-- The entry d, N of its labels with the numbers σ j, slots Q j near them. -/
structure Aim (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (N : ℕ) (σ Q : ℕ → ℕ) : Prop where
  good : P1589.Good x d
  zero : d.sourceIndex = 0
  old : d.fresh = false
  sub : ∀ t ∈ d.eligible, t ∈ d.disk.boundary
  elig : ∀ m t, d.targetAt x m = some t → t ∈ d.disk.boundary → t ∈ d.eligible
  spot : ∀ j < N, ∃ t u, d.targetAt x (σ j) = some t ∧ t ∈ d.disk.boundary ∧ d.disk.boundary[Q j]? = some u ∧ u ∈ d.eligible
  first : ∀ j < N, ∀ m < σ j, ∀ t, d.targetAt x m = some t → t ∈ d.disk.boundary → ∃ i < j, m = σ i

/-- The copy of the entry which has the slots Q j as labels. -/
structure Copy (S : Across x y) (tw : Bool) (d : FanCaller (ST1.representative x.1.1)) (d' : FanCaller (ST1.representative y.1.1)) (N : ℕ)
    (Q : ℕ → ℕ) : Prop where
  disks : DiskRel S.rel d.disk d'.disk
  blue : d'.disk.blue = (tw ^^ d.disk.blue)
  good : P1589.Good y d'
  zero : d'.sourceIndex = 0
  old : d'.fresh = false
  lab : ∀ j < N, ∀ u, d.disk.boundary[Q j]? = some u → d'.targetAt y j = some (S.names u)
  elig : ∀ t, S.names t ∈ d'.eligible ↔ ∃ j < N, d.disk.boundary[Q j]? = some t

/-- What is used at a caller c below d: slot and label have the same fate, neither is the active slot, and one of the labels is there. -/
structure Lead (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (N : ℕ) (σ Q : ℕ → ℕ)
    (c : FanCaller (ST1.representative x.1.1)) : Prop where
  apart : ∀ j < N, ∀ t u, d.targetAt x (σ j) = some t → d.disk.boundary[Q j]? = some u →
    (t ∈ c.disk.boundary ↔ u ∈ c.disk.boundary) ∧ (t ∈ c.disk.boundary → 0 < c.disk.boundary.idxOf t ∧ 0 < c.disk.boundary.idxOf u)
  seen : ∃ j < N, ∃ t, d.targetAt x (σ j) = some t ∧ t ∈ c.disk.boundary

/-- Both callers continue the lists of the entries, in the same disk. -/
structure Pair (S : Across x y) (tw : Bool) (d : FanCaller (ST1.representative x.1.1)) (d' : FanCaller (ST1.representative y.1.1))
    (c : FanCaller (ST1.representative x.1.1)) (c' : FanCaller (ST1.representative y.1.1)) : Prop where
  disks : DiskRel S.rel c.disk c'.disk
  blue : c'.disk.blue = (tw ^^ c.disk.blue)
  good : P1589.Good x c
  good' : P1589.Good y c'
  zero : c.sourceIndex = 0
  zero' : c'.sourceIndex = 0
  lab : ∀ j, c.targetAt x j = d.targetAt x j
  lab' : ∀ j, c'.targetAt y j = d'.targetAt y j
  elig : ∀ t, t ∈ c.eligible ↔ t ∈ d.eligible ∧ t ∈ c.disk.boundary
  elig' : ∀ t, S.names t ∈ c'.eligible ↔ S.names t ∈ d'.eligible ∧ t ∈ c.disk.boundary
  rim : P964.Rimmed (x := x) d.disk.boundary c.disk
  arc : Arc d.disk.boundary c.disk.boundary

theorem active_zero {c : FanCaller (ST1.representative x.1.1)} (h : c.sourceIndex = 0) {t : ℕ} (ht : 0 < c.disk.boundary.idxOf t) : t ≠ c.active := by
  rintro rfl
  refine absurd ht (not_lt.2 (Nat.le_zero.2 ?_))
  unfold FanCaller.active
  rw [h]
  cases hb : c.disk.boundary with
  | nil => rfl
  | cons a L => simp

theorem names_boundary {C : EmbeddedDisk (ST1.representative x.1.1)} {C' : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel C C')
    (t : ℕ) : S.names t ∈ C'.boundary ↔ t ∈ C.boundary := by
  rw [h.boundary S.number]; simp

variable {d c : FanCaller (ST1.representative x.1.1)} {d' c' : FanCaller (ST1.representative y.1.1)} {N : ℕ} {σ Q : ℕ → ℕ}

/-- **The same number.** -/
theorem Pair.target (P : Pair S tw d d' c c') (A : Aim x d N σ Q) (K : Copy S tw d d' N Q) (L : Lead x d N σ Q c) :
    ∃ t u, Ready x c t ∧ Ready y c' (S.names u) ∧ c'.disk.boundary.idxOf (S.names u) = c.disk.boundary.idxOf u ∧
      ∃ j < N, d.targetAt x (σ j) = some t ∧ d.disk.boundary[Q j]? = some u := by
  set j := Nat.find L.seen
  obtain ⟨hj, t, ht, htc⟩ := Nat.find_spec L.seen
  have hmin : ∀ i < j, ∀ t, d.targetAt x (σ i) = some t → t ∉ c.disk.boundary := fun i hi t h1 h2 =>
    Nat.find_min L.seen hi ⟨hi.trans hj, t, h1, h2⟩
  obtain ⟨t₁, u, e1, htd, hu, hue⟩ := A.spot j hj
  cases ht.symm.trans e1
  obtain ⟨a1, a2⟩ := L.apart j hj t u ht hu
  obtain ⟨b1, b2⟩ := a2 htc
  have huc := a1.1 htc
  have hsub : ∀ t ∈ c.eligible, t ∈ d.disk.boundary := fun t h => A.sub t ((P.elig t).1 h).1
  have r1 : c.target x = some t := by
    refine target_first (n := σ j) ((P.lab _).trans ht) ((P.elig t).2 ⟨A.elig _ t ht htd, htc⟩) (active_zero P.zero b1) fun m hm v hv hve => ?_
    rw [P.lab] at hv
    obtain ⟨i, hi, rfl⟩ := A.first j hj m hm v hv (hsub v hve)
    exact hmin i hi v hv ((P.elig v).1 hve).2
  have hidx : ∀ v, c'.disk.boundary.idxOf (S.names v) = c.disk.boundary.idxOf v := fun v => by
    rw [P.disks.boundary S.number]; exact idxOf_map_perm S.names _ v
  have r2 : c'.target y = some (S.names u) := by
    refine target_first (n := j) ((P.lab' _).trans (K.lab j hj u hu)) ((P.elig' u).2 ⟨(K.elig u).2 ⟨j, hj, hu⟩, huc⟩)
      (active_zero P.zero' (by rw [hidx]; exact b2)) fun i hi v hv hve => ?_
    obtain ⟨s, w, q1, -, q2, -⟩ := A.spot i (hi.trans hj)
    rw [P.lab', K.lab i (hi.trans hj) w q2] at hv
    cases hv
    exact hmin i hi s q1 ((L.apart i (hi.trans hj) s w q1 q2).1.2 ((P.elig' w).1 hve).2)
  exact ⟨t, u, ⟨P.good.1, P.good.2, P.zero, r1⟩, ⟨P.good'.1, P.good'.2, P.zero', r2⟩, hidx u, j, hj, ht, hu⟩

theorem rimmed_self (hi : Function.Injective d.disk.dart) : P964.Rimmed (x := x) d.disk.boundary d.disk := by
  intro a ha
  obtain ⟨b, hb, h⟩ := P964.boundary_slot ha
  exact hi (sideNumber_injective h) ▸ hb

theorem Pair.root (A : Aim x d N σ Q) (K : Copy S tw d d' N Q) : Pair S tw d d' d d' :=
  ⟨K.disks, K.blue, A.good, K.good, A.zero, K.zero, fun _ => rfl, fun _ => rfl, fun t => ⟨fun h => ⟨h, A.sub t h⟩, fun h => h.1⟩,
    fun t => ⟨fun h => ⟨h, by obtain ⟨j, -, h⟩ := (K.elig t).1 h; exact List.mem_of_getElem? h⟩, fun h => h.1⟩, rimmed_self A.good.1.1, .refl _⟩

variable {e : PeelEvent (ST1.representative x.1.1)} {e' : PeelEvent (ST1.representative y.1.1)} {z z'}

/-- A fresh child has a fresh partner, which is the same caller. -/
theorem Pair.fresh (hM : Marked S tw) (P : Pair S tw d d' c c') (A : Aim x d N σ Q) (K : Copy S tw d d' N Q)
    (he : e ∈ callerTrace x c) (he' : e' ∈ callerTrace y c') (h : Same S tw z e z' e') (hf : (detachedCaller x c e).fresh = true) :
    P1589.Rel S tw (detachedCaller x c e) (detachedCaller y c' e') := by
  have hf' : (detachedCaller y c' e').fresh = true := by
    rw [P1825.fresh_iff] at hf ⊢
    rcases hf with ⟨s, runs, h1⟩ | h1
    · exact .inl ⟨s, runs, h.step.symm.trans h1⟩
    · refine .inr fun u hu huC => ?_
      obtain ⟨v, rfl⟩ := S.names.surjective u
      obtain ⟨h2, h3⟩ := (P.elig' v).1 hu
      obtain ⟨j, hj, h4⟩ := (K.elig v).1 h2
      obtain ⟨_, w, -, -, h5, h6⟩ := A.spot j hj
      cases h4.symm.trans h5
      exact h1 v ((P.elig v).2 ⟨h6, h3⟩) ((names_boundary h.child v).1 huC)
  have hdir : callerDirection x (detachedCaller x c e) = callerDirection y (detachedCaller y c' e') := by
    rw [P1825.fresh_step hf, P1825.fresh_step hf', ← h.step]
    cases hs : e.step with
    | bridge s j => rfl
    | face s runs =>
      obtain ⟨w, hw, hwa⟩ := caller_event_located P.good.2 he
      obtain ⟨w', hw', hwb⟩ := caller_event_located P.good'.2 he'
      have h1 := P1589.face_direction hw hwa hs
      have h2 := P1589.face_direction hw' hwb (h.step.symm.trans hs)
      have hd : physicalDirection x e.child.outerFlag = physicalDirection y e'.child.outerFlag := by
        cases h1' : physicalDirection x e.child.outerFlag <;>
          cases h2' : physicalDirection y e'.child.outerFlag <;> simp_all
      simpa only [freshCaller, callerDirection, Bool.true_and] using hd
  rw [P1825.fresh_step hf, P1825.fresh_step hf', ← h.step] at hdir ⊢
  exact P1589.fresh_rel hM h.child h.blue _ hdir

/-- A child which keeps the list. -/
theorem Pair.child (P : Pair S tw d d' c c') (A : Aim x d N σ Q) (K : Copy S tw d d' N Q)
    (he : e ∈ callerTrace x c) (he' : e' ∈ callerTrace y c') (h : Same S tw z e z' e') (hf : (detachedCaller x c e).fresh = false)
    (L : Lead x d N σ Q (detachedCaller x c e)) : Pair S tw d d' (detachedCaller x c e) (detachedCaller y c' e') := by
  have hdisk : (detachedCaller x c e).disk = e.child := P505.detachedCaller_disk _ _ _
  have hdisk' : (detachedCaller y c' e').disk = e'.child := P505.detachedCaller_disk _ _ _
  have hsub : ∀ t ∈ e.child.boundary, t ∈ d.disk.boundary → t ∈ c.disk.boundary := by
    intro t h1 h2
    obtain ⟨b, hb, rfl⟩ := P964.boundary_slot h1
    obtain ⟨b', hb'⟩ := (P1589.event_below he).1 b
    rw [hb'] at h2 ⊢
    exact P964.slot_boundary (P.rim b' h2)
  have hf' : (detachedCaller y c' e').fresh = false := by
    obtain ⟨j, hj, t, ht, htc⟩ := L.seen
    obtain ⟨t₁, u, e1, -, hu, hue⟩ := A.spot j hj
    cases ht.symm.trans e1
    have huc := (L.apart j hj t u ht hu).1.1 htc
    rw [hdisk] at huc
    by_contra hn
    rw [Bool.not_eq_false, P1825.fresh_iff] at hn
    rcases hn with ⟨s, runs, h1⟩ | h1
    · have : (detachedCaller x c e).fresh = true := P1825.fresh_iff.2 (.inl ⟨s, runs, h.step.trans h1⟩)
      rw [hf] at this; cases this
    · exact h1 _ ((P.elig' u).2 ⟨(K.elig u).2 ⟨j, hj, hu⟩, hsub u huc (A.sub u hue)⟩) ((names_boundary h.child u).2 huc)
  have hform := P1825.old_form hf
  have hform' := P1825.old_form hf'
  obtain ⟨r1, r2⟩ := P1825.arc_child P.good.1 P.good.2 P.zero P.rim P.arc he hf
  refine ⟨?_, ?_, ⟨detached_valid he, detached_located P.good.2 he⟩, ⟨detached_valid he', detached_located P.good'.2 he'⟩, by rw [hform], by rw [hform'],
    fun j => ?_, fun j => ?_, fun t => ?_, fun t => ?_, hdisk ▸ r1, hdisk ▸ r2⟩
  · rw [hdisk, hdisk']; exact h.child
  · rw [hdisk, hdisk']; exact h.blue
  · rw [hform]; exact P.lab j
  · rw [hform']; exact P.lab' j
  · rw [hform]
    simp only [List.mem_filter, decide_eq_true_eq, P.elig]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub t h.2 (A.sub t h.1)⟩, h.2⟩⟩
  · rw [hdisk, hform']
    simp only [List.mem_filter, decide_eq_true_eq, P.elig', names_boundary h.child]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub t h.2 ?_⟩, h.2⟩⟩
    obtain ⟨j, -, h⟩ := (K.elig t).1 h.1
    exact List.mem_of_getElem? h

end CriticalFK.P2140
