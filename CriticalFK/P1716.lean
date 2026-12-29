import CriticalFK.P1716Keys
import CriticalFK.P1664Plan
import CriticalFK.P1291Entry

/-! P1716: the numbers inside of a disk which is named by rules are not read when it is looked for. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1716
open I01 S03 S48 P656 P659 P843 P1664

section disks
variable {n : ℕ+} {M : ST1.Decorated n}

def Below (D C : EmbeddedDisk M) : Prop := range D.dart ⊆ range C.dart

theorem Below.avoids {D C : EmbeddedDisk M} (h : Below D C) {s : ℕ} (hs : Avoids C s) : Avoids D s := by
  intro b hb
  obtain ⟨c, hc⟩ := h ⟨b, rfl⟩
  exact hs c (by rw [hc]; exact hb)

theorem Below.miss {D C : EmbeddedDisk M} (h : Below D C) {t} (hs : ∀ b, C.dart b ≠ .inl t) (b) :
    D.dart b ≠ .inl t := by
  intro hb
  obtain ⟨c, hc⟩ := h ⟨b, rfl⟩
  exact hs c (hc.trans hb)
end disks

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {w u : Seeds} {D : EmbeddedDisk (ST1.representative y.1)}

theorem event_below {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a}
    (h : IsPeelEvent x z a) : Below a.child z.disk ∧ Below a.after.disk z.disk := by
  obtain ⟨⟨f,_,hf⟩,⟨g,_,hg⟩⟩ := event_sub h
  exact ⟨by rintro _ ⟨b,rfl⟩; exact ⟨f b,(hf b).symm⟩, by rintro _ ⟨b,rfl⟩; exact ⟨g b,(hg b).symm⟩⟩

theorem trace_below {x : FiniteSample k} (fuel : ℕ) : ∀ {z : PeelState (ST1.representative x.1.1)} {a},
    a ∈ peelTrace x fuel z → Below a.child z.disk ∧ Below a.after.disk z.disk := by
  induction fuel with
  | zero => intro z a h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z a h
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      have hb := event_below (nextPeel_some hn)
      simp only [peelTrace, hn, List.mem_cons] at h
      rcases h with rfl | h
      · exact hb
      · exact ⟨(ih h).1.trans hb.2, (ih h).2.trans hb.2⟩

theorem caller_below {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {a}
    (h : a ∈ callerTrace x c) : Below a.child c.disk ∧ Below a.after.disk c.disk := by
  unfold callerTrace at h
  cases ht : c.target x with
  | none => simp [ht] at h
  | some t => rw [ht] at h; exact trace_below _ h

/-- The steps before a survivor which contains `D` do not read the coins of `D`. -/
theorem trace_front (hs : Safe y D w u) (fuel : ℕ) : ∀ (z : PeelState (ST1.representative y.1)) (i : ℕ) (e),
    Located z.disk → (peelTrace (k := k) (y,w) fuel z)[i]? = some e → Below D e.after.disk →
    (peelTrace (k := k) (y,u) fuel z).take (i+1) = (peelTrace (k := k) (y,w) fuel z).take (i+1) := by
  induction fuel with
  | zero => intro z i e _ h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z i e hz h hD
    cases hn : nextPeel (k := k) (y,w) z with
    | none => simp [peelTrace, hn] at h
    | some a =>
      have ha := nextPeel_some hn
      have hDa : Below D a.after.disk := by
        simp only [peelTrace, hn] at h
        cases i with
        | zero => cases h; exact hD
        | succ i => exact hD.trans (trace_below fuel (List.mem_of_getElem? h)).2
      have hv : nextPeel (k := k) (y,u) z = some a := by
        rw [← hn]
        unfold nextPeel
        rw [P955.event_iff y hz ha fun t _ _ h3 => hs.coin t (hDa.miss h3)]
      simp only [peelTrace, hn, hv, List.take_succ_cons]
      cases i with
      | zero => simp
      | succ i => exact congrArg _ (ih a.after i e (event_located hz ha).2 (by simpa [peelTrace, hn] using h) hD)

theorem target_same (c : FanCaller (ST1.representative y.1))
    (h : ∀ j, targetSeed w c.poolKey j = targetSeed u c.poolKey j) :
    c.target (k := k) (y,w) = c.target (k := k) (y,u) := by
  have h1 : c.targetAt (k := k) (y,w) = c.targetAt (k := k) (y,u) := by
    funext j
    unfold FanCaller.targetAt
    simp only [h]
  let F : (ℕ → Option ℕ) → Option ℕ := fun g =>
    if h : ∃ j, ∃ t, g j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active then g (Nat.find h) else none
  exact congrArg F h1

/-- The same caller for the two tapes: inherited, with a slot of its pool outside of its disk, or
newly born from the same disk. -/
def Twin (y : ST1.Sample (ST4.size k)) (w u : Seeds) (c c' : FanCaller (ST1.representative y.1)) : Prop :=
  (c.fresh = false ∧ c' = c ∧ ∃ s ∈ c.poolKey.drop 2, Avoids c.disk s) ∨
    ∃ E b, c = freshCaller (k := k) (y,w) E b ∧ c' = freshCaller (k := k) (y,u) E b

variable {c c' : FanCaller (ST1.representative y.1)}

theorem Twin.disk (h : Twin y w u c c') : c'.disk = c.disk := by
  rcases h with ⟨-, rfl, -⟩ | ⟨E, b, rfl, rfl⟩ <;> rfl

theorem Twin.lost (h : Twin y w u c c') {E} (hE : Lost c.disk E) (hb : Below E c.disk) :
    ∃ s ∈ c.poolKey.drop 2, Avoids E s := by
  rcases h with ⟨-, -, s, hs, ha⟩ | ⟨E, b, rfl, -⟩
  · exact ⟨s, hs, hb.avoids ha⟩
  · obtain ⟨t, ht, ha⟩ := hE
    exact ⟨t, mem_key ht, ha⟩

theorem Twin.same (hs : Safe y D w u) (h : Twin y w u c c') (hp : ∃ s ∈ c.poolKey.drop 2, Avoids D s) :
    c' = c ∧ c.target (k := k) (y,w) = c.target (k := k) (y,u) := by
  obtain ⟨h1, h2⟩ := hs.pool _ hp
  refine ⟨?_, target_same c h2⟩
  rcases h with ⟨-, h, -⟩ | ⟨E, b, rfl, rfl⟩
  · exact h
  · change sourceSeed w E.key = sourceSeed u E.key at h1
    unfold freshCaller
    simp only [h1]

/-- A disk below a step: the pool of the caller has a slot outside of it. -/
theorem Twin.step (h : Twin y w u c c') {e} (he : e ∈ callerTrace (k := k) (y,w) c) :
    (∃ s ∈ c.poolKey.drop 2, Avoids e.child s) ∧ ∃ s ∈ c.poolKey.drop 2, Avoids e.after.disk s := by
  have h1 := caller_trace_lost (.inl rfl) he
  have h2 := caller_below he
  exact ⟨h.lost h1.1 h2.1, h.lost h1.2 h2.2⟩

theorem Twin.detached {e : PeelEvent (ST1.representative y.1)} (h : ∃ s ∈ c.poolKey.drop 2, Avoids e.child s) :
    Twin y w u (detachedCaller (k := k) (y,w) c e) (detachedCaller (k := k) (y,u) c e) := by
  unfold detachedCaller
  cases e.step with
  | face => exact .inr ⟨_, _, rfl, rfl⟩
  | bridge =>
    dsimp only
    split_ifs
    · exact .inr ⟨_, _, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, h⟩

/-- **The whole word is the same** if `D` lies in a detached disk. -/
theorem trace_kid (hs : Safe y D w u) (hc : Located c.disk)
    (ht : c.target (k := k) (y,w) = c.target (k := k) (y,u)) {e}
    (he : e ∈ callerTrace (k := k) (y,w) c) (hD : Below D e.child) :
    callerTrace (k := k) (y,u) c = callerTrace (k := k) (y,w) c := by
  unfold callerTrace at he ⊢
  rw [← ht]
  cases hh : c.target (k := k) (y,w) with
  | none => rfl
  | some t =>
    rw [hh] at he
    exact (P955.trace_transfer y _ hc fun t _ h => hs.coin t (hD.miss (h e he))).symm

theorem trace_after (hs : Safe y D w u) (hc : Located c.disk)
    (ht : c.target (k := k) (y,w) = c.target (k := k) (y,u)) {i : ℕ} {e}
    (he : (callerTrace (k := k) (y,w) c)[i]? = some e) (hD : Below D e.after.disk) :
    (callerTrace (k := k) (y,u) c).take (i+1) = (callerTrace (k := k) (y,w) c).take (i+1) := by
  unfold callerTrace at he ⊢
  rw [← ht]
  cases hh : c.target (k := k) (y,w) with
  | none => rfl
  | some t => rw [hh] at he; exact trace_front hs _ _ i e hc he hD

/-- A found disk lies inside of the disk of the caller. -/
theorem state_below {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}
    (hc : Located c.disk) (hi : Function.Injective c.disk.dart) {l : ℕ} {z} (h : P660.stateOf x c l = some z) :
    P1118.Fit z.disk ∧ Below z.disk c.disk := by
  unfold P660.stateOf at h
  split_ifs at h
  · cases h; exact ⟨⟨P1118.located_exact hc, hi⟩, subset_rfl⟩
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_getElem? he
    exact ⟨⟨P1118.located_exact (caller_trace_located hc hm).2, (P505.callerTrace_injective x c hm).2⟩,
      (caller_below hm).2⟩

theorem spot_below {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}
    (hc : Located c.disk) (hi : Function.Injective c.disk.dart) (s : Spot) {D} (h : spotAt x c s = some D) :
    P1118.Fit D ∧ Below D c.disk := by
  cases s with
  | whole => cases h; exact ⟨⟨P1118.located_exact hc, hi⟩, subset_rfl⟩
  | kid f =>
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_getElem? he
    exact ⟨⟨P1118.located_exact (caller_trace_located hc hm).1, (P505.callerTrace_injective x c hm).1⟩,
      (caller_below hm).1⟩
  | front f =>
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := state_below hc hi hz
    exact ⟨P1118.rerootAt_fit h1 _, (P1118.rerootAt_range z.disk _).subset.trans h2⟩

theorem found_below {x : FiniteSample k} (s : Spot) (fs : List Rule) :
    ∀ {c : FanCaller (ST1.representative x.1.1)}, Located c.disk → Function.Injective c.disk.dart →
      ∀ {D}, found x c fs s = some D → P1118.Fit D ∧ Below D c.disk := by
  induction fs with
  | nil => intro c hc hi D h; exact spot_below hc hi s h
  | cons f fs ih =>
    intro c hc hi D h
    unfold found walk at h
    obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, -, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    obtain ⟨e, he, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    have hm := List.mem_of_getElem? he
    obtain ⟨h1, h2⟩ := ih (c := detachedCaller x c e) (detached_located hc hm)
      (by rw [P505.detachedCaller_disk]; exact (P505.callerTrace_injective x c hm).1)
      (D := D) (by unfold found; rw [hc']; exact h)
    rw [P505.detachedCaller_disk] at h2
    exact ⟨h1, h2.trans (caller_below hm).1⟩

theorem spot_same (hs : Safe y D w u) (h : Twin y w u c c') (hc : Located c.disk)
    (hi : Function.Injective c.disk.dart) (s : Spot) (hl : s.Legal)
    (hD : spotAt (k := k) (y,w) c s = some D) : spotAt (k := k) (y,u) c' s = some D := by
  cases s with
  | whole => exact (congrArg some h.disk).trans hD
  | kid f =>
    obtain ⟨i, hf, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hD
    have hm := List.mem_of_getElem? he
    obtain ⟨rfl, ht⟩ := h.same hs (h.step hm).1
    have htr := trace_kid hs hc ht hm subset_rfl
    simp only [spotAt, callerSteps, htr]
    rw [show f ((callerTrace (k := k) (y,w) c').map (·.step)) = some i from hf, Option.bind_some, he]
    rfl
  | front f =>
    obtain ⟨l, hf, hD⟩ := Option.bind_eq_some_iff.1 hD
    split_ifs at hD with h0
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hD
    have hr : Below z.pointedDisk z.disk := (P1118.rerootAt_range z.disk _).subset
    obtain ⟨hle, hstop⟩ := hl _ _ hf
    rcases l with _ | l
    · have hfr : c.fresh = false := by simpa using h0
      have hp : ∃ s ∈ c.poolKey.drop 2, Avoids z.pointedDisk s := by
        rcases h with ⟨-, -, s, h1, h2⟩ | ⟨E, b, rfl, -⟩
        · exact ⟨s, h1, Below.avoids (hr.trans (state_below hc hi hz).2) h2⟩
        · cases hfr
      obtain ⟨rfl, ht⟩ := h.same hs hp
      have h1 : f (callerSteps (k := k) (y,u) c') = some 0 := hstop _ (Nat.zero_le _) rfl
      have h2 : P660.stateOf (k := k) (y,u) c' 0 = some z := by
        rw [← hz]
        simp only [P660.stateOf, ite_true, ht]
      simp only [spotAt]
      rw [h1, Option.bind_some, ite_eq_right h0, h2]
      rfl
    · have hz' := hz
      simp only [P660.stateOf, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
      have hm := List.mem_of_getElem? he
      obtain ⟨s, h1, h2⟩ := (h.step hm).2
      obtain ⟨rfl, ht⟩ := h.same hs ⟨s, h1, hr.avoids h2⟩
      have htr := trace_after hs hc ht he hr
      have hget : (callerTrace (k := k) (y,u) c')[l]? = some e := by
        rw [← he, ← List.getElem?_take_of_lt (Nat.lt_succ_self l), htr,
          List.getElem?_take_of_lt (Nat.lt_succ_self l)]
      have h3 : f (callerSteps (k := k) (y,u) c') = some (l+1) := by
        refine hstop _ ?_ ?_
        · have := (List.getElem?_eq_some_iff.mp hget).1
          simp only [callerSteps, List.length_map]
          exact this
        · simp only [callerSteps, ← List.map_take]
          exact congrArg _ htr
      have h4 : P660.stateOf (k := k) (y,u) c' (l+1) = some e.after := by
        simp only [P660.stateOf, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hget, Option.map_some]
      simp only [spotAt]
      rw [h3, Option.bind_some, ite_eq_right h0, h4]
      rfl

theorem found_same (hs : Safe y D w u) (s : Spot) (hl : s.Legal) (fs : List Rule) :
    ∀ {c c'}, Twin y w u c c' → Located c.disk → Function.Injective c.disk.dart →
      found (k := k) (y,w) c fs s = some D → found (k := k) (y,u) c' fs s = some D := by
  induction fs with
  | nil => intro c c' h hc hi hD; exact spot_same hs h hc hi s hl hD
  | cons f fs ih =>
    intro c c' h hc hi hD
    unfold found walk at hD
    obtain ⟨d, hd, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨i, hf, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hm := List.mem_of_getElem? he
    have hD' : found (k := k) (y,w) (detachedCaller (k := k) (y,w) c e) fs s = some D := by
      unfold found; rw [hd]; exact hD
    have h1 := detached_located (x := (y,w)) hc hm
    have h2 : Function.Injective (detachedCaller (k := k) (y,w) c e).disk.dart := by
      rw [P505.detachedCaller_disk]; exact (P505.callerTrace_injective (k := k) (y,w) c hm).1
    have hb := (found_below s fs h1 h2 hD').2
    rw [P505.detachedCaller_disk] at hb
    have hp := (h.step hm).1
    obtain ⟨t, h3, h4⟩ := id hp
    obtain ⟨rfl, ht⟩ := h.same hs ⟨t, h3, hb.avoids h4⟩
    have htr := trace_kid hs hc ht hm hb
    have := ih (Twin.detached (w := w) (u := u) hp) h1 h2 hD'
    unfold found walk
    simp only [callerSteps, htr]
    rw [show f ((callerTrace (k := k) (y,w) c').map (·.step)) = some i from hf, Option.bind_some, he,
      Option.bind_some]
    exact this

/-- **The numbers inside of the found disk are not read.** -/
theorem Gap4_of : CriticalFK.P1664.Gap4 := by
  intro x hx red fs s hl D hD
  obtain ⟨pair, hp, hD⟩ := Option.bind_eq_some_iff.1 hD
  have hg : Located (if red then pair.2 else pair.1) ∧
      Function.Injective (if red then pair.2 else pair.1).dart := by
    obtain ⟨i1, i2⟩ := P505.embeddedCut_injective _ hp
    cases red
    · have h : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by
        unfold mosaicCaller; rw [hp]; rfl
      exact ⟨(P1291.mosaic_good hx h).2, i1⟩
    · have h : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by
        unfold mosaicCaller; rw [hp]; rfl
      exact ⟨(P1291.mosaic_good hx h).2, i2⟩
  have hfit := (found_below _ _ (c := freshCaller x.2.1 (if red then pair.2 else pair.1) true)
    hg.1 hg.2 hD).1
  refine ⟨hfit, fun _ J _ u hu => Option.bind_eq_some_iff.2 ⟨pair, hp, ?_⟩⟩
  obtain ⟨k, ⟨y, w⟩, t⟩ := x
  exact found_same (safe_of hfit J hu) _ (hl _) _ (.inr ⟨_, _, rfl, rfl⟩) hg.1 hg.2 hD

end CriticalFK.P1716

#print axioms CriticalFK.P1716.Gap4_of
