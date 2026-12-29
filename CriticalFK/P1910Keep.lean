import CriticalFK.P946
import CriticalFK.P1821Keys

/-! P1910: the past of a birth does not read the seeds of its key. If a new disk with key K and a boundary stands at the address `a`, then all
callers at the proper prefixes of `a` stay the same when the seeds of K change, and so do their nodes; the new disk keeps its colour, its boundary
and its sign (after `P946.finite_rel`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1910
open I01
open P946 (Agree target_congr trace_congr terminal_congr child_shape fresh_lost)

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {K : List ℕ}

/-- The same caller, or two copies of the disk K with the same sign. -/
def Rel (K : List ℕ) (c d : FanCaller (ST1.representative y.1)) : Prop :=
  c = d ∨ (c.disk.key = K ∧ c.disk = d.disk ∧ c.fresh = d.fresh ∧ c.positive = d.positive)

theorem fresh_rel (h : Agree K u v) (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    Rel K (freshCaller (k := k) (y,u) D b) (freshCaller (k := k) (y,v) D b) := by
  by_cases hD : D.key = K
  · exact .inr ⟨hD, rfl, rfl, rfl⟩
  · left
    simp only [freshCaller, sourceSeed, (h.2 _ hD 0).1]

theorem detached_rel (h : Agree K u v) (c : FanCaller (ST1.representative y.1))
    (a : PeelEvent (ST1.representative y.1)) :
    Rel K (detachedCaller (k := k) (y,u) c a) (detachedCaller (k := k) (y,v) c a) := by
  unfold detachedCaller
  cases a.step with
  | face => exact fresh_rel h _ _
  | bridge =>
    dsimp only
    split_ifs
    · exact fresh_rel h _ _
    · exact .inl rfl

theorem children_rel (h : Agree K u v) (c : FanCaller (ST1.representative y.1))
    (hc : c.poolKey ≠ K) (i : ℕ) {d} (hd : (callerChildren (k := k) (y,u) c)[i]? = some d) :
    ∃ d', (callerChildren (k := k) (y,v) c)[i]? = some d' ∧ Rel K d d' := by
  let r : FanCaller (ST1.representative y.1) → FanCaller (ST1.representative y.1) → Bool :=
    fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1)
  let L := (callerTrace (k := k) (y,v) c).map
      (fun a => (detachedCaller (k := k) (y,u) c a, detachedCaller (k := k) (y,v) c a)) ++
    (terminalCaller (k := k) (y,v) c).toList.map (fun d => (d,d))
  have hL : ∀ p ∈ L, Rel K p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact detached_rel h c a
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact .inl rfl
  have hdisk : ∀ p ∈ L, p.1.disk = p.2.disk := fun p hp => by
    rcases hL p hp with h | h
    · rw [h]
    · exact h.2.1
  have h1 : callerChildren (k := k) (y,u) c =
      (L.mergeSort (fun a b => r a.1 b.1)).map Prod.fst := by
    rw [List.map_mergeSort (s := r) (fun a _ b _ => rfl)]
    unfold callerChildren
    rw [trace_congr h c hc, terminal_congr h c hc]
    simp only [L, List.map_append, List.map_map, Function.comp_def, List.map_id']
    rfl
  have h2 : callerChildren (k := k) (y,v) c =
      (L.mergeSort (fun a b => r a.1 b.1)).map Prod.snd := by
    rw [List.map_mergeSort (s := r) (fun a ha b hb => by
      simp only [r, hdisk a ha, hdisk b hb])]
    unfold callerChildren
    simp only [L, List.map_append, List.map_map, Function.comp_def, List.map_id']
    rfl
  rw [h1, List.getElem?_map, Option.map_eq_some_iff] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  refine ⟨p.2, by rw [h2, List.getElem?_map, hp]; rfl, hL p ?_⟩
  exact List.mem_mergeSort.mp (List.mem_of_getElem? hp)

/-- One caller on both tapes which reads no seed of K. -/
def Same (K : List ℕ) (o o' : Option (FanCaller (ST1.representative y.1))) : Prop :=
  ∃ f, o = some f ∧ o' = some f ∧ f.poolKey ≠ K ∧ f.disk.key ≠ K

theorem descend_rel (h : Agree K u v) (a : List ℕ)
    (c c' : FanCaller (ST1.representative y.1)) (hc : c.poolKey = K → c.disk.key = K)
    (hr : Rel K c c') {e} (he : descendCaller (k := k) (y,u) c a = some e)
    (hf : e.fresh = true) (hK : e.disk.key = K) :
    (∃ e', descendCaller (k := k) (y,v) c' a = some e' ∧ e'.fresh = true ∧ e'.disk = e.disk ∧ e'.positive = e.positive) ∧
      ∀ j < a.length, Same K (descendCaller (k := k) (y,u) c (a.take j)) (descendCaller (k := k) (y,v) c' (a.take j)) := by
  induction a generalizing c c' with
  | nil =>
    cases he
    refine ⟨⟨c', rfl, ?_⟩, fun j hj => absurd hj (by simp)⟩
    rcases hr with rfl | ⟨_, h1, h2, h3⟩
    · exact ⟨hf, rfl, rfl⟩
    · exact ⟨h2 ▸ hf, h1.symm, h3.symm⟩
  | cons i a ih =>
    by_cases hk : c.disk.key = K
    · exact absurd (hK.trans hk.symm)
        (fresh_lost (x := (y,u)) (D := c.disk) a i c (.inl rfl) he hf).key_ne
    · have hp : c.poolKey ≠ K := fun hp => hk (hc hp)
      obtain rfl : c = c' := hr.resolve_right fun hr => hk hr.1
      simp only [descendCaller, Option.bind_eq_some_iff] at he
      obtain ⟨d, hd, he⟩ := he
      obtain ⟨d', hd', hdr⟩ := children_rel h c hp i hd
      have hi : d.poolKey = K → d.disk.key = K := by
        rcases child_shape (x := (y,u)) (List.mem_of_getElem? hd) with ⟨_, _, h⟩ | ⟨_, h⟩
        · exact fun hh => h ▸ hh
        · exact fun hh => absurd (h.symm.trans hh) hp
      obtain ⟨⟨e', he', hh⟩, hs⟩ := ih d d' hi hdr he
      refine ⟨⟨e', ?_, hh⟩, fun j hj => ?_⟩
      · simp only [descendCaller, hd', Option.bind_some]
        exact he'
      · cases j with
        | zero => exact ⟨c, rfl, rfl, hp, hk⟩
        | succ j =>
          simp only [List.take_succ_cons, descendCaller, hd, hd', Option.bind_some]
          exact hs j (by simpa using hj)

/-- **A birth with key K and a boundary**: the callers above it are the same on both tapes, and it keeps disk and sign. -/
theorem finite_rel (h : Agree K u v) (t : ST1.Flag (ST4.size k)) (a : S12.Address)
    {e : FanCaller (ST1.representative y.1)}
    (he : finiteCaller ⟨k,(y,u),t⟩ a = some e) (hf : e.fresh = true) (h0 : 0 < e.disk.filling.1) (hK : e.disk.key = K) :
    (∃ e' : FanCaller (ST1.representative y.1), finiteCaller ⟨k,(y,v),t⟩ a = some e' ∧
      e'.fresh = true ∧ e'.disk = e.disk ∧ e'.positive = e.positive) ∧
      ∀ j < a.length, Same (y := y) K (finiteCaller ⟨k,(y,u),t⟩ (a.take j)) (finiteCaller ⟨k,(y,v),t⟩ (a.take j)) := by
  cases hp : embeddedCut (markedLoop ⟨k,(y,u),t⟩) with
  | none => unfold finiteCaller at he; rw [hp] at he; cases he
  | some pair =>
    have hp' : embeddedCut (markedLoop ⟨k,(y,v),t⟩) = some pair := hp
    have e0 : ∀ w : Seeds, embeddedCut (markedLoop ⟨k,(y,w),t⟩) = some pair → finiteCaller ⟨k,(y,w),t⟩ [] = some (freshCaller (k := k) (y,w) pair.1 true) :=
      fun w hw => by unfold finiteCaller; rw [hw]; rfl
    have e1 : ∀ w : Seeds, embeddedCut (markedLoop ⟨k,(y,w),t⟩) = some pair → ∀ l, finiteCaller ⟨k,(y,w),t⟩ (0 :: l) =
        descendCaller (k := k) (y,w) (freshCaller (k := k) (y,w) pair.2 true) l := fun w hw l => by unfold finiteCaller; rw [hw]; rfl
    have e2 : ∀ w : Seeds, embeddedCut (markedLoop ⟨k,(y,w),t⟩) = some pair → ∀ i l, finiteCaller ⟨k,(y,w),t⟩ ((i + 1) :: l) =
        descendCaller (k := k) (y,w) (freshCaller (k := k) (y,w) pair.1 true) (i :: l) := fun w hw i l => by unfold finiteCaller; rw [hw]; rfl
    have go := fun (D : EmbeddedDisk (ST1.representative y.1)) (b : List ℕ) hb =>
      descend_rel h b (e := e) _ _ (fun hh => hh) (fresh_rel h D true) hb hf hK
    rcases a with _ | ⟨_ | i, tail⟩
    · refine ⟨?_, fun j hj => absurd hj (by simp)⟩
      rw [e0 _ hp] at he
      rw [e0 _ hp']
      exact (go pair.1 [] he).1
    · rw [e1 _ hp] at he
      obtain ⟨q1, q2⟩ := go pair.2 tail he
      refine ⟨by rw [e1 _ hp']; exact q1, fun j hj => ?_⟩
      cases j with
      | zero =>
        have hne : pair.1.key ≠ K := by
          rw [← hK]
          exact (P874.key_ne_of_disjoint h0 (Disjoint.mono (P913.descend_subset tail he) subset_rfl
            (P874.central_split ⟨k,(y,u),t⟩ hp).1.symm)).symm
        rw [List.take_zero, e0 _ hp, e0 _ hp']
        refine ⟨_, rfl, congrArg some ?_, hne, hne⟩
        exact ((fresh_rel h pair.1 true).resolve_right fun hr => hne hr.1).symm
      | succ j =>
        rw [List.take_succ_cons, e1 _ hp, e1 _ hp']
        exact q2 j (by simpa using hj)
    · rw [e2 _ hp] at he
      obtain ⟨q1, q2⟩ := go pair.1 (i :: tail) he
      refine ⟨by rw [e2 _ hp']; exact q1, fun j hj => ?_⟩
      have q3 := q2 j (by simpa using hj)
      cases j with
      | zero => rw [List.take_zero, e0 _ hp, e0 _ hp']; exact q3
      | succ j => rw [List.take_succ_cons, e2 _ hp, e2 _ hp']; exact q3

/-- The node of a caller which reads no seed of K. -/
theorem node_same (h : Agree K u v) {f : FanCaller (ST1.representative y.1)} (h1 : f.poolKey ≠ K) (h2 : f.disk.key ≠ K) (b : ℕ) (P unit : ℝ) :
    callerNode (k := k) (y,u) f b P unit = callerNode (k := k) (y,v) f b P unit := by
  have t1 : f.targetAt (k := k) (y,u) = f.targetAt (k := k) (y,v) := by
    funext j
    simp only [FanCaller.targetAt, targetSeed, (h.2 _ h1 j).2]
  have t2 := target_congr (k := k) h f h1
  have t3 := trace_congr (k := k) h f h1
  have t4 : callerDirection (k := k) (y,u) f = callerDirection (k := k) (y,v) f := by
    simp only [callerDirection, physicalDirection, loopSign, h.1]
  have t5 : callerPath (k := k) (y,u) f P = callerPath (k := k) (y,v) f P := by
    unfold callerPath; rw [t2, t3]
  have t6 : sourceSeed u f.disk.key = sourceSeed v f.disk.key := (h.2 _ h2 0).1
  unfold callerNode
  rw [t1, t3, t4, t5]
  simp only [t6]

/-- Positive callers are new disks. -/
theorem descend_positive {x : FiniteSample k} (a : List ℕ) : ∀ {c d : FanCaller (ST1.representative x.1.1)}, (c.positive = true → c.fresh = true) →
    descendCaller x c a = some d → d.positive = true → d.fresh = true := by
  induction a with
  | nil => intro c d hc h; cases h; exact hc
  | cons i a ih =>
    intro c d hc h
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine ih (fun hp => ?_) h2
    have hd := List.mem_of_getElem? h1
    simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hd
    rcases hd with ⟨a, ha, rfl⟩ | hd
    · unfold detachedCaller at hp ⊢
      cases hs : a.step with
      | face => rfl
      | bridge =>
        rw [hs] at hp
        dsimp only at hp ⊢
        split_ifs at hp ⊢ with h3
        · rfl
    · unfold terminalCaller at hd
      cases ht : c.target x with
      | none => simp [ht] at hd
      | some t =>
        simp only [ht, bind, Option.bind] at hd
        split_ifs at hd
        cases hd
        cases hp

theorem finite_positive {x : PalmSample} {a : S12.Address} {d} (h : finiteCaller x a = some d) (hp : d.positive = true) : d.fresh = true := by
  unfold finiteCaller at h
  obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases a with _ | ⟨_ | i, a⟩
  · cases h; rfl
  · exact descend_positive a (fun _ => rfl) h hp
  · exact descend_positive (i :: a) (fun _ => rfl) h hp

theorem finite_root {x : PalmSample} {d} (h : finiteCaller x [] = some d) : d.positive = true := by
  unfold finiteCaller at h
  obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; rfl

end CriticalFK.P1910
