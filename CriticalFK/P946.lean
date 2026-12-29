import CriticalFK.P558Plan
import CriticalFK.P800Readout
import CriticalFK.P843Birth

/-! P946: the seeds of a birth key are not read before the birth. If a caller found
at an address is a new disk with key K, then no caller above it has the pool K: every
peeled disk has lost a boundary slot of all disks above it (P843Birth). The order of
the siblings reads perimeters only, so changing the seeds of K changes nothing. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P946
open I01

/-- Two tapes with the same signs and the same seeds of all birth keys except K. -/
def Agree (K : List ℕ) (u v : Seeds) : Prop :=
  (∀ q, u (0,q) = v (0,q)) ∧
    ∀ l, l ≠ K → ∀ j, u (1,l,j) = v (1,l,j) ∧ u (2,l,j) = v (2,l,j)

theorem Agree.symm {K : List ℕ} {u v : Seeds} (h : Agree K u v) : Agree K v u :=
  ⟨fun q => (h.1 q).symm, fun l hl j => ⟨(h.2 l hl j).1.symm, (h.2 l hl j).2.symm⟩⟩

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {K : List ℕ}

/-- The same caller, or two copies of the disk K which may differ in source and list. -/
def Rel (K : List ℕ) (c d : FanCaller (ST1.representative y.1)) : Prop :=
  c = d ∨ (c.disk.key = K ∧ c.disk = d.disk ∧ c.fresh = d.fresh)

theorem target_congr (h : Agree K u v) (c : FanCaller (ST1.representative y.1))
    (hc : c.poolKey ≠ K) : c.target (k := k) (y,u) = c.target (k := k) (y,v) := by
  have ht : c.targetAt (k := k) (y,u) = c.targetAt (k := k) (y,v) := by
    funext j
    simp only [FanCaller.targetAt, targetSeed, (h.2 _ hc j).2]
  unfold FanCaller.target
  rw [ht]

theorem trace_congr (h : Agree K u v) (c : FanCaller (ST1.representative y.1))
    (hc : c.poolKey ≠ K) : callerTrace (k := k) (y,u) c = callerTrace (k := k) (y,v) c := by
  unfold callerTrace
  rw [target_congr h c hc]
  cases c.target (k := k) (y,v) with
  | none => rfl
  | some t =>
    exact P800.peelTrace_congr y u v
      (fun t => by simp only [physicalDirection, loopSign, h.1]) _ _

theorem terminal_congr (h : Agree K u v) (c : FanCaller (ST1.representative y.1))
    (hc : c.poolKey ≠ K) :
    terminalCaller (k := k) (y,u) c = terminalCaller (k := k) (y,v) c := by
  unfold terminalCaller
  rw [target_congr h c hc, trace_congr h c hc]

theorem fresh_rel (h : Agree K u v) (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) :
    Rel K (freshCaller (k := k) (y,u) D b) (freshCaller (k := k) (y,v) D b) := by
  by_cases hD : D.key = K
  · exact .inr ⟨hD, rfl, rfl⟩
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

/-- The children of one caller, read from the two tapes, stand in the same order. -/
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

/-- A child which is a new disk comes from the trace; its pool is its own key. A child
which is not new keeps the pool. -/
theorem child_shape {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)}
    (hd : d ∈ callerChildren x c) :
    (d.fresh = true ∧ (∃ a ∈ callerTrace x c, d.disk = a.child) ∧ d.poolKey = d.disk.key) ∨
    (d.fresh = false ∧ d.poolKey = c.poolKey) := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map,
    Option.mem_toList] at hd
  rcases hd with ⟨a, ha, rfl⟩ | hd
  · unfold detachedCaller
    cases a.step with
    | face => exact .inl ⟨rfl, ⟨a, ha, rfl⟩, rfl⟩
    | bridge =>
      dsimp only
      split_ifs
      · exact .inl ⟨rfl, ⟨a, ha, rfl⟩, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
  · unfold terminalCaller at hd
    cases ht : c.target x with
    | none => simp [ht] at hd
    | some t =>
      simp only [ht, bind, Option.bind] at hd
      split_ifs at hd
      cases hd
      exact .inr ⟨rfl, rfl⟩

/-- A new disk strictly below D has lost a boundary slot of D. -/
theorem fresh_lost {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)}
    (a : List ℕ) (i : ℕ) (c : FanCaller (ST1.representative x.1.1)) {e}
    (hc : c.disk = D ∨ P843.Lost D c.disk) (he : descendCaller x c (i :: a) = some e)
    (hf : e.fresh = true) : P843.Lost D e.disk := by
  induction a generalizing i c with
  | nil =>
    simp only [descendCaller, Option.bind_eq_some_iff] at he
    obtain ⟨d, hd, he⟩ := he
    cases he
    rcases child_shape (List.mem_of_getElem? hd) with ⟨_, ⟨a, ha, h⟩, _⟩ | ⟨h, _⟩
    · rw [h]; exact (P843.caller_trace_lost hc ha).1
    · rw [h] at hf; cases hf
  | cons j a ih =>
    rw [descendCaller, Option.bind_eq_some_iff] at he
    obtain ⟨d, hd, he⟩ := he
    exact ih j d (P843.child_lost hc (List.mem_of_getElem? hd)) he

/-- A birth with key K at an address is seen on both tapes. -/
theorem descend_rel (h : Agree K u v) (a : List ℕ)
    (c c' : FanCaller (ST1.representative y.1)) (hc : c.poolKey = K → c.disk.key = K)
    (hr : Rel K c c') {e} (he : descendCaller (k := k) (y,u) c a = some e)
    (hf : e.fresh = true) (hK : e.disk.key = K) :
    ∃ e', descendCaller (k := k) (y,v) c' a = some e' ∧ e'.fresh = true ∧ e'.disk = e.disk := by
  induction a generalizing c c' with
  | nil =>
    cases he
    refine ⟨c', rfl, ?_⟩
    rcases hr with rfl | ⟨_, h1, h2⟩
    · exact ⟨hf, rfl⟩
    · exact ⟨h2 ▸ hf, h1.symm⟩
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
      obtain ⟨e', he', hh⟩ := ih d d' hi hdr he
      refine ⟨e', ?_, hh⟩
      simp only [descendCaller, hd', Option.bind_some]
      exact he'

theorem finite_rel (h : Agree K u v) (t : ST1.Flag (ST4.size k)) (a : S12.Address)
    {e : FanCaller (ST1.representative y.1)}
    (he : finiteCaller ⟨k,(y,u),t⟩ a = some e) (hf : e.fresh = true) (hK : e.disk.key = K) :
    ∃ e' : FanCaller (ST1.representative y.1), finiteCaller ⟨k,(y,v),t⟩ a = some e' ∧
      e'.fresh = true ∧ e'.disk = e.disk := by
  have hm : markedLoop ⟨k,(y,u),t⟩ = markedLoop ⟨k,(y,v),t⟩ := rfl
  unfold finiteCaller at he ⊢
  obtain ⟨pair, hp, he⟩ := Option.bind_eq_some_iff.mp he
  have go : ∀ (D : EmbeddedDisk (ST1.representative y.1)) (b : List ℕ),
      descendCaller (k := k) (y,u) (freshCaller (k := k) (y,u) D true) b = some e →
      ∃ e', descendCaller (k := k) (y,v) (freshCaller (k := k) (y,v) D true) b = some e' ∧
        e'.fresh = true ∧ e'.disk = e.disk := fun D b hb =>
    descend_rel h b _ _ (fun hh => hh) (fresh_rel h D true) hb hf hK
  rcases a with _ | ⟨_ | i, tail⟩
  · obtain ⟨e', h1, h2⟩ := go pair.1 [] he
    exact ⟨e', Option.bind_eq_some_iff.mpr ⟨pair, hp, h1⟩, h2⟩
  · obtain ⟨e', h1, h2⟩ := go pair.2 tail he
    exact ⟨e', Option.bind_eq_some_iff.mpr ⟨pair, hp, h1⟩, h2⟩
  · obtain ⟨e', h1, h2⟩ := go pair.1 (i :: tail) he
    exact ⟨e', Option.bind_eq_some_iff.mpr ⟨pair, hp, h1⟩, h2⟩

/-- One direction for any two tapes which differ only in the seeds of the key number q. -/
theorem birth_mono (n q : ℕ) (t : ST1.Flag (ST4.size k))
    (h : Agree ((Encodable.decode (α := List ℕ) q).getD []) u v)
    (hx : freshAt n ⟨k,(y,u),t⟩ ∧ birthKeyAt n ⟨k,(y,u),t⟩ = q) :
    freshAt n ⟨k,(y,v),t⟩ ∧ birthKeyAt n ⟨k,(y,v),t⟩ = q := by
  obtain ⟨⟨c, hc, hf, hp⟩, hq⟩ := hx
  have hkey : Encodable.encode c.disk.key = q := by
    simpa only [birthKeyAt, hc, Option.map_some, Option.getD_some] using hq
  have hK : c.disk.key = (Encodable.decode (α := List ℕ) q).getD [] := by
    rw [← hkey, Encodable.encodek]; rfl
  obtain ⟨d, hd, hdf, hdd⟩ := finite_rel h t (addressAt n) hc hf hK
  refine ⟨⟨d, hd, hdf, by rw [hdd]; exact hp⟩, ?_⟩
  unfold birthKeyAt
  rw [hd]
  change Encodable.encode d.disk.key = q
  rw [hdd]; exact hkey

theorem erase_agree (K : List ℕ) (u : Seeds) :
    Agree K (fun q => if (q.1 = 1 ∨ q.1 = 2) ∧ q.2.1 = K then 0 else u q) u := by
  refine ⟨fun q => by simp, fun l hl j => by simp [hl]⟩

theorem Gap5_of : P558.Gap5 := by
  rintro n q ⟨k, ⟨y, u⟩, t⟩
  exact ⟨birth_mono n q t (erase_agree _ u), birth_mono n q t (erase_agree _ u).symm⟩

end CriticalFK.P946

#print axioms CriticalFK.P946.Gap5_of
