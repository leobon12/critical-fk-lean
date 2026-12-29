import CriticalFK.P659Located
import CriticalFK.P1374Fair
import CriticalFK.P957
import CriticalFK.P1311Birth

/-! P964: finite pools. Along detached disks a label of an old rim which is a dart of the disk is a boundary slot of it; so
eligible labels are the labels of the rim on the boundary. The birth of a pool is the last fresh ancestor. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P964
open I01 S03 S08 S48 P490 P656

section clear
variable {k : ℕ} {x : FiniteSample k}

/-- The darts of the disk with a label in `rim` are boundary slots. -/
def Rimmed (rim : List ℕ) (D : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  ∀ a, sideNumber (D.dart a) ∈ rim → Slot D.filling.2 a

theorem rimmed_event (rim : List ℕ) (z : PeelState (ST1.representative x.1.1)) (a : PeelEvent (ST1.representative x.1.1))
    (hz : Rimmed rim z.disk) (ha : IsPeelEvent x z a) : Rimmed rim a.child ∧ Rimmed rim a.after.disk := by
  obtain ⟨⟨f, hf, he⟩, ⟨g, hg, hg'⟩⟩ := P659.event_sub ha
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_contra hn
    rw [he b] at hb
    exact (hf.next b hn).2 (hz _ hb)
  · by_contra hn
    rw [hg' b] at hb
    exact (hg.next b hn).2 (hz _ hb)

theorem slot_boundary {D : EmbeddedDisk (ST1.representative x.1.1)} {a} (h : Slot D.filling.2 a) :
    sideNumber (D.dart a) ∈ D.boundary := by
  obtain ⟨i, hi, h⟩ := h.lt
  exact (boundary_mem D).2 ⟨i, hi, a, h, rfl⟩

theorem boundary_slot {D : EmbeddedDisk (ST1.representative x.1.1)} {t : ℕ} (h : t ∈ D.boundary) :
    ∃ a, Slot D.filling.2 a ∧ sideNumber (D.dart a) = t := by
  obtain ⟨i, -, a, h1, h2⟩ := (boundary_mem D).1 h
  exact ⟨a, ⟨i, h1⟩, h2⟩

/-- What is kept along detached disks. -/
structure Clear (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Prop where
  inj : Function.Injective c.disk.dart
  el : ∀ t, t ∈ c.eligible ↔ t ∈ c.originalRim ∧ t ∈ c.disk.boundary
  rim : Rimmed (x := x) c.originalRim c.disk
  nodup : c.originalRim.Nodup
  shape : c.fresh = true ∧ (∃ D b, c = freshCaller x D b) ∨ c.fresh = false ∧ c.sourceIndex = 0

theorem clear_fresh {D : EmbeddedDisk (ST1.representative x.1.1)} (hD : Function.Injective D.dart) (b : Bool) :
    Clear x (freshCaller x D b) := by
  refine ⟨hD, fun t => ?_, fun a ha => ?_, List.nodup_rotate.mpr (boundary_nodup D hD), .inl ⟨rfl, D, b, rfl⟩⟩
  · simp [freshCaller]
  · have h1 : sideNumber (D.dart a) ∈ D.boundary := by simpa [freshCaller] using ha
    obtain ⟨a', h2, h3⟩ := boundary_slot h1
    rwa [hD (sideNumber_injective h3)] at h2

theorem clear_detached {c : FanCaller (ST1.representative x.1.1)} (hc : Clear x c) {e} (he : e ∈ callerTrace x c) :
    Clear x (detachedCaller x c e) := by
  have hi := (P505.callerTrace_injective x c he).1
  rcases P957.detached_shape x c e with ⟨pos, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact clear_fresh hi pos
  · have hr := (P1374.after_keep (Q := Rimmed (x := x) c.originalRim) (rimmed_event _) hc.rim he).1
    refine ⟨hi, fun t => ?_, hr, hc.nodup, .inr ⟨rfl, rfl⟩⟩
    simp only [List.mem_filter, decide_eq_true_eq, hc.el]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    -- the slot of the child is a dart of the parent
    obtain ⟨a, -, ha⟩ := boundary_slot h.2
    have hsub : ∀ z a, (range z.disk.dart ⊆ range c.disk.dart) → IsPeelEvent x z a →
        (range a.child.dart ⊆ range c.disk.dart) ∧ (range a.after.disk.dart ⊆ range c.disk.dart) := by
      intro z a hz ha
      obtain ⟨⟨f, -, he⟩, ⟨g, -, hg⟩⟩ := P659.event_sub ha
      refine ⟨?_, ?_⟩
      · rintro _ ⟨b, rfl⟩; rw [he b]; exact hz ⟨_, rfl⟩
      · rintro _ ⟨b, rfl⟩; rw [hg b]; exact hz ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := (P1374.after_keep (Q := fun D => range D.dart ⊆ range c.disk.dart) hsub subset_rfl he).1 ⟨a, rfl⟩
    have h2 : sideNumber (c.disk.dart b) = t := by rw [hb, ha]
    rw [← h2]
    exact slot_boundary (hc.rim b (h2 ▸ h.1))

theorem rim_of_target {c : FanCaller (ST1.representative x.1.1)} {j t : ℕ} (h : c.targetAt x j = some t) : t ∈ c.originalRim := by
  unfold FanCaller.targetAt at h
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_getElem? hi
end clear

variable {x : PalmSample}

/-- A child is detached from its parent. -/
theorem child_call {n : S12.Address} {s : ℕ} {c} (h : mosaicCaller x (P873.child n s) = some c) :
    ∃ d, mosaicCaller x n = some d ∧ ∃ e ∈ callerTrace x.2.1 d, c = detachedCaller x.2.1 d e := by
  rw [P873.mosaicCaller_child] at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [descendMosaicCaller, Bind.bind] at h
  obtain ⟨⟨f, κ, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨d, hd, e, List.mem_of_getElem? he, (Option.some.inj h).symm⟩

theorem root_call {n : S12.Address} (hn : n = [] ∨ n = [0]) {c} (h : mosaicCaller x n = some c) :
    ∃ D b, Function.Injective D.dart ∧ c = freshCaller x.2.1 D b := by
  rcases hn with rfl | rfl
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, _, (P505.embeddedCut_injective _ hp).1, (Option.some.inj h).symm⟩
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, _, (P505.embeddedCut_injective _ hp).2, (Option.some.inj h).symm⟩

/-- Induction over names. -/
theorem name_induction {C : S12.Address → Prop} (h0 : C []) (h1 : C [0]) (h2 : ∀ n s, C n → C (P873.child n s)) (n : S12.Address) : C n := by
  induction hl : n.length using Nat.strong_induction_on generalizing n with
  | _ l ih =>
    rcases P1311.address_cases n with rfl | rfl | ⟨m, s, rfl⟩
    · exact h0
    · exact h1
    · exact h2 m s (ih m.length (by rw [← hl, (P1311.child_take m s).1]; omega) m rfl)

theorem clear_mosaic (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c → Clear x.2.1 c := by
  induction n using name_induction with
  | h0 => intro c h; obtain ⟨D, b, hD, rfl⟩ := root_call (.inl rfl) h; exact clear_fresh hD b
  | h1 => intro c h; obtain ⟨D, b, hD, rfl⟩ := root_call (.inr rfl) h; exact clear_fresh hD b
  | h2 n s ih =>
    intro c h
    obtain ⟨d, hd, e, he, rfl⟩ := child_call h
    exact clear_detached (ih hd) he

/-- `J` is the length of the last fresh name in front of `n`. -/
structure LastFresh (x : PalmSample) (n : S12.Address) (J : ℕ) : Prop where
  le : J ≤ n.length
  fresh : (mosaicCaller x (n.take J)).map (·.fresh) = some true
  old : ∀ i, J < i → i ≤ n.length → (mosaicCaller x (n.take i)).map (·.fresh) = some false

theorem LastFresh.unique {y : PalmSample} {n : S12.Address} {J J' : ℕ} (h : LastFresh x n J) (h' : LastFresh y n J')
    (hs : ∀ i ≤ n.length, (mosaicCaller x (n.take i)).map (·.fresh) = (mosaicCaller y (n.take i)).map (·.fresh)) : J = J' := by
  rcases lt_trichotomy J J' with hl | hl | hl
  · have := h.old J' hl h'.le
    rw [hs _ h'.le, h'.fresh] at this; simp at this
  · exact hl
  · have := h'.old J hl h.le
    rw [← hs _ h.le, h.fresh] at this; simp at this

/-- A caller keeps the pool of its last fresh ancestor. -/
theorem last_fresh (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c → ∃ J b, LastFresh x n J ∧ mosaicCaller x (n.take J) = some b ∧
    b.poolKey = b.disk.key ∧ c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim := by
  have fresh : ∀ {n : S12.Address} {D b}, mosaicCaller x n = some (freshCaller x.2.1 D b) → ∃ J d, LastFresh x n J ∧
      mosaicCaller x (n.take J) = some d ∧ d.poolKey = d.disk.key ∧ (freshCaller x.2.1 D b).poolKey = d.poolKey ∧
      (freshCaller x.2.1 D b).originalRim = d.originalRim := by
    intro n D b h
    exact ⟨n.length, _, ⟨le_rfl, by rw [List.take_length, h]; rfl, fun i h1 h2 => by omega⟩, by rw [List.take_length, h], rfl, rfl, rfl⟩
  induction n using name_induction with
  | h0 => intro c h; obtain ⟨D, b, -, rfl⟩ := root_call (.inl rfl) h; exact fresh h
  | h1 => intro c h; obtain ⟨D, b, -, rfl⟩ := root_call (.inr rfl) h; exact fresh h
  | h2 n s ih =>
    intro c h
    obtain ⟨d, hd, e, he, rfl⟩ := child_call h
    rcases P957.detached_shape x.2.1 d e with ⟨pos, h'⟩ | ⟨-, h'⟩
    · rw [h'] at h ⊢; exact fresh h
    · obtain ⟨J, b, h1, h2, h3, h4, h5⟩ := ih hd
      obtain ⟨q1, q2⟩ := P1311.child_take n s
      have ht : ∀ i ≤ n.length, (P873.child n s).take i = n.take i := fun i hi => by
        rw [← q2, List.take_take, min_eq_left hi, q2]
      refine ⟨J, b, ⟨by rw [q1]; exact h1.le.trans (Nat.le_succ _), by rw [ht _ h1.le]; exact h1.fresh, fun i h6 h7 => ?_⟩,
        by rw [ht _ h1.le]; exact h2, h3, ?_, ?_⟩
      · rcases Nat.lt_or_ge n.length i with h8 | h8
        · have : i = (P873.child n s).length := by omega
          rw [this, List.take_length, h, h']; rfl
        · rw [ht _ h8]; exact h1.old i h6 h8
      · rw [h']; exact h4
      · rw [h']; exact h5

theorem take_some (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c → ∀ i, ∃ d, mosaicCaller x (n.take i) = some d := by
  have root : ∀ {n : S12.Address} {c}, mosaicCaller x n = some c → ∃ d, mosaicCaller x [] = some d := by
    intro n c h
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨pair, hp, rfl⟩⟩
  induction n using name_induction with
  | h0 => intro c h i; exact ⟨c, by simpa using h⟩
  | h1 =>
    intro c h i
    rcases i with - | i
    · exact root h
    · exact ⟨c, by simpa using h⟩
  | h2 n s ih =>
    intro c h i
    obtain ⟨q1, q2⟩ := P1311.child_take n s
    rcases Nat.lt_or_ge n.length i with h8 | h8
    · exact ⟨c, by rw [List.take_of_length_le (by omega)]; exact h⟩
    · obtain ⟨d, hd, -⟩ := child_call h
      have : (P873.child n s).take i = n.take i := by rw [← q2, List.take_take, min_eq_left h8, q2]
      rw [this]; exact ih hd i

/-- **The birth of the pool**, if different ancestors have different disks. -/
theorem poolBirth_eq {n : S12.Address} {c} (h : mosaicCaller x n = some c)
    (hu : ∀ i ≤ n.length, ∀ j ≤ n.length, ∀ c d, mosaicCaller x (n.take i) = some c → mosaicCaller x (n.take j) = some d →
      c.disk.key = d.disk.key → n.take i = n.take j) {J : ℕ} (hJ : LastFresh x n J) : poolBirth x n = n.take J := by
  obtain ⟨J', b, h1, h2, h3, h4, -⟩ := last_fresh n h
  obtain rfl := h1.unique hJ fun _ _ => rfl
  unfold poolBirth
  simp only [h]
  have hf : (List.range (n.length + 1)).find? (fun j =>
      decide (((mosaicCaller x (n.take j)).map (fun d => d.poolKey = c.poolKey)).getD (false = true))) = some J' := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [h2, h4], by simpa using Nat.lt_succ_of_le h1.le, fun i hi => ?_⟩
    obtain ⟨d, hd⟩ := take_some n h i
    simp only [hd, Option.map_some, Option.getD_some, Bool.not_eq_true', decide_eq_false_iff_not]
    intro hk
    obtain ⟨I, b', k1, k2, k3, k4, -⟩ := last_fresh _ hd
    have hi' : i ≤ n.length := hi.le.trans h1.le
    have hI : I ≤ i := k1.le.trans (by simp)
    rw [List.take_take, min_eq_left hI] at k2
    have hkey : b'.disk.key = b.disk.key := by rw [← k3, ← k4, hk, h4, h3]
    have := congrArg List.length (hu I (hI.trans hi') J' h1.le _ _ k2 h2 hkey)
    simp only [List.length_take] at this
    have := h1.le
    omega
  change n.take (((List.range (n.length + 1)).find? _).getD n.length) = _
  rw [hf]; rfl

end CriticalFK.P964
#print axioms CriticalFK.P964.poolBirth_eq
