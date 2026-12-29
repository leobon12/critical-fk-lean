import CriticalFK.P1980Views
import CriticalFK.P1980Box

/-! P1980: the names of the seeds of a disk, a birth with prescribed source and list, and the target of a caller. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595 P1893

section keys
variable {n : ℕ+} {M : ST1.Decorated n}

/-- Source and list of the disk with the key K. -/
def hk (K : List ℕ) : Set SeedKey := {q | (q.1 = 1 ∨ q.1 = 2) ∧ q.2.1 = K}
/-- All names which belong to disks and loops inside of S. -/
def own (S : Set (TutteSide M)) : Set SeedKey :=
  lk S ∪ {q | ∃ D : EmbeddedDisk M, 0 < D.filling.1 ∧ range D.dart ⊆ S ∧ q ∈ hk D.key}

theorem lk_hk {S : Set (TutteSide M)} {K : List ℕ} : Disjoint (lk S) (hk K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, -, rfl⟩ ⟨h, -⟩
  rcases h with h | h <;> cases h

theorem own_mono {S S' : Set (TutteSide M)} (h : S ⊆ S') : own S ⊆ own S' :=
  union_subset_union (lk_mono h) fun _ ⟨D, h1, h2, h3⟩ => ⟨D, h1, h2.trans h, h3⟩

/-- Disks with disjoint darts have different keys. -/
theorem key_far {D D' : EmbeddedDisk M} (h : 0 < D.filling.1) (hd : Disjoint (range D.dart) (range D'.dart)) : D'.key ≠ D.key :=
  P843.Lost.key_ne ⟨_, List.mem_of_getElem? (boundary_get D h), fun v hv =>
    Set.disjoint_left.1 hd ⟨_, rfl⟩ ⟨v, sideNumber_injective hv⟩⟩

theorem own_disj {S S' : Set (TutteSide M)} (hS : Whole S) (h : Disjoint S S') : Disjoint (own S) (own S') := by
  rw [own, own, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨lk_disj hS h, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro q h1 ⟨D, -, -, h2⟩; exact Set.disjoint_left.1 lk_hk h1 h2
  · rw [Set.disjoint_left]; rintro q ⟨D, -, -, h2⟩ h1; exact Set.disjoint_left.1 lk_hk h1 h2
  · rw [Set.disjoint_left]
    rintro q ⟨D, h1, h2, -, h3⟩ ⟨D', -, h2', -, h3'⟩
    exact key_far h1 (Set.disjoint_of_subset h2 h2' h) (h3'.symm.trans h3)

/-- The names inside of a part which misses a boundary dart of R are not those of R. -/
theorem own_hk {R : EmbeddedDisk M} {S : Set (TutteSide M)} {t : ℕ} (ht : t ∈ R.boundary) (hS : ∀ s ∈ S, sideNumber s ≠ t) :
    Disjoint (own S) (hk R.key) := by
  rw [own, Set.disjoint_union_left]
  refine ⟨lk_hk, ?_⟩
  rw [Set.disjoint_left]
  rintro q ⟨D, -, h2, -, h3⟩ ⟨-, h4⟩
  exact P843.Lost.key_ne ⟨t, ht, fun a => hS _ (h2 ⟨a, rfl⟩)⟩ (h3.symm.trans h4)
end keys

variable (c : FiniteChartCode) (B : Blueprint) (W : Views)
variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

/-- The caller d is as prescribed for the address a, before its first step. -/
structure Ready (u : Seeds) (d : FanCaller (ST1.representative y.1)) (a : S12.Address) : Prop where
  valid : CallerValid (x := (y,u)) d
  inside : d.sourceIndex < d.disk.boundary.length
  source : d.sourceIndex = (B.sheet a).source
  fresh : d.fresh = true ↔ W.birth a = a
  view : d.disk.boundary.map (lab d) = W.view a
  nodup : d.originalRim.Nodup
  old : ∀ t ∈ d.eligible, t ∈ d.originalRim
  list : ∀ j v : ℕ, (B.sheet (W.birth a)).list[j]? = some v → ∃ t, d.targetAt (k:=k) (y,u) j = some t ∧ d.originalRim[v]? = some t

variable {c B W}

theorem lab_eq {n : ℕ+} {M : ST1.Decorated n} {d : FanCaller M} (hn : d.originalRim.Nodup) (ho : ∀ t ∈ d.eligible, t ∈ d.originalRim) {t v : ℕ} :
    lab d t = v + 1 ↔ t ∈ d.eligible ∧ d.originalRim[v]? = some t := by
  unfold lab
  split_ifs with h
  · simp only [h, true_and, Nat.add_right_cancel_iff]
    constructor
    · rintro rfl; exact List.getElem?_idxOf (ho t h)
    · intro hv
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      exact hn.idxOf_getElem v hl
  · simp [h]

/-- The prescribed target. -/
theorem Ready.target {u : Seeds} {d : FanCaller (ST1.representative y.1)} {a : S12.Address} (h : Ready B W u d a) {T : ℕ}
    (h1 : T ≠ (B.sheet a).source) (h2 : ∃ i v : ℕ, (B.sheet (W.birth a)).list[i]? = some v ∧ (W.view a)[T]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < i → ∀ v' : ℕ, (B.sheet (W.birth a)).list[i']? = some v' → ∀ r : ℕ, (W.view a)[r]? = some (v' + 1) → r = (B.sheet a).source) :
    ∃ t, d.target (k:=k) (y,u) = some t ∧ d.disk.boundary.idxOf t = T ∧ T < d.disk.boundary.length := by
  obtain ⟨i, v, h3, h4, h5⟩ := h2
  have hbn := boundary_nodup d.disk h.valid.1
  have hact : d.active = d.disk.boundary[d.sourceIndex]'h.inside := by
    rw [FanCaller.active, List.getElem?_eq_getElem h.inside]; rfl
  have look : ∀ {r v : ℕ}, (W.view a)[r]? = some (v + 1) ↔ ∃ t, d.disk.boundary[r]? = some t ∧ t ∈ d.eligible ∧ d.originalRim[v]? = some t := by
    intro r v
    rw [← h.view, List.getElem?_map, Option.map_eq_some_iff]
    simp only [lab_eq h.nodup h.old]
  obtain ⟨t, g1, g2, g3⟩ := look.1 h4
  obtain ⟨hT, rfl⟩ := List.getElem?_eq_some_iff.1 g1
  obtain ⟨t', g4, g5⟩ := h.list i v h3
  obtain rfl := Option.some.inj (g3.symm.trans g5)
  have hne : d.disk.boundary[T] ≠ d.active := by
    rw [hact]; intro hh
    exact h1 (((hbn.getElem_inj_iff).1 hh).trans h.source)
  have hex : ∃ j, ∃ t, d.targetAt (k:=k) (y,u) j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨i, _, g4, g2, hne⟩
  refine ⟨_, ?_, hbn.idxOf_getElem T hT, hT⟩
  rw [FanCaller.target, dite_eq_left hex]
  have : Nat.find hex = i := by
    refine (Nat.find_eq_iff hex).2 ⟨⟨_, g4, g2, hne⟩, ?_⟩
    rintro i' hi' ⟨t, q1, q2, q3⟩
    have hlt : i' < (B.sheet (W.birth a)).list.length := hi'.trans (List.getElem?_eq_some_iff.1 h3).1
    obtain ⟨t', q4, q5⟩ := h.list i' _ (List.getElem?_eq_getElem hlt)
    obtain rfl := Option.some.inj (q1.symm.trans q4)
    obtain ⟨r, q6⟩ := List.mem_iff_getElem?.1 (h.valid.2.1 t q2)
    have q7 := h5 i' hi' _ (List.getElem?_eq_getElem hlt) r (look.2 ⟨t, q6, q2, q5⟩)
    refine q3 ?_
    rw [hact]
    obtain ⟨q8, rfl⟩ := List.getElem?_eq_some_iff.1 q6
    congr 1
    exact q7.trans h.source.symm
  rw [this, g4]

theorem cell_ne {p i : ℕ} (hi : i < p) : MeasurableSet (cell p i) ∧ seedLaw (cell p i) ≠ 0 :=
  ⟨cell_measurable p i, by rw [P1973.cell_mass_eq hi]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)⟩

/-- The labels of a birth. -/
theorem rim_view {l : List ℕ} (hl : l.Nodup) {s : ℕ} (hs : s < l.length) :
    l.map (fun t => if t ∈ l then (l.rotate s).idxOf t + 1 else 0) = rimView l.length s := by
  refine List.ext_getElem (by simp [rimView]) fun r h1 h2 => ?_
  have hr : r < l.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_mem, ite_true, rimView, List.getElem_range]
  congr 1
  have h3 : (r + l.length - s) % l.length < (l.rotate s).length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
  have h4 : (l.rotate s)[(r + l.length - s) % l.length] = l[r] := by
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.mod_add_mod, show r + l.length - s + s = r + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [← h4]
  exact (List.nodup_rotate.2 hl).idxOf_getElem _ h3

/-- **A birth**: its source and its list are right for all tapes in a box. -/
theorem birth_box (R : EmbeddedDisk (ST1.representative y.1)) (hi : Function.Injective R.dart) {b : S12.Address} (hb : W.birth b = b)
    (hv : W.view b = rimView R.filling.1 (B.sheet b).source) (hs : (B.sheet b).source < R.filling.1)
    (hl : ∀ v ∈ (B.sheet b).list, v < R.filling.1) :
    Boxable (hk R.key) fun u => ∀ pos, Ready (k:=k) B W u (freshCaller (k:=k) (y,u) R pos) b := by
  set l := (B.sheet b).list with hle
  have h1 := Boxable.one (q := ((1, R.key, 0) : SeedKey)) (cell_ne hs).1 (cell_ne hs).2
  have h2 := Boxable.all (Finset.range l.length) (fun j => ({((2, R.key, j) : SeedKey)} : Set SeedKey))
    (fun j u => u (2, R.key, j) ∈ cell R.filling.1 (l[j]?.getD 0)) (by
      intro i _ j _ hij
      rw [Set.disjoint_singleton]
      exact fun hh => hij (congrArg (fun q : SeedKey => q.2.2) hh)) (by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have := cell_ne (hl _ (List.getElem_mem hj))
      rw [List.getElem?_eq_getElem hj]
      exact Boxable.one this.1 this.2)
  refine (h1.and h2 ?_).mono ?_ ?_
  · rw [Set.disjoint_singleton_left]
    simp only [mem_iUnion, mem_singleton_iff, not_exists]
    intro j _ hh
    have := congrArg (fun q : SeedKey => q.1) hh
    cases this
  · refine union_subset ?_ (iUnion₂_subset fun j _ => ?_)
    · rintro _ rfl; exact ⟨.inl rfl, rfl⟩
    · rintro _ rfl; exact ⟨.inr rfl, rfl⟩
  · rintro u ⟨g1, g2⟩ pos
    have hbn := boundary_nodup R hi
    have hbl := boundary_length R
    have hp : 0 < R.filling.1 := by omega
    have hsrc : (freshCaller (k:=k) (y,u) R pos).sourceIndex = (B.sheet b).source := (P1973.getD_cell hp).2 g1
    have hrim : (freshCaller (k:=k) (y,u) R pos).originalRim = R.boundary.rotate (B.sheet b).source := by rw [← hsrc]; rfl
    refine ⟨P656.fresh_valid (x := (y,u)) R hi pos, ?_, hsrc, ⟨fun _ => hb, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsrc]; change _ < R.boundary.length; omega
    · rw [hv, ← hbl, ← rim_view hbn (by omega)]
      unfold lab
      rw [hrim]; rfl
    · rw [hrim]; exact List.nodup_rotate.2 hbn
    · intro t ht; rw [hrim]; exact List.mem_rotate.2 ht
    · intro j v hj
      rw [hb] at hj
      obtain ⟨hjl, hjv⟩ := List.getElem?_eq_some_iff.1 hj
      have hvl : v < R.filling.1 := hl v (hjv ▸ List.getElem_mem hjl)
      have g3 := g2 j (Finset.mem_range.2 hjl)
      rw [hj, Option.getD_some, P1973.cell_iff] at g3
      obtain ⟨i, g4, g5⟩ := Option.map_eq_some_iff.1 g3
      have hrl : (R.boundary.rotate (B.sheet b).source).length = R.filling.1 := by rw [List.length_rotate, hbl]
      have hvr : v < (R.boundary.rotate (B.sheet b).source).length := by omega
      refine ⟨(R.boundary.rotate (B.sheet b).source)[v], ?_, by rw [hrim]; exact List.getElem?_eq_getElem hvr⟩
      unfold FanCaller.targetAt
      rw [hrim]
      have g6 : ∀ (p : ℕ) (hv : v < p), p = R.filling.1 → cyclicSlot p (u (2, R.key, j)) = some ⟨v, hv⟩ := by
        rintro p hv rfl; rw [g4]; exact congrArg some (Fin.ext g5)
      change (cyclicSlot _ (u (2, R.key, j))).bind _ = _
      rw [g6 _ hvr hrl, Option.bind_some, List.getElem?_eq_getElem hvr]

end CriticalFK.P1980
