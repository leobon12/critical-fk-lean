import CriticalFK.P2063Rim
import CriticalFK.P1487Step

/-! P2102: the detached disk of one step meets the polygon rim and the next polygon on its own rim only; the closure of the complement of a cell
meets the cell on the rim; arcs of a rim are connected. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2102
open I01 S03 ST1 P490 P506 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

/-! ### One step, seen from the detached disk -/

theorem face_side {T C E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (h : EmbeddedFaceModel T C E s runs) :
    rim T ∩ C.cell ⊆ rim C ∧ E.cell ∩ C.cell ⊆ rim C := by
  have hc := (face_cut hT h).1
  obtain ⟨-, -, -, e, -, hd, he, -, -, hep, -⟩ := h
  constructor
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    obtain ⟨a, ha⟩ := bd_exists T.filling.2 hc.pos i
    rw [slotTrace_some ha] at hx
    refine rim_of_side hc.gC (fun b hb => ?_) ⟨hx, hx'⟩
    by_contra hs
    obtain ⟨q, hq, -⟩ := hT.colour i a ha
    obtain ⟨c, h1⟩ := inner_base hc.gC (hb.trans hq) hs
    exact inner_of_has hT hq ⟨_, (hd c).symm.trans h1⟩ ⟨i, ha⟩
  · rintro x ⟨(hx | hx) | ⟨h0, hx⟩, hx'⟩
    · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨a, ha⟩ := ((good hc.gE).flags_iff u).1 hu
      exact rim_of_flag hc.gC (fun ⟨b, hb⟩ => hc.disj b a (hb.trans ha.symm)) ⟨hx, hx'⟩
    · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
      exact rim_of_side hc.gC (fun b hb => (hc.disj b a hb).elim) ⟨hx, hx'⟩
    · have h1 : x = E.point := hx
      refine rim_of_side (s := T.dart (e (.inl (.inr false)))) hc.gC (fun b hb => ?_) ⟨?_, hx'⟩
      · rw [hd] at hb
        have := e.injective (hT.injective hb)
        cases this
      · rw [h1, hep h0]; exact sideOrigin_mem_trace M _

/-- The rim of the polygon and the next polygon meet the detached disk on its rim. -/
theorem child_side {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) :
    rim T ∩ C.cell ⊆ rim C ∧ E.cell ∩ C.cell ⊆ rim C := by
  have hc := (step_facts hT h).1
  have key : ∀ {D : EmbeddedDisk M} {i : ℕ}, EmbeddedReroot D E i → DiskGeometry D →
      rim T ∩ C.cell ⊆ rim C ∧ D.cell ∩ C.cell ⊆ rim C → rim T ∩ C.cell ⊆ rim C ∧ E.cell ∩ C.cell ⊆ rim C := fun hr hD h =>
    ⟨h.1, (inter_subset_inter_left _ (P1284.reroot_inheritance n M _ E _ hr hD).2).trans h.2⟩
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · have := (bridge_cut hT h.2).2.2.1
    exact ⟨this.rim_next, this.rim_child⟩
  · obtain ⟨-, D, hr, h⟩ := h
    have := (bridge_cut hT h).2.1
    exact key hr this.gC ⟨this.rim_next, this.rim_child⟩
  · obtain ⟨D, hr, h⟩ := h
    exact key hr (face_cut hT h).1.gE (face_side hT h)

/-! ### The complement of a cell -/

theorem compl_rim {K : EmbeddedDisk M} (hK : DiskGeometry K) : closure K.cellᶜ ∩ K.cell ⊆ rim K := by
  rintro x ⟨hx, hc⟩
  have h1 : K.cellᶜ ⊆ ⋃ t ∈ {t : Flag n | ¬ P874.Has K t}, range (flagInclusion M.1.val t) := by
    intro z hz
    obtain ⟨⟨t, p⟩, rfl⟩ := Quotient.exists_rep z
    exact mem_iUnion₂.2 ⟨t, fun ht => hz (flag_cell (((good hK).flags_iff t).2 ht) ⟨p, rfl⟩), p, rfl⟩
  have h2 : IsClosed (⋃ t ∈ {t : Flag n | ¬ P874.Has K t}, range (flagInclusion M.1.val t)) :=
    (toFinite _).isClosed_biUnion fun t _ => P1491.range_closed t
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (closure_minimal h1 h2 hx)
  exact rim_of_flag hK ht ⟨hx, hc⟩

theorem slot_closed (K : EmbeddedDisk M) (i : ℕ) : IsClosed (K.slotTrace i) := by
  rcases Nat.eq_zero_or_pos K.filling.1 with h | h
  · rw [point_tip h]
    have h2 : K.cell = {K.point} := by
      refine Subset.antisymm ?_ (by rintro _ rfl; exact .inr ⟨h, rfl⟩)
      rintro x ((hx | hx) | ⟨-, hx⟩)
      · obtain ⟨u, ⟨a, -⟩, -⟩ := mem_iUnion₂.1 hx
        exact absurd (pos_of_dart a) (by omega)
      · obtain ⟨a, -⟩ := mem_iUnion.1 hx
        exact absurd (pos_of_dart a) (by omega)
      · exact hx
    rw [← h2]; exact P1491.cell_closed K
  · obtain ⟨a, ha⟩ := bd_exists K.filling.2 h i
    rw [slotTrace_some ha]; exact P1491.trace_closed _

theorem rim_eq {K : EmbeddedDisk M} (h : 0 < K.filling.1) : rim K = ⋃ i ∈ Iio K.filling.1, K.slotTrace i :=
  Subset.antisymm (fun _ hp => let ⟨i, hi, hp⟩ := P2063.rim_slot h hp; mem_iUnion₂.2 ⟨i, hi, hp⟩)
    (iUnion₂_subset fun i _ => subset_iUnion (fun i => K.slotTrace i) i)

theorem rim_closed {K : EmbeddedDisk M} (h : 0 < K.filling.1) : IsClosed (rim K) := by
  rw [rim_eq h]; exact (finite_Iio _).isClosed_biUnion fun i _ => slot_closed K i

/-- It is enough to test a set itself, not its closure. -/
theorem closure_rim {K : EmbeddedDisk M} (hK : DiskGeometry K) (h : 0 < K.filling.1) {S : Set (FlagSphere M.1.val)}
    (hS : S ∩ K.cell ⊆ rim K) : closure S ∩ K.cell ⊆ rim K := by
  rintro x ⟨hx, hc⟩
  have h1 : S ⊆ rim K ∪ K.cellᶜ := fun z hz => by
    by_cases hz' : z ∈ K.cell
    exacts [.inl (hS ⟨hz, hz'⟩), .inr hz']
  have h2 := closure_mono h1 hx
  rw [closure_union, (rim_closed h).closure_eq] at h2
  exact h2.elim id fun h2 => compl_rim hK ⟨h2, hc⟩

theorem arc_univ {K : EmbeddedDisk M} (h : 0 < K.filling.1) (x : ℕ) : K.arc x univ = rim K := by
  rw [rim_eq h]
  ext p; simp [EmbeddedDisk.arc]

/-! ### Arcs -/

theorem cyc_shift {q : ℕ} (x : ℕ) {k : ℕ} (hk : k < q) :
    min (((x+k)%q + (q - x%q)) % q) ((x + (q - (x+k)%q)) % q) = min k (q - k) := by
  have hx := Nat.mod_lt x (by omega : 0 < q)
  have e1 : (x+k) % q = (x%q + k) % q := by simp [Nat.add_mod]
  have e2 : (x + (q - (x+k)%q)) % q = (x%q + (q - (x+k)%q)) % q := by simp [Nat.add_mod]
  rw [e2, e1]
  generalize x % q = a at *
  rcases Nat.lt_or_ge (a + k) q with h | h
  · rw [Nat.mod_eq_of_lt h, show a + k + (q - a) = k + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp
    · rw [show a + (q - (a+k)) = q - k by omega, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b < q), show b + (q - a) = k by omega, Nat.mod_eq_of_lt hk,
      show a + (q - b) = (q - k) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem slot_mod (K : EmbeddedDisk M) (i : ℕ) : K.slotTrace (i % K.filling.1) = K.slotTrace i := by
  unfold EmbeddedDisk.slotTrace; rw [P160.boundary_mod]

/-- The slots of an arc, counted from its middle. -/
theorem mem_arc {K : EmbeddedDisk M} {x : ℕ} {S : Set ℕ} {p} :
    p ∈ K.arc x S ↔ ∃ k < K.filling.1, min k (K.filling.1 - k) ∈ S ∧ p ∈ K.slotTrace (x + k) := by
  unfold EmbeddedDisk.arc
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, ⟨hi, hS⟩, hp⟩
    have hq : 0 < K.filling.1 := by omega
    have hx := Nat.mod_lt x hq
    have e : (x + (i + (K.filling.1 - x % K.filling.1)) % K.filling.1) % K.filling.1 = i := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
        show x % K.filling.1 + (i + (K.filling.1 - x % K.filling.1)) = i + K.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hk := Nat.mod_lt (i + (K.filling.1 - x % K.filling.1)) hq
    refine ⟨_, hk, ?_, ?_⟩
    · rw [← cyc_shift x hk, e]; exact hS
    · rw [← slot_mod, e]; exact hp
  · rintro ⟨k, hk, hS, hp⟩
    refine ⟨(x + k) % K.filling.1, ⟨Nat.mod_lt _ (by omega), ?_⟩, by rwa [slot_mod]⟩
    rw [cyc_shift x hk]; exact hS

theorem run_ne (K : EmbeddedDisk M) (i l : ℕ) : (P2063.run K i l).Nonempty :=
  let ⟨p, hp⟩ := P1491.slotTrace_nonempty K i
  ⟨p, mem_iUnion₂.2 ⟨0, Nat.zero_le _, hp⟩⟩

/-- The arc around a slot is connected. -/
theorem arc_near {K : EmbeddedDisk M} (hK : DiskGeometry K) (h : 0 < K.filling.1) (x : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsConnected (K.arc x {i | (i:ℝ) ≤ c}) := by
  set q := K.filling.1 with hq
  set m := min ⌊c⌋₊ (q - 1) with hm
  have m1 : m ≤ ⌊c⌋₊ := min_le_left _ _
  have m2 : m < q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have key : K.arc x {i | (i:ℝ) ≤ c} = P2063.run K x m ∪ P2063.run K (x + (q - m)) m := by
    ext p
    rw [mem_arc]
    simp only [mem_ofPred_eq, ← Nat.le_floor_iff hc]
    constructor
    · rintro ⟨k, hk, h1, hp⟩
      by_cases h2 : k ≤ m
      · exact .inl (mem_iUnion₂.2 ⟨k, h2, hp⟩)
      · have h3 : k ≤ q - 1 := by omega
        have h4 : ⌊c⌋₊ < k := by
          rcases min_choice ⌊c⌋₊ (q-1) with h | h <;> omega
        refine .inr (mem_iUnion₂.2 ⟨k - (q - m), by omega, ?_⟩)
        have h5 : q - k ≤ m := by omega
        rwa [show x + (q - m) + (k - (q - m)) = x + k by omega]
    · rintro (hp | hp) <;> obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
      · exact ⟨k, by omega, by omega, hp⟩
      · rcases Nat.lt_or_ge k m with h1 | h1
        · exact ⟨q - m + k, by omega, by omega, by rwa [← add_assoc]⟩
        · refine ⟨0, h, by omega, ?_⟩
          rw [show x + (q - m) + k = x + q by omega, P2063.slot_add] at hp
          exact hp
  rw [key]
  obtain ⟨p, hp⟩ := P1491.slotTrace_nonempty K x
  exact ⟨⟨p, .inl (mem_iUnion₂.2 ⟨0, Nat.zero_le _, hp⟩)⟩, (P2063.run_connected hK _ _).union p (mem_iUnion₂.2 ⟨0, Nat.zero_le _, hp⟩)
    (mem_iUnion₂.2 ⟨m, le_rfl, by rwa [show x + (q - m) + m = x + q by omega, P2063.slot_add]⟩) (P2063.run_connected hK _ _)⟩

/-- The opposite arc is connected. -/
theorem arc_far {K : EmbeddedDisk M} (hK : DiskGeometry K) (x : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : 2 * c + 2 ≤ K.filling.1) :
    IsConnected (K.arc x {i | c < (i:ℝ)}) := by
  set q := K.filling.1 with hq
  have h1 : 2 * ⌊c⌋₊ + 2 ≤ q := by
    have := Nat.floor_le hc
    exact_mod_cast (by linarith : 2 * (⌊c⌋₊:ℝ) + 2 ≤ q)
  have key : K.arc x {i | c < (i:ℝ)} = P2063.run K (x + (⌊c⌋₊ + 1)) (q - 2 * ⌊c⌋₊ - 2) := by
    ext p
    rw [mem_arc]
    simp only [mem_ofPred_eq, ← Nat.floor_lt hc]
    constructor
    · rintro ⟨k, hk, h2, hp⟩
      exact mem_iUnion₂.2 ⟨k - (⌊c⌋₊ + 1), by omega, by rwa [show x + (⌊c⌋₊ + 1) + (k - (⌊c⌋₊ + 1)) = x + k by omega]⟩
    · intro hp
      obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
      exact ⟨⌊c⌋₊ + 1 + k, by omega, by omega, by rwa [← add_assoc]⟩
  rw [key]
  exact ⟨run_ne _ _ _, P2063.run_connected hK _ _⟩

end CriticalFK.P2102
