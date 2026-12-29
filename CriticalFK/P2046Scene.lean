import CriticalFK.P2046Measure
import CriticalFK.P1340Entry
import CriticalFK.P1342Joined
import CriticalFK.P1772
import CriticalFK.K20Tapes

/-! P2046: the entry and the tape of a disk of a block, and the chain of readings which gives the ball of a triangle. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856

/-- The disk number e of the block. -/
def diskOf (S : Scene) (e : ℕ) : Option (EmbeddedDisk S.map) := actualBlockDisk S.code S.block S.real.sample S.real.scale S.real.marks e

/-- The caller which enters the disk number e. -/
def entryOf (S : Scene) (e : ℕ) : Option (FanCaller S.map) := blockEntry S.code S.block S.real.sample S.real.scale S.real.marks e

/-- The tape of the disk number e. -/
def tapeOf (S : Scene) (e : ℕ) : Seeds := actualBlockSeeds S.code S.block S.real.sample S.real.scale S.real.marks e

section Facts
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Every disk of a block has an entry. -/
theorem entry_of_disk {e : ℕ} {D} (h : actualBlockDisk c b x P m e = some D) (hr : c.Realized x P m) : ∃ d, blockEntry c b x P m e = some d := by
  have hi : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ e := by
    intro hi
    unfold actualBlockDisk at h
    rw [ite_eq_left hi] at h
    cases h
  have h' := (P1340.actualDisk_iff (c := c) (b := b) (x := x) (P := P) (m := m) hi D).1 h
  unfold blockEntry
  rw [ite_eq_right hi]
  dsimp only at h' ⊢
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at h' ⊢
    simp only [Bool.false_eq_true, ite_false] at h' ⊢
    obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨p, hp, hD⟩ := Option.bind_eq_some_iff.1 h'
    have hq := P1340.terminal_after hr ht hp
    have hc : ∃ d, mosaicCaller x p.request.address = some d := by
      cases hc : mosaicCaller x p.request.address with
      | some d => exact ⟨d, rfl⟩
      | none =>
        exfalso
        unfold MosaicPiece.terminalCell at hD
        rw [hq, P1295.state_none hc] at hD
        cases hD
    obtain ⟨d, hd⟩ := hc
    simp only [ht, hp, Option.bind_eq_bind, Option.bind_some, terminalEntry, hd, hD]
    split_ifs <;> exact ⟨_, rfl⟩
  · rw [hrr] at h' ⊢
    simp only [ite_true] at h' ⊢
    obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨p, hp, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨d, hd⟩ := P1295.sweep_piece hp hv
    simp only [ht, hp, Option.bind_eq_bind, Option.bind_some, sweepEntry, hd, hv]
    exact ⟨_, rfl⟩

/-- The disk of an entry. -/
theorem disk_of_entry (hx : x.2.2.2 = false) (hr : c.Realized x P m) {e : ℕ} {d} (hd : blockEntry c b x P m e = some d) :
    P1291.Good d ∧ actualBlockDisk c b x P m e = some d.disk := by
  cases hf : d.fresh with
  | true => exact ⟨(P1340.entry_fresh hx hr hd hf).2.1, (P1340.entry_fresh hx hr hd hf).2.2.1⟩
  | false => exact ⟨(P1291.entry_inherited hx hr hd hf).good, (P1291.entry_inherited hx hr hd hf).disk⟩

theorem seeds_of_disk {e : ℕ} {D} (h : actualBlockDisk c b x P m e = some D) {J} (hJ : joinedDisk D.filling.2 = some J) :
    actualBlockSeeds c b x P m e = localizedDiskSeeds x.2.1 D J := by
  exact K20.seeds_disk h hJ

end Facts

/-- A given ball stands in the table. -/
theorem at_mem {k : ℕ} {x : FiniteSample k} {h : Table} {n c a s B} (hA : At x h n c a s B) : B ∈ ballsOf h := by
  induction n generalizing c a s with
  | zero => exact hA.elim
  | succ n ih =>
    obtain ⟨w, Bs, hr, ⟨h1, -⟩ | ⟨l, -, h1, -⟩ | ⟨i, w', Bs', l, z, e, s', -, -, -, -, -, h1⟩⟩ := hA
    · exact List.mem_flatMap.2 ⟨_, hr, List.mem_of_getElem? h1⟩
    · exact List.mem_flatMap.2 ⟨_, hr, List.mem_of_getElem? h1⟩
    · exact ih h1

theorem rule_mem {F : Option S08.Filling} {P : Slots} {u : Seeds} {h : Table} {g : Guide} {q : Entry} :
    q ∈ ruleOf F P u (some (h,g)) ↔ ∃ F', F = some F' ∧ ∃ n', (q.1,n') ∈ P ∧ ∃ B ∈ ballsOf h, Ruled h g F' u n' B ∧ q.2 = grow B := by
  cases F with
  | none => simp [ruleOf]
  | some F =>
    simp only [ruleOf, List.mem_flatMap, List.mem_filterMap, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨q', n'⟩, hq, B, hB, h1⟩
      split_ifs at h1 with h2
      obtain rfl := Option.some.inj h1
      exact ⟨n', hq, B, hB, h2, rfl⟩
    · rintro ⟨n', hq, B, hB, h2, h3⟩
      exact ⟨(q.1,n'), hq, B, hB, by rw [ite_eq_left h2, ← h3]⟩

/-- Sides of a disk and of its raw filling stand at the same places of the lists. -/
theorem side_place {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {D : EmbeddedDisk M} {E : EmbeddedDisk N} (hf : E.filling = D.filling)
    {i : ℕ} {s : S03.TutteSide N} : E.sides[i]? = some s ↔ ∃ α, (diskDarts D.filling.2)[i]? = some α ∧ E.dart (cast (by rw [hf]) α) = s := by
  obtain ⟨F, f, a, b⟩ := E
  dsimp only at hf
  subst hf
  simp [EmbeddedDisk.sides]

theorem side_mem {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (α : S03.DiskDart D.filling.2) : D.dart α ∈ D.sides := by
  refine List.mem_map.2 ⟨α, ?_, rfl⟩
  obtain ⟨⟨p, D⟩, f, a, b⟩ := D
  cases D with
  | inl u => exact Fin.elim0 α
  | inr T =>
    obtain ⟨i, o⟩ := α
    refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
    cases o
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- What the cap knows of an entry: the ball which the table gives to the side with the dart α of the filling. -/
def CapGives {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (u : Seeds) (m : EntryMode) (h : Table)
    (s : S03.TutteSide (ST1.representative J.sample.1)) (B : RationalBall) : Prop :=
  Gives (J.sample,P564.entryTape J u m) h (P564.entryCaller J (P564.entryTape J u m) m) s B

end CriticalFK.P2046
