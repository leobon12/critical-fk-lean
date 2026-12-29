import CriticalFK.P1980Map
import CriticalFK.P1980Link
import CriticalFK.P1893Plan

/-! P1980. **Every legal prescribed chart is the chart of a map** (`P1893.Gap1`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1980
open I01 S03 S08 S48 P656 P659 P1893
open P1302 (callers)

variable {c : FiniteChartCode} {B : Blueprint} {W : Views} {y : PalmSample} {D : Bool → EmbeddedDisk (ST1.representative y.2.1.1.1)}

theorem Found.root (F : Found c B W y D) (s : Bool) : mosaicCaller y (rootAt s) = some (freshCaller y.2.1 (D s) true) := by
  unfold mosaicCaller
  rw [F.cut]
  cases s <;> rfl

/-- The red disk avoids the blue one. -/
theorem Found.lost (F : Found c B W y D) : P843.Lost (D false) (D true) :=
  ⟨_, List.mem_of_getElem? (boundary_get (D false) F.size), fun v hv =>
    Set.disjoint_left.1 (P1972.cut_all F.cut).1 ⟨_, rfl⟩ ⟨v, sideNumber_injective hv⟩⟩

theorem Found.linked_root (F : Found c B W y D) (H : Legal c B W) (s : Bool) (hs : rootAt s ∈ callers c) : Linked c B W y (rootAt s) := by
  obtain ⟨l, z, S, twist, R, hM, h1, h2, h3, h4, hT⟩ := F.side s hs
  have r1 := fresh_related hM h1 h2 true
  have r2 := P656.fresh_valid (x := y.2.1) _ (F.inj s) true
  have r3 := P656.fresh_valid (x := z) _ h3 true
  have hW : W.birth (rootAt s) = rootAt s := by cases s; exacts [H.roots.2.1, H.roots.2.2.2]
  have hroot : rootAt s = [] ∨ rootAt s = [0] := by cases s; exacts [.inl rfl, .inr rfl]
  refine ⟨_, F.root s, ?_, ?_, fun g1 g2 => (hroot.elim g1 g2).elim, hT.node.back H hs r1 r2 r3 (F.loc s) h4,
    l, z, S, twist, _, hM, hT, r1, r2, r3, F.loc s, h4⟩
  · intro j hj e he
    cases s with
    | false =>
      have : (rootAt false).take j = rootAt false := by simp [rootAt]
      rw [this, F.root false] at he
      obtain rfl := Option.some.inj he
      exact ⟨D false, rfl, .inl rfl⟩
    | true =>
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · have he : mosaicCaller y (rootAt false) = some e := he
        rw [F.root false] at he
        obtain rfl := Option.some.inj he
        exact ⟨D false, rfl, .inr F.lost⟩
      · have : (rootAt true).take j = rootAt true := List.take_of_length_le (Nat.succ_le_of_lt h0)
        rw [this, F.root true] at he
        obtain rfl := Option.some.inj he
        exact ⟨D true, rfl, .inl rfl⟩
  · rw [hW]
    refine birth_self (F.root s) fun j hj e he => ?_
    cases s with
    | false => simp [rootAt] at hj
    | true =>
      obtain rfl : j = 0 := by simpa [rootAt] using hj
      have he : mosaicCaller y (rootAt false) = some e := he
      rw [F.root false] at he
      obtain rfl := Option.some.inj he
      exact F.lost.key_ne.symm

theorem Found.linked (F : Found c B W y D) (H : Legal c B W) (hsel : Selects c B) : ∀ (n : ℕ) (a : S12.Address), a ∈ callers c → a.length = n →
    Linked c B W y a := by
  intro n
  induction n with
  | zero =>
    intro a ha hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    exact F.linked_root H false ha
  | succ n ih =>
    intro a ha hn
    by_cases h0 : a = [0]
    · subst h0; exact F.linked_root H true ha
    have h1 : a ≠ [] := by rintro rfl; simp at hn
    exact linked_kid H hsel F.blue ⟨ha, h1, h0, rfl⟩ (ih _ (P1596.drop_mem ha h1 h0) (by simp [hn]))

/-- **Lemma P1893.Gap1**: a legal blueprint is played by a map. -/
theorem Gap1_of : CriticalFK.P1893.Gap1 := by
  intro c B W H hsel hw
  obtain ⟨y, D, F⟩ := found H hw
  refine ⟨y, F.bit, F.aimed, F.seeds, F.runs, fun a ha => ?_⟩
  obtain ⟨d, h1, -, h2, h3, n, -⟩ := F.linked H hsel _ a ha rfl
  refine ⟨d, h1, h3, h2, n.fresh, n.code, n.slots, fun ht => ?_⟩
  rw [P965.targetAt, h1, Option.map_some, Option.getD_some, n.target ht]

#print axioms Gap1_of
end CriticalFK.P1980
