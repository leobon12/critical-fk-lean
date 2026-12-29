import CriticalFK.P1726Swap
import CriticalFK.P1662Birth
import CriticalFK.P1714Step
import CriticalFK.P1340Root

/-! P1726: the tree of a start caller is the tree of an entry in the disk rooted at the source, with the list of eligible slots
counted from the source, and with the numbers of the map read through an injective map of names. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P842 P957 P1662

/-- The slot `n` counted from the source `s`. -/
def rel (k s n : ℕ) : ℕ := (n + (k - s)) % k

/-- The list of the eligible slots, counted from the source. -/
def seenList (k ρ s : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (m : ℕ) : ℕ :=
  rel k s (named k ρ r (Nat.nth (fun j => named k ρ r j ∈ Z) m))

theorem sorted_perm {l l' : List ℕ} (h : l.Perm l') : l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_
    ((List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm l' _).symm))
  · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by intro a b c; simp; omega) (by intro a b; simp; omega) l
  · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by intro a b c; simp; omega) (by intro a b; simp; omega) l'

section reroot
variable {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {i : ℕ}

theorem reroot_data (hi : i < D.filling.1) : (D.rerootAt i).filling = P800.rerootF D.filling i ∧
    (D.rerootAt i).boundary = D.boundary.rotate i ∧ (D.rerootAt i).key = D.key := by
  obtain ⟨E, r, h1, h2⟩ := P1291.rerootAt_root D hi
  have hb : (D.rerootAt i).boundary = D.boundary.rotate i := by rw [h1]; exact atRoot_boundary D h2
  have hf : (D.rerootAt i).filling = P800.rerootF D.filling i := by
    rw [h1]
    exact P480.Rer.left_unique (⟨r, h2⟩ : P480.Rer i E D.filling) (P651.reroot_spec D.filling.2 i)
  refine ⟨hf, hb, ?_⟩
  have hp : (D.rerootAt i).filling.1 = D.filling.1 := P966.reroot_degree D i
  have hu : (D.rerootAt i).blue = D.blue := by rw [h1]; rfl
  unfold EmbeddedDisk.key
  have h0 : ¬ D.filling.1 = 0 := by omega
  rw [hp, hu, hb, sorted_perm (List.rotate_perm D.boundary i)]
  simp only [h0, ite_false]
end reroot

theorem idx_rotate {l : List ℕ} (hl : l.Nodup) {s n : ℕ} (hs : s < l.length) (hn : n < l.length) {t : ℕ}
    (ht : l[n]? = some t) : (l.rotate s).idxOf t = rel l.length s n := by
  have hr : rel l.length s n < (l.rotate s).length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
  have h1 : (l.rotate s)[rel l.length s n]? = some t := by
    rw [List.getElem?_rotate (by simpa using hr)]
    unfold rel
    rw [Nat.mod_add_mod, show n + (l.length - s) + s = n + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hn, ht]
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
  rw [← h3]
  exact (List.nodup_rotate.2 hl).idxOf_getElem _ h2

/-- The names of the numbers which the rooted disk reads. -/
theorem index_local {n : ℕ+} {M : ST1.Decorated n} {E : EmbeddedDisk M} (A : SideData E)
    (hA : joinedDisk E.filling.2 = some A.cap) {q v : SeedKey} (h : localKeys A.loopsMap A.births q = some v) :
    P1118.diskIndex E A.cap q = v := by
  rcases localKeys_cases h with ⟨i, j, rfl, rfl, hl⟩ | ⟨c, a, b, j, hc, rfl, rfl, hb⟩
  · have hl : translatedLoop E A.cap i = some j := hl
    obtain ⟨a, t, u, ha, rfl, -, -⟩ := translatedLoop_some hl
    have h1 := P1291.cap_off hA ha
    simp [P1118.diskIndex, P1118.moved, h1, hl]
  · have hb : translatedBirth E A.cap a = some b := P1340.birth_get A.number hb
    rcases hc with rfl | rfl <;> simp [P1118.diskIndex, P1118.moved, hb]

/-- The slot of a label. -/
theorem label_slot {p n : ℕ} (hn : n < p) :
    slot (p + 1) (P564.labelSeed p (.inr (if n < p then (n : ℝ) / p else 1))) = n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [ite_eq_left hn]
  unfold P564.labelSeed
  dsimp only
  rw [div_mul_cancel₀ _ hp.ne', Nat.floor_natCast, min_eq_left hn.le, slot_eq (by omega)]
  have h1 : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  rw [h1, div_mul_cancel₀ _ (by positivity)]
  have h2 : ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [h2, Nat.mod_eq_of_lt (by omega)]

end CriticalFK.P1726
