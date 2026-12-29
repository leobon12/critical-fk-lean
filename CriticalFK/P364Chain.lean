import CriticalFK.P363Joining
import CriticalFK.P372Regularization

/-! P364. A finite chain of walks is one walk with marked vertices; the portion between two marks
has exactly the edges, and the range, of the walks between them. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P364
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {ω : Ω} {j : ℕ}

theorem range_part_self (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w) {a : ℕ}
    (ha : a ≤ E.edges ω j w) :
    range (E.draw ω j (E.part j w a a)) = {E.vertex ω j w a} := by
  obtain ⟨h1, h2, h3, -, -⟩ := (hE.1 ω j w hw).2.2.1 a a le_rfl ha
  rw [P372.range_zero hE h1 (by omega), h3]

/-- Portions agree as soon as their edges do. -/
theorem range_part_congr (hE : OrderedWalkLaws E) {w u : W j} (hw : E.available ω j w)
    (hu : E.available ω j u) {n m : ℕ} (hn : n + m ≤ E.edges ω j w) (hm : m ≤ E.edges ω j u)
    (hv : ∀ a ≤ m, E.vertex ω j w (n + a) = E.vertex ω j u a)
    (hr : ∀ a < m, range (E.draw ω j (E.part j w (n + a) (n + a + 1))) =
      range (E.draw ω j (E.part j u a (a + 1)))) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    range (E.draw ω j (E.part j w (n + a) (n + b))) = range (E.draw ω j (E.part j u a b)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [range_part_self hE hw (by omega), range_part_self hE hu (by omega), hv a hb]
  | succ b hab ih =>
    rw [← add_assoc, P372.range_split hE hw (a := n + a) (b := n + b) (c := n + b + 1) (by omega)
      (by omega) (by omega), P372.range_split hE hu (a := a) (b := b) (c := b + 1) hab
      (by omega) (by omega), ih (by omega), hr b (by omega)]

/-- Number of edges before the walk with number `i`. -/
def pos (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (v : ℕ → W j) (i : ℕ) : ℕ :=
  ∑ l ∈ Finset.range i, E.edges ω j (v l)

theorem pos_mono (v : ℕ → W j) : Monotone (pos E ω j v) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem pos_succ (v : ℕ → W j) (i : ℕ) :
    pos E ω j v (i + 1) = pos E ω j v i + E.edges ω j (v i) := Finset.sum_range_succ _ _

theorem exists_chain (hE : Splicing E) (n : ℕ) (v : ℕ → W j)
    (hv : ∀ i ≤ n, E.available ω j (v i))
    (hc : ∀ i < n, E.draw ω j (v i) 1 = E.draw ω j (v (i + 1)) 0) :
    ∃ w : W j, E.available ω j w ∧ E.edges ω j w = pos E ω j v (n + 1) ∧
      E.draw ω j w 1 = E.draw ω j (v n) 1 ∧
      ∀ i ≤ n, E.vertex ω j w (pos E ω j v i) = E.draw ω j (v i) 0 ∧
        range (E.draw ω j (E.part j w (pos E ω j v i) (pos E ω j v (i + 1)))) ⊆
          range (E.draw ω j (v i)) := by
  induction n with
  | zero =>
    have h := hE.1.1 ω j _ (hv 0 le_rfl)
    refine ⟨v 0, hv 0 le_rfl, by simp [pos], rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    have h' := (h.2.2.1 0 _ (Nat.zero_le _) le_rfl).2.2.2.2
    simpa [pos] using And.intro h.1 h'
  | succ n ih =>
    obtain ⟨u, hu, hn, h1, hi⟩ := ih (fun i hi => hv i (by omega)) (fun i hi => hc i (by omega))
    have hv' := hv (n + 1) le_rfl
    obtain ⟨w, hw, hm, ha, hb, hra, hrb⟩ := hE.2.1 ω j u _ hu hv' (h1.trans (hc n (by omega)))
    have Lv := hE.1.1 ω j _ hv'
    have hm' : E.edges ω j w = pos E ω j v (n + 1 + 1) := by rw [pos_succ, ← hn, hm]
    refine ⟨w, hw, hm', ?_, ?_⟩
    · rw [← (hE.1.1 ω j w hw).2.1, hm, hb _ le_rfl, Lv.2.1]
    · intro i hin
      rcases Nat.lt_or_ge n i with h | h
      · obtain rfl : i = n + 1 := by omega
        have h0 := hb 0 (Nat.zero_le _)
        have h2 := range_part_congr hE.1 hw hv' (n := E.edges ω j u) (m := E.edges ω j (v (n + 1)))
          (by omega) le_rfl hb hrb (Nat.zero_le _) le_rfl
        rw [pos_succ v (n + 1), ← hn]
        exact ⟨by simpa using h0.trans Lv.1, by
          rw [add_zero] at h2
          rw [h2]; exact (Lv.2.2.1 0 _ (Nat.zero_le _) le_rfl).2.2.2.2⟩
      · have hle : pos E ω j v (i + 1) ≤ E.edges ω j u := hn ▸ pos_mono v (by omega)
        have hle' : pos E ω j v i ≤ pos E ω j v (i + 1) := pos_mono v (by omega)
        have h2 := range_part_congr hE.1 hw hu (n := 0) (m := E.edges ω j u) (by omega) le_rfl
          (by simpa using ha) (by simpa using hra) hle' hle
        simp only [zero_add] at h2
        rw [ha _ (hle'.trans hle), h2]
        exact hi i h

/-- The portion between two marks. -/
theorem chain_part (hE : Splicing E) (hpos : E.PositiveUnits) {n : ℕ} {v : ℕ → W j} {w : W j}
    (hw : E.available ω j w) (hn : E.edges ω j w = pos E ω j v n)
    (h : ∀ i < n, range (E.draw ω j (E.part j w (pos E ω j v i) (pos E ω j v (i + 1)))) ⊆
      range (E.draw ω j (v i))) {G : Set O} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (ha : E.vertex ω j w (pos E ω j v a) ∈ G)
    (hG : ∀ i, a ≤ i → i < b → range (E.draw ω j (v i)) ⊆ G) :
    E.available ω j (E.part j w (pos E ω j v a) (pos E ω j v b)) ∧
      range (E.draw ω j (E.part j w (pos E ω j v a) (pos E ω j v b))) ⊆ G ∧
      E.cost ω j (E.part j w (pos E ω j v a) (pos E ω j v b)) =
        ∑ i ∈ Finset.Ico a b, E.cost ω j (v i) := by
  have hle : ∀ i ≤ n, pos E ω j v i ≤ E.edges ω j w := fun i hi => hn ▸ pos_mono v hi
  obtain ⟨h1, h2, -⟩ := (hE.1.1 ω j w hw).2.2.1 _ _ (pos_mono v hab) (hle b hb)
  refine ⟨h1, ?_, ?_⟩
  · clear h1 h2
    induction b, hab using Nat.le_induction with
    | base => rw [range_part_self hE.1 hw (hle a hb)]; exact singleton_subset_iff.2 ha
    | succ b hab ih =>
      rw [P372.range_split hE.1 hw (pos_mono v hab) (pos_mono v (Nat.le_succ b)) (hle _ hb)]
      exact union_subset (ih (by omega) fun i h1 h2 => hG i h1 (by omega))
        ((h b (by omega)).trans (hG b hab (by omega)))
  · have hT := hpos j
    have h3 : pos E ω j v b - pos E ω j v a = ∑ i ∈ Finset.Ico a b, E.edges ω j (v i) := by
      have := Finset.sum_range_add_sum_Ico (fun i => E.edges ω j (v i)) hab
      unfold pos; omega
    unfold PassageData.cost
    rw [h2, h3, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.sum_div]
    push_cast
    rfl

end CriticalFK.P364
