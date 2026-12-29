import CriticalFK.P2047Defs
import CriticalFK.P2129Slice
import CriticalFK.P2128Raw

/-! P2047, rings as rows. Every letter of a ring has a flag, and the base numbers are monotone along the word. So the list of the sides of a slice in the order of the raw block has the
base numbers of `places` (`ring_sides`); this holds also if the slice of the central ring begins with its first outer base. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2047
open I01 S03 P1856 P2138
open P2129 (Ringed Num pc)

/-- Kinds of rings. -/
def IsRow (r : MosaicRequest) : Prop := (∃ a ε, r = .face a ε) ∨ (∃ a ε t u, r = .chunk a ε t u) ∨ ∃ t u, r = .central t u

theorem central_mono (x : PalmSample) : ∀ i j, i ≤ j → (centralPanel x).baseIndex i ≤ (centralPanel x).baseIndex j := by
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = centralPanel x → ∀ i j, i ≤ j → r.baseIndex i ≤ r.baseIndex j := by
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    · next q _ =>
      by_cases h : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
      · replace hr := hr.trans (dite_eq_left h)
        subst hr; exact fun i j h => P2129.count_mono _ h
      · replace hr := hr.trans (dite_eq_right h)
        subst hr; exact fun i => i.elim0
  exact key _ rfl

section lists
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M}

/-- The first outer base before the others does not change the row of base numbers. -/
theorem head_row (hm : ∀ i j, i ≤ j → r.baseIndex i ≤ r.baseIndex j) (lo hi : ℕ) (I : List (Fin r.length))
    (hI : I = (List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi) (q : Fin r.length → Bool) (hq : ∀ i, q i = true → r.baseIndex i = lo) :
    (I.filter q ++ I.filter fun i => !q i).map r.baseIndex = I.map r.baseIndex := by
  have h0 : (I.map r.baseIndex).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, hI]
    exact ((List.pairwise_lt_finRange _).imp fun {i j} (h : i < j) => hm i j h.le).filter _
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h') ?_ h0 ((List.filter_append_perm _ _).map _)
  rw [List.map_append, List.pairwise_append]
  have h1 := List.pairwise_map.1 h0
  refine ⟨List.pairwise_map.2 (h1.filter _), List.pairwise_map.2 (h1.filter _), ?_⟩
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  rw [hq i (List.mem_filter.1 hi).2]
  have h2 := (List.mem_filter.1 hj).1
  rw [hI] at h2
  exact (by simpa using (List.mem_filter.1 h2).2 : _ ∧ _).1

theorem flags_map {L : List (Fin r.length)} {f : Fin r.length → ST1.Flag n} (hf : ∀ i, r.flag i = some (f i)) : (L.filterMap r.flag).map (Sum.inl (β := TutteTriangle M)) = L.map fun i => .inl (f i) := by
  rw [show r.flag = some ∘ f from funext hf, List.filterMap_eq_map, List.map_map]; rfl
end lists

section piece
variable {x : PalmSample} {p : MosaicPiece x}

theorem places_eq (hr : IsRow p.request) : places p = (List.finRange p.panel.length).filter fun i =>
    (if ∃ a ε, p.request = .face a ε then 0 else p.outerStart) ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < if ∃ a ε, p.request = .face a ε then p.panel.outer else p.outerStop := by
  unfold places
  refine List.filter_congr fun i _ => ?_
  rcases hr with ⟨a, ε, h⟩ | ⟨a, ε, t, u, h⟩ | ⟨t, u, h⟩ <;> simp only [base, size, h, decide_eq_decide] <;> simp <;> omega

/-- **Sides of a slice**: the row of base numbers is that of `places`. -/
theorem ring_sides (hr : IsRow p.request) {f : Fin p.panel.length → ST1.Flag (ST4.size x.1)} (hf : ∀ i, p.panel.flag i = some (f i)) :
    ∃ L : List (Fin p.panel.length), P1856.rawSides p = L.map (fun i => .inl (f i)) ∧ (∀ i ∈ L, i ∈ places p) ∧ L.map p.panel.baseIndex = (places p).map p.panel.baseIndex := by
  have h0 := places_eq hr
  have old (h : P1856.rawSides p = ((places p).filterMap p.panel.flag).map Sum.inl) : ∃ L : List (Fin p.panel.length), P1856.rawSides p = L.map (fun i => .inl (f i)) ∧
      (∀ i ∈ L, i ∈ places p) ∧ L.map p.panel.baseIndex = (places p).map p.panel.baseIndex := ⟨places p, h.trans (flags_map hf), fun _ h => h, rfl⟩
  rcases hr with ⟨a, ε, h⟩ | ⟨a, ε, t, u, h⟩ | ⟨t, u, h⟩
  · refine old ?_
    rw [h0]; simp [P1856.rawSides, MosaicPiece.sides, RingPanel.sides, h]
  · refine old ?_
    rw [h0]; simp [P1856.rawSides, MosaicPiece.sides, RingPanel.sides, h]
  · have h1 : places p = (List.finRange p.panel.length).filter fun i => p.outerStart ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < p.outerStop := by
      rw [h0]; simp [h]
    have hm : ∀ i j, i ≤ j → p.panel.baseIndex i ≤ p.panel.baseIndex j := by
      have : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [h]
      rw [this]; exact central_mono x
    have h2 : P1856.rawSides p = P1856.headSides p := by simp only [P1856.rawSides, h]
    exact ⟨_, h2.trans (flags_map hf), fun i hi => h1 ▸ (List.filter_append_perm _ _).mem_iff.1 hi,
      (head_row hm p.outerStart p.outerStop _ rfl _ (by simp)).trans (by rw [h1])⟩

/-- The same for the corrected text. -/
theorem head_sides {t u} (h : p.request = .central t u) {f : Fin p.panel.length → ST1.Flag (ST4.size x.1)} (hf : ∀ i, p.panel.flag i = some (f i)) :
    ∃ L : List (Fin p.panel.length), P2128.headSides p = L.map (fun i => .inl (f i)) ∧ (∀ i ∈ L, i ∈ places p) ∧ L.map p.panel.baseIndex = (places p).map p.panel.baseIndex := by
  have h1 : places p = (List.finRange p.panel.length).filter fun i => p.outerStart ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < p.outerStop := by
    rw [places_eq (.inr (.inr ⟨t, u, h⟩))]; simp [h]
  have hm : ∀ i j, i ≤ j → p.panel.baseIndex i ≤ p.panel.baseIndex j := by
    have : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [h]
    rw [this]; exact central_mono x
  exact ⟨_, flags_map hf, fun i hi => h1 ▸ (List.filter_append_perm _ _).mem_iff.1 hi, (head_row hm p.outerStart p.outerStop _ rfl _ (by simp)).trans (by rw [h1])⟩

theorem sits_row (hr : IsRow p.request) {n l : ℕ} : Sits p n l ↔ ((places p).map p.panel.baseIndex)[n]? = some (base p + l) := by
  have : Sits p n l ↔ ∃ i, (places p)[n]? = some i ∧ p.panel.baseIndex i = base p + l := by
    rcases hr with ⟨a, ε, h⟩ | ⟨a, ε, t, u, h⟩ | ⟨t, u, h⟩ <;> simp only [Sits, h]
  rw [this, List.getElem?_map, Option.map_eq_some_iff]

theorem run_row (hr : IsRow p.request) (lo hi : ℕ) : run p lo hi = p.panel.slice (base p + lo) (base p + hi) := by
  rcases hr with ⟨a, ε, h⟩ | ⟨a, ε, t, u, h⟩ | ⟨t, u, h⟩ <;> simp only [run, base, h, Nat.zero_add]
end piece

/-- The panel of a ring piece of a scene. -/
theorem piece_ringed {S : Scene} (hF : S.Fit) {k i r} (H : Num S k i r) (hr : IsRow r) : ∃ φ, Ringed (pc S i r).panel φ := by
  rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩
  · obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF rfl
    rw [L.panel]; exact ⟨φ, L.ringed⟩
  · obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF rfl
    rw [L.panel]; exact ⟨φ, L.ringed⟩
  · exact P2129.central_ringed _
end CriticalFK.P2047
