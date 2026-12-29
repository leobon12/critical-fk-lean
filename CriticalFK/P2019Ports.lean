import CriticalFK.P2019Lists

/-! P2019. The signature of the ends does not see a target which moves by one slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01

def endsOf (a : List ℕ) : List ℕ := a.head?.toList ++ a.getLast?.toList

/-- The named ends. -/
def named {κ : Type*} (Q : List κ) (f : κ → List ℕ) : List ℕ := ((Q.map f).flatMap endsOf).dedup

theorem mem_named {κ : Type*} {Q : List κ} {f : κ → List ℕ} {z : ℕ} : z ∈ named Q f ↔ ∃ q ∈ Q, z ∈ endsOf (f q) := by
  simp [named]

section sig
variable {κ : Type*} {Q : List κ} {f f' : κ → List ℕ} {φ : ℕ → ℕ}

theorem named_map (hφ : Function.Injective φ) (h1 : ∀ q ∈ Q, endsOf (f' q) = (endsOf (f q)).map φ) : named Q f' = (named Q f).map φ := by
  unfold named
  rw [← List.dedup_map_of_injective hφ, List.map_flatMap, List.flatMap_map, List.flatMap_map]
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.map_congr_left h1

theorem idxOf_map' (hφ : Function.Injective φ) (l : List ℕ) (z : ℕ) : (l.map φ).idxOf (φ z) = l.idxOf z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a = z
    · subst e; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ (fun h => e (hφ h)), ih]

theorem signature_move (hφ : Function.Injective φ) (h1 : ∀ q ∈ Q, endsOf (f' q) = (endsOf (f q)).map φ)
    (h2 : ∀ q ∈ Q, (f' q).filter (· ∈ named Q f') = ((f q).filter (· ∈ named Q f)).map φ) :
    portSignature (Q.map f') = portSignature (Q.map f) := by
  have e : ∀ g : κ → List ℕ, portSignature (Q.map g) = Q.map fun q => (named Q g).map fun z =>
      if z ∈ (g q).filter (· ∈ named Q g) then some (((g q).filter (· ∈ named Q g)).idxOf z) else none := by
    intro g; unfold portSignature; rw [List.map_map]; rfl
  rw [e, e]
  refine List.map_congr_left fun q hq => ?_
  rw [h2 q hq]
  conv_lhs => rw [named_map hφ h1]
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp, List.mem_map_of_injective hφ, idxOf_map' hφ]
end sig

/-- How a list of labels may change when the target moves from u to v; y is the slot after v. -/
inductive Move (u v y : ℕ) : List ℕ → List ℕ → Prop
  | off {A} : u ∉ A → v ∉ A → y ∉ A → Move u v y A A
  | up {A B} : (A ++ u :: v :: y :: B).Nodup → A ≠ [] → B ≠ [] → Move u v y (A ++ u :: v :: y :: B) (A ++ u :: v :: y :: B)
  | down {A B} : (A ++ y :: v :: u :: B).Nodup → A ≠ [] → B ≠ [] → Move u v y (A ++ y :: v :: u :: B) (A ++ y :: v :: u :: B)
  | here {A} : (A ++ [u, v, y]).Nodup → A ≠ [] → Move u v y (A ++ [u]) (A ++ [u, v])
  | there {A} : (A ++ [y, v, u]).Nodup → A ≠ [] → Move u v y (A ++ [y, v]) (A ++ [y])

section turn
variable {u v y : ℕ}

def turn (u v y z : ℕ) : ℕ := if z = u then v else if z = v then y else if z = y then u else z

theorem turn_inj (h1 : u ≠ v) (h2 : u ≠ y) (h3 : v ≠ y) : Function.Injective (turn u v y) := by
  intro a b h
  unfold turn at h
  split_ifs at h <;> simp_all

theorem turn_off {z : ℕ} (h1 : z ≠ u) (h2 : z ≠ v) (h3 : z ≠ y) : turn u v y z = z := by simp [turn, h1, h2, h3]

theorem ends_two {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ []) : ∃ a ∈ A, ∃ b ∈ B, ∀ M, endsOf (A ++ M ++ B) = [a, b] := by
  refine ⟨A.head hA, List.head_mem _, B.getLast hB, List.getLast_mem _, fun M => ?_⟩
  unfold endsOf
  rw [List.append_assoc, List.head?_append_of_ne_nil _ hA, List.head?_eq_some_head hA, ← List.append_assoc, List.getLast?_append_of_ne_nil _ hB,
    List.getLast?_eq_some_getLast hB]
  rfl

theorem off_of {A B : List ℕ} {a b c : ℕ} (h : (A ++ a :: b :: c :: B).Nodup) :
    (∀ z ∈ A, z ≠ a ∧ z ≠ b ∧ z ≠ c) ∧ (∀ z ∈ B, z ≠ a ∧ z ≠ b ∧ z ≠ c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h
  simp only [List.nodup_cons, List.mem_cons, not_or] at h2
  obtain ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, k6, -⟩ := h2
  refine ⟨fun z hz => ⟨h3 z hz _ (by simp), h3 z hz _ (by simp), h3 z hz _ (by simp)⟩, fun z hz => ⟨?_, ?_, ?_⟩, k1, k2, k4⟩ <;> rintro rfl
  · exact k3 hz
  · exact k5 hz
  · exact k6 hz

theorem Move.distinct {A A' : List ℕ} (h : Move u v y A A') : (u ∉ A ∧ v ∉ A ∧ y ∉ A) ∨ (u ≠ v ∧ u ≠ y ∧ v ≠ y) := by
  cases h with
  | off h1 h2 h3 => exact .inl ⟨h1, h2, h3⟩
  | up h _ _ => exact .inr (off_of h).2.2
  | down h _ _ => obtain ⟨a, b, c⟩ := (off_of h).2.2; exact .inr ⟨c.symm, b.symm, a.symm⟩
  | here h _ => exact .inr (off_of h).2.2
  | there h _ => obtain ⟨a, b, c⟩ := (off_of h).2.2; exact .inr ⟨c.symm, b.symm, a.symm⟩

variable (h1 : u ≠ v) (h2 : u ≠ y) (h3 : v ≠ y)
include h1 h2 h3

theorem Move.ends {A A' : List ℕ} (h : Move u v y A A') : endsOf A' = (endsOf A).map (turn u v y) ∧ y ∉ endsOf A := by
  have tu : turn u v y u = v := by simp [turn]
  have tv : turn u v y v = y := by simp [turn, h1.symm]
  cases h with
  | off k1 k2 k3 =>
    have hm : ∀ z ∈ endsOf A, z ∈ A := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_of_mem_head? (by simpa using hz)
      · exact List.mem_of_mem_getLast? (by simpa using hz)
    refine ⟨?_, fun h => k3 (hm _ h)⟩
    conv_lhs => rw [← List.map_id (endsOf A)]
    refine List.map_congr_left fun z hz => (turn_off ?_ ?_ ?_).symm <;> rintro rfl
    · exact k1 (hm _ hz)
    · exact k2 (hm _ hz)
    · exact k3 (hm _ hz)
  | @up A B h hA hB =>
    obtain ⟨a, ha, b, hb, e⟩ := ends_two hA hB
    obtain ⟨o1, o2, -⟩ := off_of h
    have e := e [u, v, y]
    rw [List.append_assoc] at e
    change endsOf (A ++ u :: v :: y :: B) = _ at e
    rw [e]
    obtain ⟨p1, p2, p3⟩ := o1 a ha
    obtain ⟨q1, q2, q3⟩ := o2 b hb
    simp [turn_off p1 p2 p3, turn_off q1 q2 q3, p3.symm, q3.symm]
  | @down A B h hA hB =>
    obtain ⟨a, ha, b, hb, e⟩ := ends_two hA hB
    obtain ⟨o1, o2, -⟩ := off_of h
    have e := e [y, v, u]
    rw [List.append_assoc] at e
    change endsOf (A ++ y :: v :: u :: B) = _ at e
    rw [e]
    obtain ⟨p1, p2, p3⟩ := o1 a ha
    obtain ⟨q1, q2, q3⟩ := o2 b hb
    simp [turn_off p3 p2 p1, turn_off q3 q2 q1, p1.symm, q1.symm]
  | @here A h hA =>
    obtain ⟨o1, -⟩ := off_of h
    obtain ⟨a, ha, b, hb, e⟩ := ends_two hA (List.cons_ne_nil u [])
    obtain ⟨a', ha', b', hb', e'⟩ := ends_two hA (List.cons_ne_nil v [])
    obtain rfl := List.mem_singleton.1 hb
    obtain rfl := List.mem_singleton.1 hb'
    have e := e []
    have e1 := e' []
    have e' := e' [b]
    simp only [List.append_nil, List.append_assoc, List.singleton_append] at e e' e1
    have haa : a = a' := by
      have g1 := congrArg List.head? e
      have g2 := congrArg List.head? e'
      unfold endsOf at g1 g2
      rw [List.head?_append_of_ne_nil _ hA] at g1 g2
      rw [List.head?_eq_some_head hA] at g1 g2
      simp at g1 g2
      exact g1.symm.trans g2
    subst haa
    obtain ⟨p1, p2, p3⟩ := o1 a ha
    rw [e, e']
    simp [turn_off p1 p2 p3, tu, p3.symm, h2.symm]
  | @there A h hA =>
    obtain ⟨o1, -⟩ := off_of h
    obtain ⟨a, ha, b, hb, e⟩ := ends_two hA (List.cons_ne_nil v [])
    obtain ⟨a', ha', b', hb', e'⟩ := ends_two hA (List.cons_ne_nil y [])
    obtain rfl := List.mem_singleton.1 hb
    obtain rfl := List.mem_singleton.1 hb'
    have e := e [b']
    have e' := e' []
    simp only [List.append_nil, List.append_assoc, List.singleton_append] at e e'
    have haa : a = a' := by
      have g1 := congrArg List.head? e
      have g2 := congrArg List.head? e'
      unfold endsOf at g1 g2
      rw [List.head?_append_of_ne_nil _ hA] at g1 g2
      rw [List.head?_eq_some_head hA] at g1 g2
      simp at g1 g2
      exact g1.symm.trans g2
    subst haa
    obtain ⟨p1, p2, p3⟩ := o1 a ha
    rw [e, e']
    simp [turn_off p3 p2 p1, tv, p1.symm, h3.symm]

/-- The named entries move along. -/
theorem Move.entries {A A' : List ℕ} (h : Move u v y A A') {E E' : List ℕ} (hE : E' = E.map (turn u v y)) (hy : y ∉ E) :
    A'.filter (· ∈ E') = (A.filter (· ∈ E)).map (turn u v y) := by
  have hi := turn_inj h1 h2 h3
  have tu : turn u v y u = v := by simp [turn]
  have tv : turn u v y v = y := by simp [turn, h1.symm]
  have ty : turn u v y y = u := by simp [turn, h2.symm, h3.symm]
  have im : ∀ {z w}, turn u v y z = w → (w ∈ E' ↔ z ∈ E) := by
    rintro z _ rfl; rw [hE]; exact List.mem_map_of_injective hi
  have mv := im tu
  have my := im tv
  have mu : u ∉ E' := fun h => hy ((im ty).1 h)
  have off : ∀ B : List ℕ, (∀ z ∈ B, z ≠ u ∧ z ≠ v ∧ z ≠ y) → B.filter (· ∈ E') = (B.filter (· ∈ E)).map (turn u v y) := by
    intro B hB
    have e : B.filter (· ∈ E') = B.filter (· ∈ E) := by
      refine List.filter_congr fun z hz => ?_
      obtain ⟨p1, p2, p3⟩ := hB z hz
      have := im (turn_off p1 p2 p3)
      simp [this]
    rw [e]
    conv_lhs => rw [← List.map_id (B.filter _)]
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨p1, p2, p3⟩ := hB z (List.mem_filter.1 hz).1
    exact (turn_off p1 p2 p3).symm
  cases h with
  | off k1 k2 k3 => exact off _ fun z hz => ⟨by rintro rfl; exact k1 hz, by rintro rfl; exact k2 hz, by rintro rfl; exact k3 hz⟩
  | @up A B h hA hB =>
    obtain ⟨o1, o2, -⟩ := off_of h
    rw [List.filter_append, List.filter_append, List.map_append, off A o1]
    congr 1
    by_cases a1 : u ∈ E <;> by_cases a2 : v ∈ E <;> simp [mv, my, mu, hy, a1, a2, tu, tv, off B o2]
  | @down A B h hA hB =>
    obtain ⟨o1, o2, -⟩ := off_of h
    rw [List.filter_append, List.filter_append, List.map_append, off A fun z hz => ⟨(o1 z hz).2.2, (o1 z hz).2.1, (o1 z hz).1⟩]
    congr 1
    have := off B fun z hz => ⟨(o2 z hz).2.2, (o2 z hz).2.1, (o2 z hz).1⟩
    by_cases a1 : u ∈ E <;> by_cases a2 : v ∈ E <;> simp [mv, my, mu, hy, a1, a2, tu, tv, this]
  | @here A h hA =>
    obtain ⟨o1, -⟩ := off_of h
    rw [List.filter_append, List.filter_append, List.map_append, off A o1]
    congr 1
    by_cases a1 : u ∈ E <;> simp [mv, mu, a1, tu]
  | @there A h hA =>
    obtain ⟨o1, -⟩ := off_of h
    rw [List.filter_append, List.filter_append, List.map_append, off A fun z hz => ⟨(o1 z hz).2.2, (o1 z hz).2.1, (o1 z hz).1⟩]
    congr 1
    by_cases a2 : v ∈ E <;> simp [my, hy, a2, tv]
end turn

/-- **The signature does not change.** -/
theorem signature_same {κ : Type*} {Q : List κ} {f f' : κ → List ℕ} {u v y : ℕ} (h1 : u ≠ v) (h2 : u ≠ y) (h3 : v ≠ y)
    (h : ∀ q ∈ Q, Move u v y (f q) (f' q)) : portSignature (Q.map f') = portSignature (Q.map f) := by
  have hi := turn_inj h1 h2 h3
  have k1 := fun q hq => ((h q hq).ends h1 h2 h3).1
  refine signature_move hi k1 fun q hq => (h q hq).entries h1 h2 h3 (named_map hi k1) fun hm => ?_
  obtain ⟨q', hq', hz⟩ := mem_named.1 hm
  exact ((h q' hq').ends h1 h2 h3).2 hz

end CriticalFK.P2019
