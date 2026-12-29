import CriticalFK.P1662Lists
import CriticalFK.P1662Sym

/-! P1662: eligible zone and target list of a piece, read from the labels of its boundary. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1662
open I01 S48 P842 P957

/-- Original number of the slot named by entry `j`. -/
def named (k ρ : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℕ := (slot k (r j) + ρ) % k

/-- Positions of the piece with an eligible original slot. -/
def zone (L : List ℕ) (Z : Set ℕ) : Set ℕ := {i | ∃ q ∈ Z, L[i]? = some (q + 1)}

def Good (k ρ : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (L : List ℕ) (j : ℕ) : Prop := named k ρ r j ∈ Z ∧ named k ρ r j + 1 ∈ L

def ent (k ρ : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (L : List ℕ) (m : ℕ) : ℕ :=
  L.idxOf (named k ρ r (Nat.nth (Good k ρ Z r L) m) + 1)

/-- Labels on the boundary of a piece: old slots are below `k` and occur once. -/
structure Labels (k : ℕ) (L : List ℕ) : Prop where
  lt : ∀ q, q + 1 ∈ L → q < k
  once : ∀ (q i j : ℕ), L[i]? = some (q + 1) → L[j]? = some (q + 1) → i = j

theorem named_often {k ρ q : ℕ} (hq : q < k) {r : ℕ → ℝ} (hr : DenseList r) : {j | named k ρ r j = q}.Infinite := by
  have hk : 0 < k := by omega
  let q' : Fin k := ⟨(q + (k - ρ % k)) % k,Nat.mod_lt _ hk⟩
  refine (hr k q').mono fun j hj => ?_
  have hj : cyclicSlot k (r j) = some q' := hj
  change (slot k (r j) + ρ) % k = q
  rw [slot_of_cyclic hj]
  change ((q + (k - ρ % k)) % k + ρ) % k = q
  have h1 := Nat.mod_lt ρ hk
  have h2 := Nat.div_add_mod ρ k
  rw [Nat.mod_add_mod]
  have h3 := Nat.mul_add k (ρ / k) 1
  rw [show q + (k - ρ % k) + ρ = q + k * (ρ / k + 1) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]

theorem good_often {k ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r) {L : List ℕ} (hL : Labels k L)
    (hn : (zone L Z).Nonempty) : (Set.ofPred (Good k ρ Z r L)).Infinite := by
  obtain ⟨i,q,hq,hi⟩ := hn
  have hm := List.mem_of_getElem? hi
  refine (named_often (ρ := ρ) (hL.lt q hm) hr).mono fun j hj => ?_
  have hj : named k ρ r j = q := hj
  exact ⟨hj ▸ hq,by rw [hj]; exact hm⟩

theorem ent_get {k ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r) {L : List ℕ} (hL : Labels k L)
    (hn : (zone L Z).Nonempty) (m : ℕ) : named k ρ r (Nat.nth (Good k ρ Z r L) m) ∈ Z ∧
      L[ent k ρ Z r L m]? = some (named k ρ r (Nat.nth (Good k ρ Z r L) m) + 1) := by
  have h : Good k ρ Z r L (Nat.nth (Good k ρ Z r L) m) := Nat.nth_mem_of_infinite (good_often hr hL hn) m
  exact ⟨h.1,List.getElem?_idxOf h.2⟩

/-- The list of the piece. -/
theorem zone_list {k ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r) {L : List ℕ} (hL : Labels k L)
    (hn : (zone L Z).Nonempty) : ∃ r' : ℕ → ℝ, DenseList r' ∧
      ∀ m, slot L.length (r' (Nat.nth (fun j => slot L.length (r' j) ∈ zone L Z) m)) = ent k ρ Z r L m := by
  have hlt : ∀ i ∈ zone L Z, i < L.length := fun i ⟨q,_,hi⟩ => (List.getElem?_eq_some_iff.1 hi).1
  have he (m : ℕ) : ent k ρ Z r L m ∈ zone L Z := ⟨_,(ent_get hr hL hn m).1,(ent_get hr hL hn m).2⟩
  have hinf : ∀ i ∈ zone L Z, {m | ent k ρ Z r L m = i}.Infinite := by
    intro i hi
    obtain ⟨q,hq,hi⟩ := hi
    have hm := List.mem_of_getElem? hi
    have hinf := good_often (ρ := ρ) hr hL ⟨i,q,hq,hi⟩
    have h2 : {j | named k ρ r j = q} ⊆ Nat.nth (Good k ρ Z r L) '' {m | ent k ρ Z r L m = i} := by
      intro j hj
      have hj : named k ρ r j = q := hj
      have hg : Good k ρ Z r L j := ⟨hj ▸ hq,by rw [hj]; exact hm⟩
      have hr' : j ∈ Set.range (Nat.nth (Good k ρ Z r L)) := by
        rw [Nat.range_nth_of_infinite hinf]; exact hg
      obtain ⟨m,rfl⟩ := hr'
      refine ⟨m,?_,rfl⟩
      have h3 := (ent_get (ρ := ρ) hr hL ⟨i,q,hq,hi⟩ m).2
      rw [hj] at h3
      exact hL.once q _ _ h3 hi
    intro hf
    exact (named_often (ρ := ρ) (hL.lt q hm) hr) ((hf.image _).subset h2)
  obtain ⟨r',h1,-,h3⟩ := exists_list hlt he hinf
  exact ⟨r',h1,h3⟩

theorem dense_exists : ∃ r, DenseList r := by
  obtain ⟨r,h,-⟩ := exists_list (p := 1) (E := {0}) (by simp) (e := fun _ => 0) (by simp)
    (by rintro i rfl; simpa using Set.infinite_univ)
  exact ⟨r,h⟩

def listOf (k ρ : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (L : List ℕ) : ℕ → ℝ :=
  if h : ∃ r' : ℕ → ℝ, DenseList r' ∧
      ∀ m, slot L.length (r' (Nat.nth (fun j => slot L.length (r' j) ∈ zone L Z) m)) = ent k ρ Z r L m
  then h.choose else dense_exists.choose

theorem listOf_dense (k ρ : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (L : List ℕ) : DenseList (listOf k ρ Z r L) := by
  unfold listOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact dense_exists.choose_spec

theorem listOf_spec {k ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r) {L : List ℕ} (hL : Labels k L)
    (hn : (zone L Z).Nonempty) (m : ℕ) :
    slot L.length (listOf k ρ Z r L (Nat.nth (fun j => slot L.length (listOf k ρ Z r L j) ∈ zone L Z) m)) =
      ent k ρ Z r L m := by
  have h := zone_list (ρ := ρ) hr hL hn
  unfold listOf
  simp only [dite_eq_left h]
  exact h.choose_spec.2 m

/-- The labels of a duplicate-free list. -/
theorem labels_map {rim B : List ℕ} (hB : B.Nodup) : Labels rim.length (B.map (lab rim)) := by
  constructor
  · intro q hq
    obtain ⟨v,-,hv⟩ := List.mem_map.1 hq
    exact (List.getElem?_eq_some_iff.1 (lab_eq.1 hv).1).1
  · intro q i j hi hj
    rw [List.getElem?_map,Option.map_eq_some_iff] at hi hj
    obtain ⟨v,hv,h1⟩ := hi
    obtain ⟨v',hv',h2⟩ := hj
    have h := Option.some.inj ((lab_eq.1 h1).1.symm.trans (lab_eq.1 h2).1)
    subst h
    obtain ⟨h3,h4⟩ := List.getElem?_eq_some_iff.1 hv
    obtain ⟨h5,h6⟩ := List.getElem?_eq_some_iff.1 hv'
    exact (hB.getElem_inj_iff).1 (h4.trans h6.symm)

end CriticalFK.P1662
