import CriticalFK.P2181Core
import CriticalFK.P2181Vals

/-! P2204, part 1: the runs of the common labels of two interfaces, listed, with ends in a class of tame sequences and with a prescribed slope; the last label of each branch. Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2204
open I01 P965 P1645 P1647 P2181

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)}

/-- `P2181.runs_listed` with the class of the ends and with the given slope. -/
theorem listed (hP : Tendsto P atTop atTop) {K : (ℕ → ℤ) → Prop} (C : Cls K) (ht : ∀ y, K y → Tame P y) {σ : Bool} (hS : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, One (G j)) (h : Arcs3 K (sg σ) fun j => Meet (F j) (G j)) :
    ∃ (N : ℕ) (lo hi c : Fin N → ℕ → ℤ) (l r o : Fin N → ℝ), Listed P F G σ lo hi c l r o ∧ ∀ i, K (lo i) ∧ K (hi i) ∧ K (c i) := by
  obtain ⟨L, h1, h2⟩ := h
  let A := L.filter fun a => ∀ᶠ j in atTop, a.1 j < a.2.1 j
  have hA : ∀ a ∈ A, a ∈ L ∧ ∀ᶠ j in atTop, a.1 j < a.2.1 j := fun a ha => by simpa [A] using ha
  have hn : ∀ᶠ j in atTop, ∀ a ∈ L, a ∉ A → a.2.1 j ≤ a.1 j := by
    have : ∀ a ∈ L.toFinset, ∀ᶠ j in atTop, a ∉ A → a.2.1 j ≤ a.1 j := fun a ha => ?_
    · exact ((Finset.eventually_all _).2 this).mono fun j hj a ha => hj a (List.mem_toFinset.2 ha)
    have ha := List.mem_toFinset.1 ha
    rcases C.le (h1 a ha).2.1 (h1 a ha).1 with k | k
    · exact k.mono fun j hj _ => hj
    · exact .of_forall fun j hj => (hj (List.mem_filter.2 ⟨ha, decide_eq_true k⟩)).elim
  have at' : ∀ i : Fin A.length, A[i] ∈ A := fun i => List.getElem_mem i.2
  have key : ∀ᶠ j in atTop, ∀ d b : ℤ, Meet (F j) (G j) d b ↔ ∃ i : Fin A.length, A[i].1 j ≤ d ∧ d < A[i].2.1 j ∧ b = A[i].2.2 j + sg σ * d := by
    filter_upwards [h2, hn] with j a1 a2 d b
    rw [a1]
    constructor
    · rintro ⟨a, ha, h3, h4, h5⟩
      have : a ∈ A := by
        by_contra h0
        have := a2 a ha h0
        omega
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
      exact ⟨⟨i, hi⟩, h3, h4, h5⟩
    · rintro ⟨i, h3⟩; exact ⟨_, (hA _ (at' i)).1, h3⟩
  have al : ∀ᶠ j in atTop, ∀ i : Fin A.length, A[i].1 j < A[i].2.1 j := eventually_all.2 fun i => (hA _ (at' i)).2
  have hk : ∀ i : Fin A.length, K A[i].1 ∧ K A[i].2.1 ∧ K A[i].2.2 := fun i => h1 _ (hA _ (at' i)).1
  choose l hl using fun i : Fin A.length => (ht _ (hk i).1).limit hP
  choose r hr using fun i : Fin A.length => (ht _ (hk i).2.1).limit hP
  choose o ho using fun i : Fin A.length => (ht _ (hk i).2.2).limit hP
  have pos : ∀ᶠ j in atTop, ∀ i : Fin A.length, ∀ d : ℤ, A[i].1 j ≤ d → d < A[i].2.1 j → 0 ≤ d ∧ 0 ≤ A[i].2.2 j + sg σ * d := by
    filter_upwards [key] with j a1 i d h3 h4
    obtain ⟨v, d', b', -, -, h5, h6⟩ := (a1 d _).2 ⟨i, h3, h4, rfl⟩
    exact ⟨by rw [← h5]; positivity, by rw [← h6]; positivity⟩
  refine ⟨A.length, fun i => A[i].1, fun i => A[i].2.1, fun i => A[i].2.2, l, r, o, ⟨hS, hT, ?_, ?_, ?_, hl, hr, ho, fun i k => ?_,
    pat_fixed (fun i => C.sharp (C.sub (hk i).1 (hk i).2.1)) (fun i k => C.sharp (C.sub (hk i).2.2 (hk k).2.2)) (fun i k => C.sharp (C.sub (hk i).2.1 (hk k).2.1)) (fun i => C.sharp (hk i).2.2),
    fun i k => ?_⟩, hk⟩
  · filter_upwards [al, pos] with j a1 a2 i
    exact ⟨(a2 i _ le_rfl (a1 i)).1, a1 i⟩
  · filter_upwards [key] with j a1 d b
    rw [← meet_hit, a1]
  · filter_upwards [pos] with j a1 i d h3 h4 using (a1 i d h3 h4).2
  · rcases C.sharp (C.sub (hk i).2.2 (hk k).2.2) with ⟨d, hd⟩ | hd | hd
    · by_cases h0 : d = 0
      · exact .inl (hd.mono fun j hj => by have hj : A[i].2.2 j - A[k].2.2 j = d := hj; omega)
      · exact .inr (hd.mono fun j hj => by have hj : A[i].2.2 j - A[k].2.2 j = d := hj; omega)
    · exact .inr ((hd.eventually_gt_atTop 0).mono fun j hj => by omega)
    · exact .inr ((hd.eventually_lt_atBot 0).mono fun j hj => by omega)
  · exact (C.le (hk k).2.1 (hk i).2.1).symm

/-- A greatest member of a finite family of sequences, from some size on. -/
theorem top_mem {N : ℕ} {y : Fin N → ℕ → ℤ} (h : ∀ i k, (∀ᶠ j in atTop, y i j ≤ y k j) ∨ ∀ᶠ j in atTop, y k j ≤ y i j) (s : Finset (Fin N)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ᶠ j in atTop, ∀ k ∈ s, y k j ≤ y i j := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, .of_forall fun j k hk => by rw [Finset.mem_singleton.1 hk]⟩
  | cons a s ha hs ih =>
    obtain ⟨i, h1, h2⟩ := ih
    rcases h i a with h3 | h3
    · refine ⟨a, by simp, ?_⟩
      filter_upwards [h2, h3] with j a1 a2 k hk
      rcases Finset.mem_cons.1 hk with rfl | hk
      · exact le_rfl
      · exact (a1 k hk).trans a2
    · refine ⟨i, by simp [h1], ?_⟩
      filter_upwards [h2, h3] with j a1 a2 k hk
      rcases Finset.mem_cons.1 hk with rfl | hk
      · exact a2
      · exact a1 k hk

/-- The last position with the value v. -/
def lastOf (S T : List (ℕ × ℕ)) (σ : Bool) (v : ℤ) : ℕ :=
  ((S.filter fun a => ∃ b ∈ T, b.1 = a.1 ∧ (b.2 : ℤ) - sg σ * a.2 = v).map Prod.snd).foldr max 0

theorem foldr_max {l : List ℕ} {d : ℕ} (hd : d ∈ l) (h : ∀ e ∈ l, e ≤ d) : l.foldr max 0 = d := by
  have h1 : ∀ l : List ℕ, (∀ e ∈ l, e ≤ d) → l.foldr max 0 ≤ d := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => intro h; simp only [List.foldr_cons, max_le_iff]; exact ⟨h a (by simp), ih fun e he => h e (by simp [he])⟩
  have h2 : ∀ l : List ℕ, d ∈ l → d ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro h; simp only [List.foldr_cons, le_max_iff]
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl le_rfl
      · exact .inr (ih h)
  exact le_antisymm (h1 l h) (h2 l hd)

theorem lastOf_eq {S T : List (ℕ × ℕ)} {σ : Bool} {d b : ℕ} (h : Last S T σ d b) : lastOf S T σ (val σ d b) = d := by
  obtain ⟨⟨v, h1, h2⟩, h3⟩ := h
  refine foldr_max (List.mem_map.2 ⟨(v, d), List.mem_filter.2 ⟨h1, decide_eq_true ⟨(v, b), h2, rfl, rfl⟩⟩, rfl⟩) fun e he => ?_
  obtain ⟨⟨u, e⟩, he', rfl⟩ := List.mem_map.1 he
  obtain ⟨h4, h5⟩ := List.mem_filter.1 he'
  obtain ⟨b', h6, h7, h8⟩ := of_decide_eq_true h5
  exact h3 e b'.2 ⟨u, h4, by rw [show (u, b'.2) = b' from Prod.ext h7.symm rfl]; exact h6⟩ h8

theorem hit_val {S T : List (ℕ × ℕ)} {σ : Bool} {d b : ℕ} (hS : S.Pairwise fun a b => a.2 < b.2) (hT : One T) {b' : ℕ} (h : Hit S T d b) (h' : Hit S T d b') : val σ d b = val σ d b' := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨v', h3, h4⟩ := h'
  have : v = v' := congrArg Prod.fst (same_place hS h1 h3 rfl)
  subst this
  rw [hT _ _ _ h2 h4]

/-- **The last label and the first label of each branch.** -/
theorem ends {σ : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ} (R : Listed P F G σ lo hi c l r o) {K : (ℕ → ℤ) → Prop} (C : Cls K) (hK : ∀ i, K (lo i) ∧ K (hi i) ∧ K (c i)) (i : Fin N) :
    ∃ y z : ℕ → ℕ, K (fun j => y j) ∧ K (fun j => z j) ∧ ∀ᶠ j in atTop, z j ≤ lo i j ∧ hi i j ≤ y j + 1 ∧ (∃ b, Last (F j) (G j) σ (y j) b ∧ val σ (y j) b = c i j) ∧
      (∃ b, Hit (F j) (G j) (z j) b ∧ val σ (z j) b = c i j) ∧ ∀ d b, Hit (F j) (G j) d b → val σ d b = c i j → z j ≤ d ∧ d ≤ y j := by
  let s : Finset (Fin N) := Finset.univ.filter fun k => ∀ᶠ j in atTop, c k j = c i j
  have hs : i ∈ s := by simp [s]
  have hs1 : ∀ᶠ j in atTop, ∀ k, c k j = c i j ↔ k ∈ s := by
    refine eventually_all.2 fun k => ?_
    rcases R.tell k i with h | h
    · exact h.mono fun j hj => iff_of_true hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine h.mono fun j hj => iff_of_false hj fun h1 => ?_
      have h1 : ∀ᶠ j in atTop, c k j = c i j := by simpa [s] using h1
      obtain ⟨j, a, b⟩ := (h1.and h).exists; exact b a
  obtain ⟨a, ha, hmax⟩ := top_mem (y := hi) (fun i k => by
    rcases C.le (hK i).2.1 (hK k).2.1 with h | h
    · exact .inl h
    · exact .inr (h.mono fun j hj => hj.le)) s ⟨i, hs⟩
  obtain ⟨e, he, hmin⟩ := top_mem (y := fun i j => - lo i j) (fun i k => by
    rcases C.le (C.neg (hK i).1) (C.neg (hK k).1) with h | h
    · exact .inl h
    · exact .inr (h.mono fun j hj => hj.le)) s ⟨i, hs⟩
  refine ⟨fun j => (hi a j - 1).toNat, fun j => (lo e j).toNat, C.congr (C.addc (hK a).2.1 (-1)) ?_, C.congr (hK e).1 ?_, ?_⟩
  · filter_upwards [R.alive] with j h; have := h a; omega
  · filter_upwards [R.alive] with j h; have := h e; omega
  filter_upwards [R.alive, R.hit, R.nat, hs1, hmax, hmin] with j a1 a2 a3 a4 a5 a6
  have b1 := a1 a
  have b2 := a1 e
  have b3 := a5 i hs
  have b4 := a6 i hs
  have e1 : (((hi a j - 1).toNat : ℕ) : ℤ) = hi a j - 1 := Int.toNat_of_nonneg (by omega)
  have e2 : (((lo e j).toNat : ℕ) : ℤ) = lo e j := Int.toNat_of_nonneg (by omega)
  have bd : ∀ d b, Hit (F j) (G j) d b → val σ d b = c i j → (lo e j).toNat ≤ d ∧ d ≤ (hi a j - 1).toNat := by
    intro d b h1 h2
    obtain ⟨k, k1, k2, k3⟩ := (a2 d b).1 h1
    have hk : k ∈ s := (a4 k).1 (by rw [← h2, P2181.val, k3]; ring)
    have k4 := a5 k hk
    have k5 := a6 k hk
    omega
  have mk : ∀ k ∈ s, ∀ d : ℕ, lo k j ≤ d → (d : ℤ) < hi k j → ∃ b, Hit (F j) (G j) d b ∧ val σ d b = c i j := by
    intro k hk d h1 h2
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a3 k d h1 h2)
    exact ⟨b, (a2 d b).2 ⟨k, h1, h2, hb.symm⟩, by rw [← (a4 k).2 hk, P2181.val]; omega⟩
  obtain ⟨b, h1, h2⟩ := mk a ha _ (by rw [e1]; omega) (by rw [e1]; omega)
  exact ⟨by omega, by omega, ⟨b, ⟨h1, fun d' c' h3 h4 => (bd d' c' h3 (h4.trans h2)).2⟩, h2⟩, mk e he _ (by rw [e2]) (by rw [e2]; omega), bd⟩

end CriticalFK.P2204
