import CriticalFK.P2067Defs

/-! P2067, selectors. A mosaic address names at most one caller of the tree (`TreeName.unique`). If the callers of a tree v have partners in v' (`Partners`), then the addresses which name them have new addresses `recode ℓ [] A`
which name the partners, with the same colours and the same incidences: the new cutoffs of the letters below one address are different rational numbers. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-- What is used of a tree. -/
structure TreeFine (v : SurfaceInput) : Prop where
  apart : ∀ a i i' k k' τ, BornAt v a i k τ → BornAt v a i' k' τ → i = i'
  once : ∀ a i k k' τ τ', BornAt v a i k τ → BornAt v a i k' τ' → τ = τ'
  big : ∀ a (ε : ℝ), 0 < ε → {i | ∃ c, nodeAt v (kid a i) = some c ∧ ε < perimOf c}.Finite
  live : ∀ a, ∃ p, nodeAt v a = some p ∧ 0 < lifeOf p ∧ 0 < perimOf p

/-- Unit of the cutoffs in addresses. -/
def unitOf (v : SurfaceInput) : ℝ := ((nodeAt v []).map perimOf).getD 0

theorem TreeFine.unit {v : SurfaceInput} (F : TreeFine v) : 0 < unitOf v := by
  obtain ⟨p,h1,-,h2⟩ := F.live []
  unfold unitOf; rw [h1]; exact h2

variable {v v' : SurfaceInput}

/-- The earlier children which a cutoff counts are finitely many. -/
theorem early_finite (F : TreeFine v) {a : S12.Address} {face : Bool} {cut : ℝ} (hc : 0 < cut) (τ : ℝ≥0) :
    {i' | ∃ τ' < τ, ∃ k c, BornAt v a i' k τ' ∧ nodeAt v (kid a i') = some c ∧ c.2.1 = face ∧ cut < perimOf c}.Finite :=
  (F.big a cut hc).subset fun i h => by
    obtain ⟨_,_,_,c,_,h1,_,h2⟩ := h
    exact ⟨c,h1,h2⟩

theorem picks_unique (F : TreeFine v) {a : S12.Address} {face : Bool} {cut : ℝ} (hc : 0 < cut) {rank i i' : ℕ} (h : Picks v a face cut rank i) (h' : Picks v a face cut rank i') : i = i' := by
  obtain ⟨τ,⟨k,c,b1,b2,b3,b4⟩,h2⟩ := h
  obtain ⟨τ',⟨k',c',b1',b2',b3',b4'⟩,h2'⟩ := h'
  have key : ∀ {τ τ' : ℝ≥0} {i k c}, BornAt v a i k τ → nodeAt v (kid a i) = some c → c.2.1 = face → cut < perimOf c → τ < τ' →
      {i' | ∃ τ' < τ, ∃ k c, BornAt v a i' k τ' ∧ nodeAt v (kid a i') = some c ∧ c.2.1 = face ∧ cut < perimOf c}.encard = rank →
      {i' | ∃ τ'' < τ', ∃ k c, BornAt v a i' k τ'' ∧ nodeAt v (kid a i') = some c ∧ c.2.1 = face ∧ cut < perimOf c}.encard = rank → False := by
    intro τ τ' i k c q1 q2 q3 q4 hlt e e'
    have hs : {i' | ∃ τ' < τ, ∃ k c, BornAt v a i' k τ' ∧ nodeAt v (kid a i') = some c ∧ c.2.1 = face ∧ cut < perimOf c} ⊂
        {i' | ∃ τ'' < τ', ∃ k c, BornAt v a i' k τ'' ∧ nodeAt v (kid a i') = some c ∧ c.2.1 = face ∧ cut < perimOf c} := by
      refine (ssubset_iff_of_subset (by rintro j ⟨σ,h1,h2⟩; exact ⟨σ,h1.trans hlt,h2⟩)).2 ⟨i,⟨τ,hlt,k,c,q1,q2,q3,q4⟩,?_⟩
      rintro ⟨σ,h1,k',c',h2,-⟩
      exact h1.ne (F.once a i _ _ _ _ h2 q1)
    have := (early_finite (v := v) (face := face) F hc τ).encard_lt_encard hs
    rw [e,e'] at this
    exact lt_irrefl _ this
  rcases lt_trichotomy τ τ' with h | h | h
  · exact (key b1 b2 b3 b4 h h2 h2').elim
  · subst h; exact F.apart a i i' k k' τ b1 b1'
  · exact (key b1' b2' b3' b4' h h2' h2).elim

/-- A born child with the right sign, larger than the cutoff, has a rank. -/
theorem pick_exists (F : TreeFine v) {a : S12.Address} {cut : ℝ} (hc : 0 < cut) {n k τ c} (hb : BornAt v a n k τ) (h1 : nodeAt v (kid a n) = some c) (h2 : cut < perimOf c) :
    ∃ rank, Picks v a c.2.1 cut rank n := by
  have h := early_finite (face := c.2.1) (a := a) F hc τ
  exact ⟨_,τ,⟨k,c,hb,h1,rfl,h2⟩,h.encard_eq_coe_toFinset_card⟩

/-! Names of callers, letter by letter. -/

/-- The letter i names the child b of a. -/
def Step (v : SurfaceInput) (a : S12.Address) (i : ℕ) (b : S12.Address) : Prop :=
  ∃ face, ∃ κ : ℚ, ∃ rank n, Encodable.decode (α := Bool × ℚ × ℕ) i = some (face,κ,rank) ∧ 0 < κ ∧ Picks v a face (κ * unitOf v) rank n ∧ b = kid a n

theorem Step.unique (F : TreeFine v) {a : S12.Address} {i : ℕ} {b b' : S12.Address} (h : Step v a i b) (h' : Step v a i b') : b = b' := by
  obtain ⟨face,κ,rank,n,h1,h2,h3,rfl⟩ := h
  obtain ⟨face',κ',rank',n',h1',h2',h3',rfl⟩ := h'
  cases h1.symm.trans h1'
  rw [picks_unique F (mul_pos (by exact_mod_cast h2) F.unit) h3 h3']

theorem follows_cons {a : S12.Address} {i : ℕ} {l b : S12.Address} : Follows v (unitOf v) a (i :: l) b ↔ ∃ c, Step v a i c ∧ Follows v (unitOf v) c l b := by
  constructor
  · rintro ⟨face,κ,rank,n,h1,h2,h3,h4⟩; exact ⟨_,⟨face,κ,rank,n,h1,h2,h3,rfl⟩,h4⟩
  · rintro ⟨_,⟨face,κ,rank,n,h1,h2,h3,rfl⟩,h4⟩; exact ⟨face,κ,rank,n,h1,h2,h3,h4⟩

theorem follows_snoc {i : ℕ} {b : S12.Address} : ∀ {l a : S12.Address}, Follows v (unitOf v) a (l ++ [i]) b ↔ ∃ c, Follows v (unitOf v) a l c ∧ Step v c i b
  | [], a => by
    rw [List.nil_append, follows_cons]
    exact ⟨fun ⟨c,h1,h2⟩ => ⟨a,rfl,(show b = c from h2) ▸ h1⟩,fun ⟨c,h1,h2⟩ => ⟨b,(show c = a from h1) ▸ h2,rfl⟩⟩
  | j :: l, a => by
    rw [List.cons_append, follows_cons]
    simp only [follows_snoc (l := l), follows_cons]
    exact ⟨fun ⟨c,h1,d,h2,h3⟩ => ⟨d,⟨c,h1,h2⟩,h3⟩,fun ⟨d,⟨c,h1,h2⟩,h3⟩ => ⟨c,h1,d,h2,h3⟩⟩

/-- The letter i after the mosaic address A, whose caller is c, names b. At the empty address the letter 0 names the red root, and the others are shifted. -/
def Letter (v : SurfaceInput) (A c : S12.Address) (i : ℕ) (b : S12.Address) : Prop :=
  if A = [] then match i with | 0 => b = [0] | i + 1 => Step v [] i b else Step v c i b

theorem name_nil {b : S12.Address} : TreeName v [] b ↔ b = [] := Iff.rfl

theorem name_snoc {A : S12.Address} {i : ℕ} {b : S12.Address} : TreeName v (A ++ [i]) b ↔ ∃ c, TreeName v A c ∧ Letter v A c i b := by
  cases A with
  | nil =>
    simp only [List.nil_append, name_nil, exists_eq_left, Letter, ite_true]
    cases i with
    | zero => exact Iff.rfl
    | succ i => 
      show Follows v (unitOf v) [] ([] ++ [i]) b ↔ _
      rw [follows_snoc]
      exact ⟨fun ⟨c,h1,h2⟩ => (show c = [] from h1) ▸ h2,fun h => ⟨[],rfl,h⟩⟩
  | cons j A =>
    simp only [Letter, List.cons_append, reduceCtorEq, ite_false]
    cases j with
    | zero => exact follows_snoc
    | succ j => exact follows_snoc (l := j :: A)

theorem name_unique (F : TreeFine v) (A : S12.Address) : ∀ {b b' : S12.Address}, TreeName v A b → TreeName v A b' → b = b' := by
  induction A using List.reverseRecOn with
  | nil => exact fun h h' => (name_nil.1 h).trans (name_nil.1 h').symm
  | append_singleton A i ih =>
    intro b b' h h'
    obtain ⟨c,h1,h2⟩ := name_snoc.1 h
    obtain ⟨c',h1',h2'⟩ := name_snoc.1 h'
    obtain rfl := ih h1 h1'
    unfold Letter at h2 h2'
    split_ifs at h2 h2' with hA
    · cases i with
      | zero => exact h2.trans h2'.symm
      | succ i => exact Step.unique F h2 h2'
    · exact Step.unique F h2 h2'

/-! New letters. -/

/-- Replace every letter i after the address A by ℓ A i. -/
def recode (ℓ : S12.Address → ℕ → ℕ) : S12.Address → S12.Address → S12.Address
  | _, [] => []
  | A, i :: l => ℓ A i :: recode ℓ (A ++ [i]) l

variable {ℓ : S12.Address → ℕ → ℕ}

theorem recode_length : ∀ (l A : S12.Address), (recode ℓ A l).length = l.length
  | [], _ => rfl
  | i :: l, A => congrArg (· + 1) (recode_length l (A ++ [i]))

theorem recode_take : ∀ (l A : S12.Address) (n : ℕ), (recode ℓ A l).take n = recode ℓ A (l.take n)
  | [], _, n => by simp [recode]
  | i :: l, A, 0 => rfl
  | i :: l, A, n + 1 => by simp only [recode, List.take_succ_cons, recode_take l (A ++ [i]) n]

theorem recode_append : ∀ (l A : S12.Address) (i : ℕ), recode ℓ A (l ++ [i]) = recode ℓ A l ++ [ℓ (A ++ l) i]
  | [], A, i => by simp [recode]
  | j :: l, A, i => by simp only [List.cons_append, recode, recode_append l (A ++ [j]) i, List.append_assoc, List.nil_append]

/-- Different letters after the same address stay different: then different addresses do. -/
theorem recode_injective {G : Set S12.Address} (hG : ∀ A i, A ++ [i] ∈ G → A ∈ G) (h : ∀ A i j, A ++ [i] ∈ G → A ++ [j] ∈ G → ℓ A i = ℓ A j → i = j) :
    ∀ A ∈ G, ∀ B ∈ G, recode ℓ [] A = recode ℓ [] B → A = B := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro _ B _ e
    have := congrArg List.length e
    rw [recode_length, recode_length] at this
    exact (List.length_eq_zero_iff.1 this.symm).symm
  | append_singleton A i ih =>
    intro hA B hB e
    rcases List.eq_nil_or_concat B with rfl | ⟨B,j,rfl⟩
    · have := congrArg List.length e
      rw [recode_length, recode_length] at this; simp at this
    rw [List.concat_eq_append] at hB e ⊢
    rw [recode_append, recode_append] at e
    obtain ⟨e1,e2⟩ := List.append_inj' e rfl
    obtain rfl := ih (hG A i hA) B (hG B j hB) e1
    simp only [List.nil_append, List.cons.injEq, and_true] at e2
    rw [h A i j hA hB e2]

end CriticalFK.P2067
