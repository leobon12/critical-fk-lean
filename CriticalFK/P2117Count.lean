import CriticalFK.P2069Defs

/-! P2117: two charts at one size. An interface S which is created and one T which is consumed have a NATURAL direction σ = `way k k'`, which depends on the numbers k, k' of the ports only: interfaces number 0 run with the
boundary, interfaces number 1 against it (`P866.sgn`). A common label has the numbers (d,b) in S and T; its natural value is b - σ d. `Upright` and `NoAccident` speak about ONE chart. If they hold in two charts, and the charts
have as many `Begin`s and both or none a `Double`, then the transports have the same orientation and as many branches (`carry_of`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 P1995 P2069

/-- The label number d of S is the label number b of T. -/
def Common (S T : List (ℕ × ℕ)) (d b : ℤ) : Prop := ∃ v d' b' : ℕ, (v,d') ∈ S ∧ (v,b') ∈ T ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- The natural direction between the ports number k and k'. -/
def way (k k' : ℕ) : ℤ := P866.sgn k * P866.sgn k'

theorem way_or (k k' : ℕ) : way k k' = 1 ∨ way k k' = -1 := by
  unfold way P866.sgn; split_ifs <;> simp

/-- Two different common labels have the same natural value. -/
def Double (σ : ℤ) (S T : List (ℕ × ℕ)) : Prop := ∃ d b d' b', Common S T d b ∧ Common S T d' b' ∧ b - σ * d = b' - σ * d' ∧ (d,b) ≠ (d',b')

/-- The branches in the natural direction: not more than against it, and as many only if every branch is one slot. -/
def Upright (σ : ℤ) (S T : List (ℕ × ℕ)) : Prop :=
  (transportValues S T (decide (σ = -1))).length ≤ (transportValues S T (decide (σ = 1))).length ∧
    ((transportValues S T (decide (σ = 1))).length = (transportValues S T (decide (σ = -1))).length → ¬ Double σ S T)

/-- From the slot (d,b) to the slot (d',b') all slots are common labels of S and U, one after the other in both. -/
def Linked (σ : ℤ) (S U : List (ℕ × ℕ)) (d b d' b' : ℤ) : Prop := b ≤ b' ∧ d' = d + σ * (b' - b) ∧ ∀ t : ℕ, b + t ≤ b' → Common S U (d + σ * t) (b + t)

/-- Common labels with the same natural value are joined by a run of slots of S and U (U is T with the slots which stay). -/
def NoAccident (σ : ℤ) (S T U : List (ℕ × ℕ)) : Prop := ∀ d b d' b', Common S T d b → Common S T d' b' → b - σ * d = b' - σ * d' → b ≤ b' → Linked σ S U d b d' b'

/-- The first slot of a run which has a slot in T. -/
def Begin (σ : ℤ) (S T U : List (ℕ × ℕ)) (q : ℤ × ℤ) : Prop := Common S U q.1 q.2 ∧ ¬ Common S U (q.1 - σ) (q.2 - 1) ∧ ∃ d b, Common S T d b ∧ Linked σ S U q.1 q.2 d b

variable {σ : ℤ} {S T U S' T' U' : List (ℕ × ℕ)}

theorem mem_values {rev : Bool} {z : ℤ} : z ∈ transportValues S T rev ↔ ∃ d b, Common S T d b ∧ z = b - (if rev then -1 else 1) * d := by
  unfold transportValues
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,d⟩,h1,⟨w,b⟩,⟨h2,h3⟩,rfl⟩
    cases h3
    exact ⟨d,b,⟨v,d,b,h1,h2,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,_,⟨v,d,b,h1,h2,rfl,rfl⟩,rfl⟩
    exact ⟨(v,d),h1,(v,b),⟨h2,rfl⟩,rfl⟩

theorem mem_along (hσ : σ = 1 ∨ σ = -1) {z : ℤ} : z ∈ transportValues S T (decide (σ = -1)) ↔ ∃ d b, Common S T d b ∧ z = b - σ * d := by
  rw [mem_values]; rcases hσ with rfl | rfl <;> simp

theorem mem_against (hσ : σ = 1 ∨ σ = -1) {z : ℤ} : z ∈ transportValues S T (decide (σ = 1)) ↔ ∃ d b, Common S T d b ∧ z = b + σ * d := by
  rw [mem_values]; rcases hσ with rfl | rfl <;> simp [sub_eq_add_neg]

theorem values_card (rev : Bool) : (transportValues S T rev).length = (transportValues S T rev).toFinset.card :=
  (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm

/-- If all natural values are different, there are not more values in the other direction. -/
theorem against_le (hσ : σ = 1 ∨ σ = -1) (h : ¬ Double σ S T) : (transportValues S T (decide (σ = 1))).length ≤ (transportValues S T (decide (σ = -1))).length := by
  rw [values_card, values_card]
  let f : ℤ → ℤ := fun z => if h : ∃ q : ℤ × ℤ, Common S T q.1 q.2 ∧ z = q.2 - σ * q.1 then h.choose.2 + σ * h.choose.1 else 0
  refine (Finset.card_le_card (t := (transportValues S T (decide (σ = -1))).toFinset.image f) fun z hz => ?_).trans Finset.card_image_le
  obtain ⟨d,b,h1,rfl⟩ := (mem_against hσ).1 (List.mem_toFinset.1 hz)
  refine Finset.mem_image.2 ⟨b - σ * d,List.mem_toFinset.2 ((mem_along hσ).2 ⟨d,b,h1,rfl⟩),?_⟩
  have hex : ∃ q : ℤ × ℤ, Common S T q.1 q.2 ∧ b - σ * d = q.2 - σ * q.1 := ⟨(d,b),h1,rfl⟩
  have hs := hex.choose_spec
  have e : (d,b) = hex.choose := by
    by_contra hne
    exact h ⟨d,b,_,_,h1,hs.1,hs.2,hne⟩
  simp only [f, dite_eq_left hex]
  rw [← e]

/-- **Orientation and number of branches of an upright pair.** -/
theorem carry_eq (hσ : σ = 1 ∨ σ = -1) (H : Upright σ S T) : (transportReversed S T = true ↔ σ = -1 ∧ Double σ S T) ∧
    (transportSignature S T (transportReversed S T)).length = (transportValues S T (decide (σ = -1))).length := by
  obtain ⟨h1,h2⟩ := H
  have h3 := against_le (S := S) (T := T) hσ
  have hl : ∀ b, (transportSignature S T b).length = (transportValues S T b).length := fun b => by simp only [transportSignature, List.length_map]
  rw [hl]
  rcases hσ with rfl | rfl
  · have e : transportReversed S T = false := by
      unfold transportReversed
      simp at h1 ⊢; exact h1
    rw [e]; simp
  · simp at h1 h2 h3
    by_cases hd : Double (-1) S T
    · have e : transportReversed S T = true := by
        unfold transportReversed
        have : (transportValues S T false).length ≠ (transportValues S T true).length := fun h => h2 h hd
        simp; omega
      rw [e]; simp [hd]
    · have h4 := h3 hd
      have e : transportReversed S T = false := by
        unfold transportReversed; simp; exact h4
      rw [e]; simp only [hd]; simp; omega

theorem Linked.refl {d b : ℤ} (h : Common S U d b) : Linked σ S U d b d b := ⟨le_rfl,by ring,fun t ht => by
  obtain rfl : t = 0 := by omega
  simpa using h⟩

/-- Every slot lies on a run which has a begin. -/
theorem to_begin {d b : ℤ} (h : Common S U d b) : ∃ q : ℤ × ℤ, Common S U q.1 q.2 ∧ ¬ Common S U (q.1 - σ) (q.2 - 1) ∧ Linked σ S U q.1 q.2 d b := by
  have h0 : 0 ≤ b := by obtain ⟨_,_,b',_,_,_,rfl⟩ := h; omega
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction m using Nat.strong_induction_on generalizing d with
  | _ m ih =>
    by_cases hp : Common S U (d - σ) ((m : ℤ) - 1)
    · have hm : 0 < m := by obtain ⟨_,_,b',_,_,_,e⟩ := hp; omega
      have e : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      obtain ⟨q,h1,h2,h3,h4,h5⟩ := ih (m - 1) (by omega) (d := d - σ) (by rw [e]; exact hp) (by omega)
      refine ⟨q,h1,h2,by omega,by rw [e] at h4; linear_combination h4,fun t ht => ?_⟩
      by_cases hq : q.2 + t = m
      · have : q.1 + σ * t = d := by rw [e] at h4; have : (t : ℤ) = m - q.2 := by omega
                                     rw [this]; linear_combination -h4
        rw [this, hq]; exact h
      · exact h5 t (by omega)
    · exact ⟨(d,m),h,hp,.refl h⟩

/-- **The branches are counted by the begins of the runs.** -/
theorem count_begins (hσ : σ = 1 ∨ σ = -1) (H : NoAccident σ S T U) : (transportValues S T (decide (σ = -1))).length = {q | Begin σ S T U q}.ncard := by
  have e : ((transportValues S T (decide (σ = -1))).toFinset : Set ℤ) = (fun q : ℤ × ℤ => q.2 - σ * q.1) '' {q | Begin σ S T U q} := by
    ext z
    rw [Finset.mem_coe, List.mem_toFinset, mem_along hσ]
    constructor
    · rintro ⟨d,b,h1,rfl⟩
      have h2 : Common S U d b := by simpa using (H d b d b h1 h1 rfl le_rfl).2.2 0 (by simp)
      obtain ⟨q,h3,h4,h5⟩ := to_begin (σ := σ) h2
      refine ⟨q,⟨h3,h4,d,b,h1,h5⟩,?_⟩
      have := h5.2.1
      dsimp only
      rw [this]; rcases hσ with rfl | rfl <;> ring
    · rintro ⟨q,⟨h3,h4,d,b,h1,h5⟩,rfl⟩
      refine ⟨d,b,h1,?_⟩
      have := h5.2.1
      dsimp only
      rw [this]; rcases hσ with rfl | rfl <;> ring
  rw [values_card, ← Set.ncard_coe_finset, e]
  refine congrArg ENat.toNat (Set.InjOn.encard_image ?_)
  have sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have key : ∀ q q' : ℤ × ℤ, Begin σ S T U q → Begin σ S T U q' → q.2 - σ * q.1 = q'.2 - σ * q'.1 → q.2 < q'.2 → False := by
    rintro q q' ⟨a1,a2,d,b,a3,a4⟩ ⟨a1',a2',d',b',a3',a4'⟩ he hlt
    -- the slot before the second begin lies on a run
    have hc : b - σ * d = b' - σ * d' := by rw [a4.2.1, a4'.2.1]; linear_combination he + (q.2 - b - q'.2 + b') * sq
    have hd : q'.1 - σ = q.1 + σ * (q'.2 - 1 - q.2) := by linear_combination σ * he + (q.1 - q'.1) * sq
    obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q'.2 - 1 - q.2 by omega)
    refine a2' ?_
    by_cases h1 : q'.2 - 1 ≤ b
    · have := a4.2.2 t (by omega)
      rw [hd, ht, show q'.2 - 1 = q.2 + t by omega]; exact this
    · have l := H d b d' b' a3 a3' hc (by have := a4'.1; omega)
      obtain ⟨u,hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q'.2 - 1 - b by omega)
      have := l.2.2 u (by have := a4'.1; omega)
      have e1 : q.1 + σ * (q'.2 - 1 - q.2) = d + σ * u := by
        rw [a4.2.1, ← hu]; ring
      rw [hd, e1, show q'.2 - 1 = b + u by omega]
      exact this
  rintro q hq q' hq' he
  rcases lt_trichotomy q.2 q'.2 with h | h | h
  · exact (key q q' hq hq' he h).elim
  · have he : q.2 - σ * q.1 = q'.2 - σ * q'.1 := he
    refine Prod.ext ?_ h
    rcases hσ with rfl | rfl <;> omega
  · exact (key q' q hq' hq he.symm h).elim

/-- **Same orientation, as many branches.** -/
theorem carry_of (hσ : σ = 1 ∨ σ = -1) (h1 : Upright σ S T) (h1' : Upright σ S' T') (h2 : NoAccident σ S T U) (h2' : NoAccident σ S' T' U')
    (h3 : {q | Begin σ S' T' U' q}.ncard = {q | Begin σ S T U q}.ncard) (h4 : Double σ S' T' ↔ Double σ S T) : transportReversed S' T' = transportReversed S T ∧
    (transportSignature S' T' (transportReversed S' T')).length = (transportSignature S T (transportReversed S T)).length := by
  obtain ⟨a,b⟩ := carry_eq hσ h1
  obtain ⟨a',b'⟩ := carry_eq hσ h1'
  refine ⟨Bool.eq_iff_iff.2 (by rw [a, a', h4]),?_⟩
  rw [b, b', count_begins hσ h2, count_begins hσ h2', h3]

end CriticalFK.P2117
#print axioms CriticalFK.P2117.carry_of
