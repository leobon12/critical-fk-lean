import CriticalFK.P2181Eat

/-! P2181, part 3: the words `Hit`, `Com`, `Trace`, `Lone`, and what `Runs` say about them. `Trace` is the set of the limits (place in the source, place in the consumer) of common slots, single slots included;
`Com` (the same as `P2153.Block.Common`) sees only the inside of long runs. Nothing is random here. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647

variable {P : ℕ → ℝ} {F G F' G' : ℕ → List (ℕ × ℕ)}

/-- The place d of F and the place c of G carry the same label. -/
def Hit (F G : List (ℕ × ℕ)) (d c : ℕ) : Prop := ∃ v, (v,d) ∈ F ∧ (v,c) ∈ G

def sg (σ : Bool) : ℤ := if σ then -1 else 1

/-- The number which a common slot gives to the transport. -/
def val (σ : Bool) (d c : ℕ) : ℤ := (c : ℤ) - sg σ * d

/-- Near the place φ all slots of F are slots of G, moved by a constant or reflected. This is `P2153.Block.Common`. -/
def Com (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) (o φ : ℝ) : Prop :=
  ∃ L, Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L) ∧ ∃ α β, 0 ≤ α ∧ α < φ ∧ φ < β ∧ β < L ∧ ∃ v : ℕ → ℤ, Tendsto (fun j => (v j : ℝ) / P j) atTop (𝓝 o) ∧
    ∀ᶠ j in atTop, ∀ a ∈ F j, α * P j ≤ a.2 → (a.2 : ℝ) ≤ β * P j → ∃ c ∈ G j, c.1 = a.1 ∧ (c.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ) = v j

/-- (φ,v) is a limit of places of common slots. -/
def Trace (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (φ v : ℝ) : Prop :=
  ∃ d c : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) ∧ Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v)

/-- The last place with this value. -/
def Last (F G : List (ℕ × ℕ)) (σ : Bool) (d c : ℕ) : Prop := Hit F G d c ∧ ∀ d' c', Hit F G d' c' → val σ d' c' = val σ d c → d' ≤ d

/-- Values with the same limit are equal, and so are values whose last places have the same limit. -/
def Lone (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) : Prop :=
  ∀ d c d' c' : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) → (∀ᶠ j in atTop, Hit (F j) (G j) (d' j) (c' j)) →
    (Tendsto (fun j => ((val σ (d j) (c j) - val σ (d' j) (c' j) : ℤ) : ℝ) / P j) atTop (𝓝 0) ∨
      (∀ᶠ j in atTop, Last (F j) (G j) σ (d j) (c j) ∧ Last (F j) (G j) σ (d' j) (c' j)) ∧ Tendsto (fun j => ((d j : ℝ) - d' j) / P j) atTop (𝓝 0)) →
    ∀ᶠ j in atTop, val σ (d j) (c j) = val σ (d' j) (c' j)

/-- Branches are told apart by their limits; without a long run there is at most one common slot. -/
def Clear (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ σ o φ, Com P F G σ o φ → Lone P F G σ) ∧ ((∃ σ o φ, Com P F G σ o φ) ∨ ∀ᶠ j in atTop, ∀ d c d' c', Hit (F j) (G j) d c → Hit (F j) (G j) d' c' → d = d' ∧ c = c')

/-- The numbers of F are 0, 1, 2, …; only 0 may be missing. -/
def Full (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) : Prop :=
  (∃ L, Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)) ∧ ∀ᶠ j in atTop, (∀ d, 1 ≤ d → d < (F j).length → ∃ v, (v,d) ∈ F j) ∧ ∀ v d, (v,d) ∈ F j → d ≤ (F j).length

/-! ### Runs with limits -/

/-- The runs, listed: only those which are not empty, with the limits of their ends and constants. -/
structure Listed (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (σ : Bool) {N : ℕ} (lo hi c : Fin N → ℕ → ℤ) (l r o : Fin N → ℝ) : Prop where
  sorted : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2
  one : ∀ᶠ j in atTop, One (G j)
  alive : ∀ᶠ j in atTop, ∀ i, 0 ≤ lo i j ∧ lo i j < hi i j
  hit : ∀ᶠ j in atTop, ∀ d b : ℕ, Hit (F j) (G j) d b ↔ ∃ i, lo i j ≤ d ∧ (d : ℤ) < hi i j ∧ (b : ℤ) = c i j + sg σ * d
  nat : ∀ᶠ j in atTop, ∀ i, ∀ d : ℤ, lo i j ≤ d → d < hi i j → 0 ≤ c i j + sg σ * d
  lim_lo : ∀ i, Tendsto (fun j => (lo i j : ℝ) / P j) atTop (𝓝 (l i))
  lim_hi : ∀ i, Tendsto (fun j => (hi i j : ℝ) / P j) atTop (𝓝 (r i))
  lim_c : ∀ i, Tendsto (fun j => (c i j : ℝ) / P j) atTop (𝓝 (o i))
  tell : ∀ i k, (∀ᶠ j in atTop, c i j = c k j) ∨ ∀ᶠ j in atTop, c i j ≠ c k j
  pat : Fixed fun j => pat (lo · j) (hi · j) (c · j)
  order : ∀ i k, (∀ᶠ j in atTop, hi i j < hi k j) ∨ ∀ᶠ j in atTop, hi k j ≤ hi i j

theorem meet_hit {S T : List (ℕ × ℕ)} {d b : ℕ} : Meet S T d b ↔ Hit S T d b := by
  constructor
  · rintro ⟨v, d', b', h1, h2, h3, h4⟩
    obtain rfl : d' = d := by exact_mod_cast h3
    obtain rfl : b' = b := by exact_mod_cast h4
    exact ⟨v, h1, h2⟩
  · rintro ⟨v, h1, h2⟩; exact ⟨v, d, b, h1, h2, rfl, rfl⟩

theorem runs_listed (hP : Tendsto P atTop atTop) (h : Runs P F G) : ∃ (σ : Bool) (N : ℕ) (lo hi c : Fin N → ℕ → ℤ) (l r o : Fin N → ℝ), Listed P F G σ lo hi c l r o := by
  obtain ⟨K, C, ht, τ, hτ, hS, hT, L, h1, h2⟩ := h
  obtain ⟨σ, hσ⟩ : ∃ σ, sg σ = τ := by rcases hτ with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  subst hσ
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
  refine ⟨σ, A.length, fun i => A[i].1, fun i => A[i].2.1, fun i => A[i].2.2, l, r, o, hS, hT, ?_, ?_, ?_, hl, hr, ho, fun i k => ?_,
    pat_fixed (fun i => C.sharp (C.sub (hk i).1 (hk i).2.1)) (fun i k => C.sharp (C.sub (hk i).2.2 (hk k).2.2)) (fun i k => C.sharp (C.sub (hk i).2.1 (hk k).2.1)) (fun i => C.sharp (hk i).2.2),
    fun i k => ?_⟩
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

theorem le_often {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (h : ∃ᶠ j in atTop, f j ≤ g j) : a ≤ b := by
  by_contra h0
  exact h ((hg.eventually_lt hf (not_le.1 h0)).mono fun j hj => not_le.2 hj)

namespace Listed
variable {σ : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ}

/-- Limits of a place which stands in the run i again and again. -/
theorem often (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) {d b : ℕ → ℕ} {φ v : ℝ} (hd : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ))
    (hb : Tendsto (fun j => (b j : ℝ) / P j) atTop (𝓝 v)) {i : Fin N} (h : ∃ᶠ j in atTop, lo i j ≤ d j ∧ (d j : ℤ) < hi i j ∧ (b j : ℤ) = c i j + sg σ * d j) :
    l i ≤ φ ∧ φ ≤ r i ∧ v = o i + sg σ * φ := by
  have hp := hP.eventually_gt_atTop 0
  refine ⟨?_, ?_, ?_⟩
  · refine le_often (R.lim_lo i) hd ((h.and_eventually hp).mono fun j ⟨⟨h1, _⟩, h2⟩ => ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le
  · refine le_often hd (R.lim_hi i) ((h.and_eventually hp).mono fun j ⟨⟨_, h1, _⟩, h2⟩ => ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le
  · have h1 : Tendsto (fun j => (b j : ℝ) / P j - ((c i j : ℝ) / P j + sg σ * ((d j : ℝ) / P j))) atTop (𝓝 (v - (o i + sg σ * φ))) :=
      hb.sub ((R.lim_c i).add (hd.const_mul _))
    have h2 : ∃ᶠ j in atTop, (b j : ℝ) / P j - ((c i j : ℝ) / P j + sg σ * ((d j : ℝ) / P j)) = 0 := h.mono fun j ⟨_, _, h3⟩ => by
      have h3 : (b j : ℝ) = c i j + sg σ * d j := by exact_mod_cast h3
      rw [h3]; ring
    by_contra h3
    exact h2 ((h1.eventually_ne (sub_ne_zero.2 h3)).mono fun j hj => hj)

end Listed
end CriticalFK.P2181
