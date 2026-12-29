import CriticalFK.P2247Ends
import CriticalFK.P2129Ends
import CriticalFK.P2128

/-! P2247: two slices of one ring as two arcs of one loop (`two_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 I01.Wiring S03 S08 P1856 P2051 P2128 P2129

/-- The slice k is the arc [s,e) of the loop δ, its letter number h in front. -/
structure Arc (S : Scene) (k : ℕ) {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (s e h : ℕ) : Prop where
  lt : s < e
  le : e ≤ N
  head : h < e - s
  flag : ∀ n b t, S.flag (k,n,b) = some t ↔ ∃ j : Fin N, (n < e - s ∧ j.val = s + turn h n) ∧ δ j (b != w j) = .inl t

/-- In the order of the loop q begins where p ends: a ring which was found on the right side runs backwards. -/
def Follows {x : PalmSample} (p q : MosaicPiece x) : Prop := if FoundRight p then Joined q p else Joined p q

/-- Number of inner bases of the central ring before its first outer base. -/
def inner (S : Scene) : ℕ := ((List.finRange (centralPanel S.real.sample).length).takeWhile fun i => !(centralPanel S.real.sample).outerBase i).length

def IsC {x : PalmSample} (p : MosaicPiece x) : Prop := ∃ t u, p.request = .central t u
/-- The place of the first outer letter of the slice p. -/
def front (S : Scene) (p : MosaicPiece S.real.sample) : ℕ := if IsC p ∧ p.outerStart = 0 then inner S else 0

/-- Two slices k and l of one ring. -/
structure Two (S : Scene) (k l : ℕ) (p q : MosaicPiece S.real.sample) (β : Bool) {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (s e s' e' : ℕ) : Prop where
  loop : Loop S.map w δ β
  one : Arc S k w δ s e (front S p)
  two : Arc S l w δ s' e' (front S q)
  same : k = l → s = s' ∧ e = e' ∧ front S p = front S q
  apart : k ≠ l → e ≤ s' ∨ e' ≤ s
  next : (s' = e ∨ (e = N ∧ s' = 0)) ↔ Follows p q

section arcs
variable {S : Scene} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {β : Bool} {f : Fin N → ℕ} {r : ℕ → ℕ} {rev : Bool}

theorem arc_of (H : Loop S.map w δ β) {k s e h : ℕ} {J : List (Fin N)} (h1 : s < e) (h2 : e ≤ N) (h3 : h < e - s) (hJ : ∀ n j, J[n]? = some j ↔ n < e - s ∧ j.val = s + turn h n)
    (hf : ∀ n b, S.flag (k,n,b) = fl (rl w δ J) n b) : Arc S k w δ s e h :=
  ⟨h1, h2, h3, fun n b t => by rw [hf, fl_ring H]; exact exists_congr fun j => and_congr_left fun _ => hJ n j⟩

theorem cut_iff (_ : ∀ x, r x ≤ N) (h2 : ∀ x i, f i < x ↔ if rev then N - r x ≤ i.val else i.val < r x) (lo hi : ℕ) (i : Fin N) :
    (lo ≤ f i ∧ f i < hi) ↔ lowEnd rev N r lo hi ≤ i.val ∧ i.val < highEnd rev N r lo hi := by
  rw [← not_lt, h2 lo i, h2 hi i]
  cases rev
  · rw [low_f, high_f, ite_eq_right (by simp), ite_eq_right (by simp), not_lt]
  · rw [low_t, high_t, ite_eq_left rfl, ite_eq_left rfl, not_le]; exact and_comm

theorem cut_get (hr : ∀ x, r x ≤ N) (h2 : ∀ x i, f i < x ↔ if rev then N - r x ≤ i.val else i.val < r x) {lo hi : ℕ} (he : highEnd rev N r lo hi ≤ N) (n j) :
    (cutOf f lo hi)[n]? = some j ↔ n < highEnd rev N r lo hi - lowEnd rev N r lo hi ∧ j.val = lowEnd rev N r lo hi + n :=
  arc_list he (cut_iff hr h2 lo hi) n j

theorem head_get (hr : ∀ x, r x ≤ N) (h2 : ∀ x i, f i < x ↔ if rev then N - r x ≤ i.val else i.val < r x) {lo hi : ℕ} (he : highEnd rev N r lo hi ≤ N) {h : ℕ} {c : Fin N}
    (hh : h < highEnd rev N r lo hi - lowEnd rev N r lo hi) (hc : c.val = lowEnd rev N r lo hi + h) (hq : ∀ i, (w i = true ∧ f i = lo) ↔ i = c) (n j) :
    (headOf w f lo hi)[n]? = some j ↔ n < highEnd rev N r lo hi - lowEnd rev N r lo hi ∧ j.val = lowEnd rev N r lo hi + turn h n := by
  have hg := cut_get (f := f) hr h2 he
  have hl : (cutOf f lo hi).length = highEnd rev N r lo hi - lowEnd rev N r lo hi := by
    apply le_antisymm
    · by_contra hlt
      have h3 := List.getElem?_eq_getElem (not_le.1 hlt)
      exact absurd ((hg _ _).1 h3).1 (lt_irrefl _)
    · by_contra hlt
      have h3 := (hg (cutOf f lo hi).length ⟨lowEnd rev N r lo hi + (cutOf f lo hi).length, by omega⟩).2 ⟨not_le.1 hlt, rfl⟩
      rw [List.getElem?_eq_none le_rfl] at h3; cases h3
  have hnd : (cutOf f lo hi).Nodup := (cut_sorted lo hi).imp fun h => h.ne
  by_cases hn : n < (cutOf f lo hi).length
  · have := front_list hnd (q := fun i => w i = true ∧ f i = lo) ((hg h c).2 ⟨hh, hc⟩) (fun a _ => hq a) n hn
    unfold headOf
    rw [this, hg]
    rw [hl] at hn
    simp only [hn, turn_lt hn hh, true_and]
  · have h3 : (headOf w f lo hi).length = (cutOf f lo hi).length := by
      unfold headOf
      have := (List.filter_append_perm (fun i => decide (w i = true ∧ f i = lo)) (cutOf f lo hi)).length_eq
      rw [← this, List.length_append, List.length_append]
      congr 2
      exact List.filter_congr fun i _ => decide_not
    rw [List.getElem?_eq_none (by omega)]
    exact iff_of_false (by simp) fun h => hn (hl ▸ h.1)
end arcs
end CriticalFK.P2247
