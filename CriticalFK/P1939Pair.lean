import CriticalFK.P1885Plan
import CriticalFK.P1932Read
import CriticalFK.P1938Base

/-! P1939 (`P1885.Gap8`), one sample: a source with at least three positions `a0 … a1`. Of two neighbours of which one is an end of a source and the other an end, the first is the slot at `a0`
or at `a1`, and the other, at `a0 + 1` or `a1 - 1`, is an end of a consumer (`pair_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1939
open I01 S08 P1885
open P1884 (Smp Op)
open P1801 (prts IsEnd)
open P965 (endOf arc)

variable {c : FiniteChartCode} {s : BoundaryPort} {A : Smp c} {a0 a1 a a' v w : ℕ}

/-- The positions of a source are `a0, …, a1`. -/
def Span (A : Smp c) (s : BoundaryPort) (a0 a1 : ℕ) : Prop := ∀ d, (∃ z, (z, d) ∈ A.I s) ↔ a0 ≤ d ∧ d ≤ a1

theorem zip_span {S : List (ℕ × ℕ)} {L : List ℕ} (hS : S = L.zipIdx) (h : 0 < L.length) (d : ℕ) : (∃ z, (z, d) ∈ S) ↔ 0 ≤ d ∧ d ≤ L.length - 1 := by
  constructor
  · rintro ⟨z, hz⟩
    have := (List.getElem?_eq_some_iff.1 ((P1648.mem_zip hS).1 hz)).1
    omega
  · rintro ⟨-, h1⟩
    exact ⟨_, (P1648.mem_zip hS).2 (List.getElem?_eq_getElem (show d < L.length by omega))⟩

theorem Span.ends (S : Span A s a0 a1) (hs : s ∈ prts c) (ho : s.2.1 = true) {l : Bool} (h : endOf (A.L s) l = some v) (hv : (v, a) ∈ A.I s) : a = a0 ∨ a = a1 := by
  have h1 := (S a).1 ⟨_, hv⟩
  cases l with
  | false =>
    obtain ⟨z, hz⟩ := (S a0).2 ⟨le_rfl, by omega⟩
    exact .inl (le_antisymm (P1938.head_least A hs ho h hv hz) h1.1)
  | true =>
    obtain ⟨z, hz⟩ := (S a1).2 ⟨by omega, le_rfl⟩
    exact .inr (le_antisymm h1.2 (P1938.last_most A hs ho h hv hz))

theorem Span.one (J : Joint c) (S : Span A s a0 a1) (hs : s ∈ prts c) (ho : s.2.1 = true) (hl : a0 + 2 ≤ a1) (hv : (v, a) ∈ A.I s) (hw : (w, a') ∈ A.I s) (haa : a' = a + 1 ∨ a = a' + 1)
    (h1 : SEnd c A.x A.P A.m v) (h2 : IsEnd c A.x A.P A.m w) : ∃ b, CEnd c A.x A.P A.m b w ∧ (a' = a + 1 ∧ a' = a0 + 1 ∨ a = a' + 1 ∧ a' = a1 - 1) := by
  have key : ∀ {v a}, (v, a) ∈ A.I s → SEnd c A.x A.P A.m v → a = a0 ∨ a = a1 := fun hv h => by
    obtain ⟨l, hl⟩ := J.own A.x A.P A.m A.hx s hs ho _ (List.mem_map_of_mem (f := Prod.fst) hv) h
    exact S.ends hs ho hl hv
  have e1 := key hv h1
  have := (S a').1 ⟨_, hw⟩
  rcases isEnd_cases h2 with h2 | ⟨b, hb⟩
  · have := key hw h2; omega
  · exact ⟨b, hb, by omega⟩

/-- **The reduction.** -/
theorem pair_of (hN : P1629.Normal c) (J : Joint c) (S : Span A s a0 a1) (hs : s ∈ prts c) (ho : s.2.1 = true) (hl : a0 + 2 ≤ a1)
    (H1 : ∀ y b, (y, a0 + 1) ∈ A.I s → CEnd c A.x A.P A.m b y → Ty c A.x A.P A.m y (!decide (s.2.2 = 0)))
    (H2 : ∀ y b, (y, a1 - 1) ∈ A.I s → CEnd c A.x A.P A.m b y → Ty c A.x A.P A.m y (decide (s.2.2 = 0))) :
    Pair c A.x A.P A.m s (SEnd c A.x A.P A.m) (IsEnd c A.x A.P A.m) ∧ Pair c A.x A.P A.m s (IsEnd c A.x A.P A.m) (SEnd c A.x A.P A.m) := by
  constructor
  · intro v w h h1 h2
    rcases P1932.suc_pos hN A hs ho h with ⟨h0, a, h3, h4⟩ | ⟨h0, a, h3, h4⟩
    · obtain ⟨b, h5, ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := S.one J hs ho hl h3 h4 (by omega) h1 h2
      · rw [h7] at h4; exact .inr (by simpa [h0] using H1 w b h4 h5)
      · omega
    · obtain ⟨b, h5, ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := S.one J hs ho hl h4 h3 (by omega) h1 h2
      · omega
      · rw [h7] at h3; exact .inr (by simpa [h0] using H2 w b h3 h5)
  · intro v w h h1 h2
    rcases P1932.suc_pos hN A hs ho h with ⟨h0, a, h3, h4⟩ | ⟨h0, a, h3, h4⟩
    · obtain ⟨b, h5, ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := S.one J hs ho hl h4 h3 (by omega) h2 h1
      · omega
      · rw [h7] at h3; exact .inl (by simpa [h0] using H2 v b h3 h5)
    · obtain ⟨b, h5, ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := S.one J hs ho hl h3 h4 (by omega) h2 h1
      · rw [h7] at h4; exact .inl (by simpa [h0] using H1 v b h4 h5)
      · omega

end CriticalFK.P1939
#print axioms CriticalFK.P1939.pair_of
