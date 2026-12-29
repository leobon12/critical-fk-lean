import CriticalFK.P2114Cuts
import CriticalFK.P1675

/-! P2189, part 1: a side minimum moves little if its cuts move little at times where the side is continuous (`low_close`), and the filter of the small moves of the cuts (`nb`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2189
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

theorem le_tr {a b c : Cut} (h : Le a b) (h' : Le b c) : Le a c := by
  rcases h with h | ⟨h,k⟩ <;> rcases h' with h' | ⟨h',k'⟩
  · exact .inl (h.trans h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h',k' ∘ k⟩

/-- The cuts are equal, or both are after the steps of their times and the side changes by at most ε between them. -/
def Adj (w : S12.SidePath) (s : F14.Side) (ε : ℝ) (c c' : Cut) : Prop :=
  c = c' ∨ c.2 = true ∧ c'.2 = true ∧ ∀ r r' : ℝ≥0, r ∈ uIcc c.1 c'.1 → r' ∈ uIcc c.1 c'.1 → |sideVal w s r - sideVal w s r'| ≤ ε

theorem Adj.symm {w : S12.SidePath} {s : F14.Side} {ε : ℝ} {c c' : Cut} (h : Adj w s ε c c') : Adj w s ε c' c := by
  rcases h with h | ⟨h1,h2,h3⟩
  · exact .inl h.symm
  · exact .inr ⟨h2,h1,by rwa [uIcc_comm]⟩

theorem low_half {w : S12.SidePath} {s : F14.Side} {ε : ℝ} (hε : 0 ≤ ε) {c₁ c₂ c₁' c₂' : Cut} (h1 : Adj w s ε c₁ c₁') (h2 : Adj w s ε c₂ c₂') (h : Le c₁ c₂) (h' : Le c₁' c₂') :
    lowLim w s c₁ c₂ ≤ lowLim w s c₁' c₂' + ε := by
  have hne : (lowSet w s c₁' c₂').Nonempty := (P1675.open_iff w s c₁' c₂').2 (by
    rcases h' with h' | ⟨h',k⟩
    · exact .inl h'
    · refine .inr ⟨h',?_⟩
      cases hb : c₁'.2
      · exact .inr rfl
      · exact .inl (k hb))
  have hle : c₁.1 ≤ c₂.1 := by rcases h with h | h; exacts [h.le,h.1.le]
  have hle' : c₁'.1 ≤ c₂'.1 := by rcases h' with h | h; exacts [h.le,h.1.le]
  suffices key : ∀ x ∈ lowSet w s c₁' c₂', ∃ y ∈ lowSet w s c₁ c₂, y ≤ x + ε by
    rw [← sub_le_iff_le_add]
    refine le_csInf hne fun x hx => ?_
    obtain ⟨y,hy,hxy⟩ := key x hx
    have := csInf_le (P1675.lowSet_bdd w s c₁ c₂) hy
    change sInf (lowSet w s c₁ c₂) - ε ≤ x
    linarith
  rintro x (⟨r,a1,a2,a3,rfl⟩ | ⟨a1,a2,rfl⟩)
  · by_cases k1 : c₁.1 ≤ r
    · by_cases k2 : r ≤ c₂.1 ∧ (r = c₂.1 → c₂.2 = true)
      · exact ⟨_,.inl ⟨r,k1,k2.1,k2.2,rfl⟩,by linarith⟩
      · rcases h2 with rfl | ⟨b1,b2,b3⟩
        · exact absurd ⟨a2,a3⟩ k2
        · have k3 : c₂.1 < r := not_le.1 fun h0 => k2 ⟨h0,fun _ => b1⟩
          refine ⟨_,.inl ⟨c₂.1,hle,le_rfl,fun _ => b1,rfl⟩,?_⟩
          have := (abs_le.1 (b3 c₂.1 r left_mem_uIcc (mem_uIcc_of_le k3.le a2))).2
          linarith
    · rcases h1 with rfl | ⟨b1,b2,b3⟩
      · exact absurd a1 k1
      · refine ⟨_,.inl ⟨c₁.1,le_rfl,hle,fun e => ?_,rfl⟩,?_⟩
        · rcases h with h | h
          · exact absurd e h.ne
          · exact h.2 b1
        · have := (abs_le.1 (b3 c₁.1 r left_mem_uIcc (mem_uIcc_of_ge a1 (not_le.1 k1).le))).2
          linarith
  · rcases h1 with rfl | ⟨b1,b2,b3⟩
    · exact ⟨_,.inr ⟨a1,hle,rfl⟩,by linarith⟩
    · rw [b2] at a1; cases a1

/-- **A side minimum moves little with its cuts.** -/
theorem low_close {w : S12.SidePath} {s : F14.Side} {ε : ℝ} (hε : 0 ≤ ε) {c₁ c₂ c₁' c₂' : Cut} (h1 : Adj w s ε c₁ c₁') (h2 : Adj w s ε c₂ c₂') (h : Le c₁ c₂) (h' : Le c₁' c₂') :
    |lowLim w s c₁ c₂ - lowLim w s c₁' c₂'| ≤ ε := by
  have a := low_half hε h1 h2 h h'
  have b := low_half hε h1.symm h2.symm h' h
  rw [abs_le]; constructor <;> linarith

/-- At a time where the side is continuous, near times are adjacent. -/
theorem adj_near {w : S12.SidePath} {s : F14.Side} {t : ℝ≥0} (h : ContinuousAt (sideVal w s) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t' : ℝ≥0, |(t : ℝ) - t'| ≤ δ → Adj w s ε (t,true) (t',true) := by
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.1 h (ε / 2) (half_pos hε)
  refine ⟨δ / 2,half_pos hδ,fun t' ht => .inr ⟨rfl,rfl,?_⟩⟩
  have key : ∀ r ∈ uIcc t t', |sideVal w s r - sideVal w s t| < ε / 2 := fun r hr => by
    have h1 : dist r t < δ := by
      have h2 : |(r : ℝ) - t| ≤ |(t' : ℝ) - t| := by
        refine abs_sub_left_of_mem_uIcc ?_
        rcases mem_uIcc.1 hr with ⟨a,b⟩ | ⟨a,b⟩
        · exact mem_uIcc.2 (.inl ⟨a,b⟩)
        · exact mem_uIcc.2 (.inr ⟨a,b⟩)
      rw [NNReal.dist_eq]
      rw [abs_sub_comm] at ht
      linarith
    exact H h1
  intro r r' hr hr'
  have a := abs_lt.1 (key r hr)
  have b := abs_lt.1 (key r' hr')
  rw [abs_le]; constructor <;> linarith

/-- Small moves of the cuts. -/
def nb (A : ℕ → Bool → ℝ) : Filter (ℕ → Bool → ℝ) where
  sets := {S | ∃ δ > 0, ∀ C : ℕ → Bool → ℝ, (∀ i e, |C i e - A i e| ≤ δ) → C ∈ S}
  univ_sets := ⟨1,one_pos,fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨δ,h,H⟩ hs => ⟨δ,h,fun C hC => hs (H C hC)⟩
  inter_sets := fun ⟨δ,h,H⟩ ⟨δ',h',H'⟩ => ⟨min δ δ',lt_min h h',fun C hC => ⟨H C fun i e => (hC i e).trans (min_le_left _ _),H' C fun i e => (hC i e).trans (min_le_right _ _)⟩⟩

theorem nb_iff {A : ℕ → Bool → ℝ} {P : (ℕ → Bool → ℝ) → Prop} : (∀ᶠ C in nb A, P C) ↔ ∃ δ > 0, ∀ C : ℕ → Bool → ℝ, (∀ i e, |C i e - A i e| ≤ δ) → P C := Iff.rfl

theorem nb_near (A : ℕ → Bool → ℝ) {δ : ℝ} (h : 0 < δ) : ∀ᶠ C in nb A, ∀ i e, |C i e - A i e| ≤ δ := nb_iff.2 ⟨δ,h,fun _ h => h⟩

/-- The positive differences in a finite set have a lower bound. -/
theorem gap {S : Set ℝ} (hS : S.Finite) : ∃ ε > 0, ∀ a ∈ S, ∀ b ∈ S, a < b → 3 * ε < b - a := by
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ S ×ˢ S, p.1 < p.2 → 3 * ε < p.2 - p.1 := by
    refine (eventually_all_finite (hS.prod hS)).2 fun p _ => ?_
    by_cases h : p.1 < p.2
    · have h1 : (0:ℝ) < (p.2 - p.1) / 3 := by linarith
      filter_upwards [Ioo_mem_nhdsGT h1] with ε hε _
      linarith [hε.2]
    · exact .of_forall fun _ h' => absurd h' h
  obtain ⟨ε,h1,h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε,h2,fun a ha b hb => h1 (a,b) ⟨ha,hb⟩⟩

end CriticalFK.P2189
