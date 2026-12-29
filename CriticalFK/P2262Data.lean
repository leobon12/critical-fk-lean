import CriticalFK.P2262Line
import CriticalFK.P2262Bridge
import CriticalFK.P2223Face
import CriticalFK.P2223Central
import CriticalFK.P2068Defs
import CriticalFK.P2068Density
import CriticalFK.P2250Birth

/-! P2262, part 14: what the core uses of a slice (`Slab`), the sides of its ring (`side_iff`), and marks which are not at the place of a jump (`Free`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 P1548 P2153 P2179
open P2036 (nd)
open P2067 (ringPath)
open P2177 (Site)
open P598 (kid BornAt)
open P1867 (RingRun)
open P2148 (Fine point)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

/-- An end of a slice: the root of the ring, or a mark. -/
def End (u : MosaicMarks) (c : ℝ) : Prop := c = 0 ∨ c = 1 ∨ ∃ (lo hi : ℚ) (k : ℕ), lo < hi ∧ c = mosaicTime u (.mark lo hi k)

/-- The interface q is a slice of the ring g, open to d. -/
structure Slab (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (d g : S12.Address) : Prop where
  line : Lined y b q d g
  seat : ∃ R lo hi ρ c c' δ, RingRun y.primary b.ω g (P2067.turned (surfaceInput y b.ω) g) ρ R ∧ Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c) ∧ Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c') ∧
    P2223.Seated y b.ω R (b.face y q) lo hi δ ∧ 0 ≤ c ∧ c < c' ∧ c' ≤ 1 ∧ End b.u c ∧ End b.u c'

theorem end_of {u : MosaicMarks} {t : MosaicTime} (h : t.Interior u) (hj : t.isJumpCut = false) : End u (mosaicTime u t) := by
  cases t with
  | start => exact .inl rfl
  | stop => exact .inr (.inl rfl)
  | mark lo hi k => exact .inr (.inr ⟨lo, hi, k, h.2.1, rfl⟩)
  | beforeJump i => cases hj
  | afterJump i => cases hj

theorem slab_of (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) (e : surfaceInput y b.ω = b.r.1.1) (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) {D : K13.Data} {V : S12.Address → K13.Visit}
    (T : P2067.Toured (surfaceInput y b.ω) D V) {p i : ℕ} {P : Part} {g : S12.Address} {f f' : Cut} (hs : b.Spot p i P) (hA : ArcOf P g f f') {k : ℕ} (hk : k < 2) : Slab y b (i,true,k) (Under (surfaceInput y b.ω) P k) g := by
  refine ⟨by have := slices_line S hl e hR p i P g f f' hs hA k hk; rwa [← e] at this, ?_⟩
  have hP : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
    obtain ⟨l1, h1⟩ := List.getElem?_eq_some_iff.1 hs.1
    obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.1 hs.2
    rw [← h1, ← h2]
    exact (List.forall₂_iff_get.1 hR).2 p l1 l2
  rw [← e] at hP
  rcases hA with ⟨a, n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, ε, t, t', hr, hA, hn, k1, k2⟩ := hP
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨i1, i2, i3, i4, i6, i8⟩ := P2135.chunk_cuts h0
    obtain ⟨R, lo, hi, H, l1, l2, K⟩ := P2223.chunk_seated S hl hr hA T hn ((P2066.facts_of S.fit).tree.node (kid a n))
    exact ⟨R, lo, hi, _, _, _, _, H, l1, l2, K k hk, (P1514.cuts_nonneg (.inl rfl) h0).1, i8, i6, end_of i1 i3, end_of i2 i4⟩
  · obtain ⟨t, t', hr, k1, k2⟩ := hP
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨i1, i2, i3, i4, i6, i8⟩ := P2135.central_cuts h0
    obtain ⟨R, lo, hi, H, l1, l2, K⟩ := P2223.central_seated S hl hr
    exact ⟨R, lo, hi, _, _, _, _, H, l1, l2, K k hk, (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1, i8, i6, end_of i1 i3, end_of i2 i4⟩

/-- **The side of the ring to which the roof of c is open.** -/
theorem side_iff {v : SurfaceInput} {P : Part} {g c : S12.Address} {f f' : Cut} (hA : ArcOf P g f f') {k : ℕ} (hk : k < 2) (hs : Sides v g (roof v c)) : Under v P k = roof v c ↔ (k = 1 ↔ P2181.Inside P c) := by
  rcases hA with ⟨a, n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨n1, n2, n3⟩ := P2250.kid_ne a n
    rcases hs with ⟨h, -⟩ | ⟨-, -, sgn, hs⟩
    · exact absurd h n1
    have ne : roof v a ≠ kid a n := P2249.roof_ne v a n
    have hin : P2181.Inside (.slice a n f f') c ↔ roof v c = kid a n := by
      change kid a n <+: c ↔ _
      refine ⟨fun h => ?_, fun h => h ▸ P2176.roof_prefix⟩
      have h1 := P2176.roof_max (v := v) (.inr sgn) h
      rcases hs with hs | ⟨a', i', h2, h3⟩
      · exact hs
      · obtain ⟨rfl, rfl⟩ := P2148.kid_two h2
        rw [h3] at h1
        have := (h1.trans P2176.roof_prefix).length_le
        omega
    have hs' : roof v c = kid a n ∨ roof v c = roof v a := by
      rcases hs with hs | ⟨a', i', h2, h3⟩
      · exact .inl hs
      · obtain ⟨rfl, rfl⟩ := P2148.kid_two h2; exact .inr h3
    rw [hin]
    interval_cases k
    · simp only [Under, ite_true, zero_ne_one, false_iff]
      rcases hs' with h | h <;> rw [h]
      · exact ⟨fun h => absurd h ne, fun h => absurd rfl h⟩
      · exact ⟨fun _ => ne, fun _ => rfl⟩
    · simp only [Under, one_ne_zero, ite_false, true_iff]
      exact eq_comm
  · have hs' : roof v c = [] ∨ roof v c = [0] := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd rfl h
    have hin : P2181.Inside (.central f f') c ↔ roof v c = [0] := by
      change [0] <+: c ↔ _
      refine ⟨fun h => ?_, fun h => h ▸ P2176.roof_prefix⟩
      have h1 := P2176.roof_max (v := v) (.inl rfl) h
      rcases hs' with h2 | h2
      · rw [h2] at h1; exact absurd (List.prefix_nil.1 h1) (by simp)
      · exact h2
    rw [hin]
    interval_cases k <;> rcases hs' with h | h <;> rw [h] <;> simp [Under]

/-- No mark is at the fraction of a ring at which a jump lands. -/
def Free (r : P1832.Tour) (V : S12.Address → K13.Visit) (u : MosaicMarks) : Prop :=
  ∀ c n κ τ g T, BornAt r.1 c n κ τ → (V g).positive = true → T ∈ Ioo (0 : ℝ) 1 → ringPath r.1 r.2 V g T = point r V c τ → ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime u (.mark lo hi k) ≠ T

theorem free_ae {r : P1832.Tour} {V : S12.Address → K13.Visit} (G : Fine r V) : ∀ᵐ u ∂mosaicMarkLaw, Free r V u := by
  let N : S12.Address × ℕ × S12.Address → Set ℝ := fun q => {T | (V q.2.2).positive = true ∧ T ∈ Ioo (0 : ℝ) 1 ∧ ∃ κ τ, BornAt r.1 q.1 q.2.1 κ τ ∧ ringPath r.1 r.2 V q.2.2 T = point r V q.1 τ}
  have hN : (⋃ q, N q).Countable := by
    refine countable_iUnion fun q => Set.Subsingleton.countable ?_
    rintro T ⟨hp, h1, κ, τ, h2, h3⟩ T' ⟨-, h1', κ', τ', h2', h3'⟩
    obtain rfl := G.tree.once _ _ _ _ _ _ h2 h2'
    exact P2082.ring_once G.good hp T h1 T' (Ioo_subset_Icc_self h1') (h3.trans h3'.symm)
  rw [P2068.marks_ae]
  intro l
  have h : ∀ᵐ s ∂seedsLaw, ∀ q : ℚ × ℚ × ℕ, q.1 < q.2.1 → mosaicTime (s,l) (.mark q.1 q.2.1 q.2.2) ∉ ⋃ q, N q := ae_all_iff.2 fun q => by
    by_cases h : q.1 < q.2.1
    · exact (P2068.mark_ae hN l h q.2.2).mono fun s hs _ => hs
    · exact .of_forall fun _ h' => absurd h' h
  filter_upwards [h] with s hs c n κ τ g T h1 h2 h3 h4 lo hi k hlt he
  exact hs (lo, hi, k) hlt (mem_iUnion.2 ⟨(c, n, g), h2, by rw [he]; exact ⟨h3, κ, τ, h1, h4⟩⟩)

end CriticalFK.P2262
