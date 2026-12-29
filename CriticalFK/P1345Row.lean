import CriticalFK.P1345Consume
import CriticalFK.P1345Vals

/-! P1345: **one row is bounded.** The common labels lie on lines of one slope with bounded constants (`CovP`), the values are fixed readings (`ValsIn`),
and the common labels are none, at bounded places, or many (`Dich`). Many common labels force the orientation of the slope; then a value is, up to
its sign, the constant of a line. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514

/-- v is common to S and T with the numbers e and b. -/
def Common (S T : List (ℕ × ℕ)) (e b : ℕ) : Prop := ∃ v, (v, e) ∈ S ∧ (v, b) ∈ T

/-- More common labels than any number. -/
def Many (S T : ℕ → List (ℕ × ℕ)) : Prop := ∀ N : ℕ, ∀ᶠ j in atTop, ∃ B : Finset ℕ, N ≤ B.card ∧ ∀ b ∈ B, ∃ e, Common (S j) (T j) e b

def sn (rev : Bool) : ℤ := if rev then -1 else 1

theorem mem_values {S T : List (ℕ × ℕ)} {rev : Bool} {x : ℤ} : x ∈ transportValues S T rev ↔ ∃ e b, Common S T e b ∧ x = b - sn rev * e := by
  unfold transportValues
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨⟨v, e⟩, h1, h2⟩
    obtain ⟨⟨v', b⟩, h3, rfl⟩ := List.mem_map.1 h2
    obtain ⟨h5, h4⟩ := List.mem_filter.1 h3
    obtain rfl : v' = v := by simpa using h4
    exact ⟨e, b, ⟨v', h1, h5⟩, rfl⟩
  · rintro ⟨e, b, ⟨v, h1, h3⟩, rfl⟩
    exact ⟨(v, e), h1, List.mem_map.2 ⟨(v, b), List.mem_filter.2 ⟨h3, by simp⟩, rfl⟩⟩

theorem sn_sg (rev : Bool) : Sg (sn rev) := by cases rev <;> simp [sn, Sg]

/-- **Many common labels on few lines of slope σ fix the orientation.** -/
theorem rev_of_many {S T : List (ℕ × ℕ)} {σ : ℤ} (hσ : Sg σ) (L : List ℤ) (M : List (ℤ × ℤ))
    (hc : ∀ e b, Common S T e b → (∃ f ∈ L, (e : ℤ) = f + σ * b) ∨ ∃ a ∈ M, (e : ℤ) = a.1 ∧ (b : ℤ) = a.2)
    {B : Finset ℕ} (hB : M.length + (L.length + M.length) * L.length < B.card) (hb : ∀ b ∈ B, ∃ e, Common S T e b) :
    sn (transportReversed S T) = σ := by
  -- few values in the orientation σ
  have few : ∀ rev, sn rev = σ → (transportValues S T rev).length ≤ L.length + M.length := by
    intro rev hr
    have hn : (transportValues S T rev).Nodup := List.nodup_dedup _
    have hs : transportValues S T rev ⊆ L.map (fun f => -(σ * f)) ++ M.map fun a => a.2 - σ * a.1 := by
      intro x hx
      obtain ⟨e, b, h1, rfl⟩ := mem_values.1 hx
      rw [hr]
      rcases hc e b h1 with ⟨f, hf, h2⟩ | ⟨a, ha, h2, h3⟩
      · refine List.mem_append_left _ (List.mem_map.2 ⟨f, hf, ?_⟩)
        rw [h2]; rcases hσ with rfl | rfl <;> ring
      · exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, by rw [h2, h3]⟩)
    simpa using (List.subperm_of_subset hn hs).length_le
  -- many values in the other one
  have many : ∀ rev, sn rev = -σ → L.length + M.length < (transportValues S T rev).length := by
    intro rev hr
    by_contra hlt
    have hs : B ⊆ (M.map fun a => a.2.toNat).toFinset ∪ ((transportValues S T rev).toFinset ×ˢ L.toFinset).image fun a => ((a.1 - σ * a.2) / 2).toNat := by
      intro b hb'
      obtain ⟨e, h1⟩ := hb b hb'
      rw [Finset.mem_union]
      rcases hc e b h1 with ⟨f, hf, h2⟩ | ⟨a, ha, h2, h3⟩
      · refine .inr (Finset.mem_image.2 ⟨(b - sn rev * e, f), Finset.mem_product.2 ⟨List.mem_toFinset.2 (mem_values.2 ⟨e, b, h1, rfl⟩), List.mem_toFinset.2 hf⟩, ?_⟩)
        dsimp only
        rw [hr, h2]
        have : (b : ℤ) - -σ * (f + σ * b) - σ * f = 2 * b := by rcases hσ with rfl | rfl <;> ring
        rw [this]; simp
      · exact .inl (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, by rw [← h3]; simp⟩))
    have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h2 := List.toFinset_card_le (M.map fun a : ℤ × ℤ => a.2.toNat)
    have h3 := (Finset.card_image_le (s := (transportValues S T rev).toFinset ×ˢ L.toFinset) (f := fun a : ℤ × ℤ => ((a.1 - σ * a.2) / 2).toNat))
    rw [Finset.card_product] at h3
    have h4 := Nat.mul_le_mul ((List.toFinset_card_le (transportValues S T rev)).trans (not_lt.1 hlt)) (List.toFinset_card_le L)
    rw [List.length_map] at h2
    omega
  unfold transportReversed
  rcases hσ with rfl | rfl
  · have h1 := few false rfl
    have h2 := many true rfl
    simp [sn]; omega
  · have h1 := few true rfl
    have h2 := many false (by simp [sn])
    simp [sn]; omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n : S12.Address} {S T : ℕ → List (ℕ × ℕ)}

/-- **What is needed about the common labels** of a creating and a consuming port: they stand at finitely many places with bounded values (perhaps
there are none), or they are many. -/
def Dich (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (n : S12.Address) (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  (∃ G : List (ℕ → ℤ), (∀ g ∈ G, Gd p c z δ y n 11 g) ∧ ∀ᶠ j in atTop, ∀ e b, Common (S j) (T j) e b → ∃ g ∈ G, (b : ℤ) = g j) ∨ Many S T

/-- A reading which is always one of finitely many readings is one of them. -/
theorem pick {K : (ℕ → ℤ) → Prop} (C : Cls K) {x : ℕ → ℤ} (hx : K x) (X : List (ℕ → ℤ)) (hX : ∀ f ∈ X, K f) (h : ∀ᶠ j in atTop, ∃ f ∈ X, x j = f j) :
    ∃ f ∈ X, ∀ᶠ j in atTop, x j = f j := by
  by_contra hn
  push Not at hn
  have h1 : ∀ f ∈ X, ∀ᶠ j in atTop, x j ≠ f j := by
    intro f hf
    rcases C.sharp (C.sub hx (hX f hf)) with ⟨d, hd⟩ | hd | hd
    · have h0 : d ≠ 0 := fun h0 => hn f hf (hd.mono fun j hj => by dsimp only at hj; omega) |>.elim
      exact hd.mono fun j hj => by dsimp only at hj; omega
    · exact (hd.eventually_gt_atTop 0).mono fun j hj => by omega
    · exact (hd.eventually_lt_atBot 0).mono fun j hj => by omega
  have h2 : ∀ᶠ j in atTop, ∀ f ∈ X, x j ≠ f j := (List.finite_toSet X).eventually_all.2 h1
  obtain ⟨j, ⟨f, hf, h3⟩, h4⟩ := (h.and h2).exists
  exact h4 f hf h3

/-- **One row.** -/
theorem row_core (C : Cls (KK p z.1 c.key.requests z.2 n)) (hK : ValsIn (KK p z.1 c.key.requests z.2 n) S T) (hP : CovP p c z δ y n S T) (hD : Dich p c z δ y n S T)
    {rev : Bool} {r : ℕ} (hr : ∀ᶠ j in atTop, rev = transportReversed (S j) (T j) ∧ r < (transportValues (S j) (T j) rev).length) :
    ∃ v : ℤ, |v| ≤ 140 ∧ VOn p c z δ y (fun j => ((transportValues (S j) (T j) rev)[r]?).getD 0) v := by
  obtain ⟨rev', V, hV, hv⟩ := hK
  obtain rfl : rev' = rev := by obtain ⟨j, h1, h2⟩ := (hv.and hr).exists; exact h1.1.symm.trans h2.1.symm
  have hl : r < V.length := by
    obtain ⟨j, h1, h2⟩ := (hv.and hr).exists
    have := h2.2; rw [h1.2, List.length_map] at this; exact this
  set x := V[r] with hxdef
  have hx : KK p z.1 c.key.requests z.2 n x := hV _ (List.getElem_mem hl)
  have ex : ∀ᶠ j in atTop, x j = ((transportValues (S j) (T j) rev')[r]?).getD 0 := by
    filter_upwards [hv] with j h1
    rw [h1.2, List.getElem?_map, List.getElem?_eq_getElem hl]; rfl
  have pr : ∀ᶠ j in atTop, ∃ e b, Common (S j) (T j) e b ∧ x j = b - sn rev' * e := by
    filter_upwards [hr, ex] with j h1 h2
    refine mem_values.1 ?_
    rw [h2, List.getElem?_eq_getElem h1.2]
    exact List.getElem_mem h1.2
  suffices h : ∃ X : List (ℕ → ℤ), (∀ f ∈ X, Gd p c z δ y n 140 f) ∧ ∀ᶠ j in atTop, ∃ f ∈ X, x j = f j by
    obtain ⟨X, h1, h2⟩ := h
    obtain ⟨f, hf, h3⟩ := pick C hx X (fun f hf => (h1 f hf).1) h2
    obtain ⟨-, v, h4, h5⟩ := h1 f hf
    exact ⟨v, h4, h5.congr (by filter_upwards [h3, ex] with j a b; rw [← a, b])⟩
  obtain ⟨σ, hσ, L, M, hL, hM, hc⟩ := hP
  set τ := sn rev' with hτ
  have sτ : Sg τ := sn_sg rev'
  have gM : ∀ a ∈ M, Gd p c z δ y n 140 fun j => a.2 j - τ * a.1 j := by
    intro a ha
    obtain ⟨⟨k1, v, v1, v2⟩, k2, w, w1, w2⟩ := hM a ha
    refine ⟨C.sub k2 (C.sgn k1 sτ), w - τ * v, ?_, w2.sub (v2.sgn sτ)⟩
    have h1 : |τ * v| ≤ 70 := by rw [Sg.abs sτ]; exact v1
    have := abs_le.1 h1; have := abs_le.1 w1
    rw [abs_le]; constructor <;> omega
  rcases hD with ⟨G, hG, hg⟩ | hD
  · refine ⟨(M.map fun a j => a.2 j - τ * a.1 j) ++ G.flatMap fun g => L.map fun f j => g j - τ * (f j + σ * g j), fun f hf => ?_, ?_⟩
    · rcases List.mem_append.1 hf with h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact gM a ha
      · obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
        obtain ⟨f, hf', rfl⟩ := List.mem_map.1 h
        obtain ⟨k1, v, v1, v2⟩ := hL f hf'
        obtain ⟨k2, w, w1, w2⟩ := hG g hg
        refine ⟨C.sub k2 (C.sgn (C.add k1 (C.sgn k2 hσ)) sτ), w - τ * (v + σ * w), ?_, w2.sub ((v2.add (w2.sgn hσ)).sgn sτ)⟩
        have h1 : |σ * w| ≤ 11 := by rw [Sg.abs hσ]; exact w1
        have := abs_le.1 h1; have := abs_le.1 w1; have := abs_le.1 v1
        have h2 : |τ * (v + σ * w)| ≤ 81 := by rw [Sg.abs sτ, abs_le]; constructor <;> omega
        have := abs_le.1 h2
        rw [abs_le]; constructor <;> omega
    · filter_upwards [pr, hc, hg] with j ⟨e, b, h1, h2⟩ h3 h4
      obtain ⟨g, hg, h5⟩ := h4 e b h1
      obtain ⟨v, h6, h7⟩ := h1
      rcases h3 v e b h6 h7 with ⟨f, hf, h8⟩ | ⟨a, ha, h8, h9⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨f, hf, rfl⟩⟩), by rw [h2, h8, h5]⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), by rw [h2, h8, h9]⟩
  · have hτσ : τ = σ := by
      obtain ⟨j, h1, h2, h3⟩ := ((hD (M.length + (L.length + M.length) * L.length + 1)).and (hc.and hr)).exists
      obtain ⟨B, h4, h5⟩ := h1
      rw [hτ, h3.1]
      refine rev_of_many hσ (L.map (· j)) (M.map fun a => (a.1 j, a.2 j)) ?_ (B := B) (by simp only [List.length_map]; omega) h5
      rintro e b ⟨v, h6, h7⟩
      rcases h2 v e b h6 h7 with ⟨f, hf, h8⟩ | ⟨a, ha, h8, h9⟩
      · exact .inl ⟨_, List.mem_map.2 ⟨f, hf, rfl⟩, h8⟩
      · exact .inr ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, h8, h9⟩
    refine ⟨(M.map fun a j => a.2 j - τ * a.1 j) ++ L.map fun f j => 0 - τ * f j, fun f hf => ?_, ?_⟩
    · rcases List.mem_append.1 hf with h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact gM a ha
      · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 h
        obtain ⟨k1, v, v1, v2⟩ := hL f hf'
        refine ⟨C.sub (C.const 0) (C.sgn k1 sτ), 0 - τ * v, ?_, (VOn.const 0).sub (v2.sgn sτ)⟩
        rw [zero_sub, abs_neg, Sg.abs sτ]; omega
    · filter_upwards [pr, hc] with j ⟨e, b, ⟨v, h6, h7⟩, h2⟩ h3
      rcases h3 v e b h6 h7 with ⟨f, hf, h8⟩ | ⟨a, ha, h8, h9⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨f, hf, rfl⟩), ?_⟩
        rw [h2, h8, ← hτσ]; rcases sτ with h | h <;> rw [h] <;> ring
      · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), by rw [h2, h8, h9]⟩

end CriticalFK.P1345
