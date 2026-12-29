import CriticalFK.P1286Turns
import CriticalFK.P70BoundaryInterfaces
import CriticalFK.P490Cap

/-! P1434: a closed ring of flags is one interface, and its two perimeters are the numbers of
letters of the two kinds in the word of the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1434
open S03 ST1 P490

variable {n : ℕ+} {M : Decorated n} {w : List Bool}

/-- Flags indexed by the links of a ring with word `w`. -/
structure RingFlags (M : Decorated n) (w : List Bool) (t : Fin w.length × Bool → Flag n) : Prop where
  pos : 0 < w.length
  inj : Function.Injective t
  link : ∀ i, across M.1.val 1 (t (i, true)) = t (cyclicNext i, false)
  seam : ∀ i, S03.seam M (t (i, w[i])) = t (i, !w[i])
  bit : ∀ i, (t (i, w[i])).2 = decide ((t (i, w[i])).1.1 ∉ M.2)

namespace RingFlags
variable {t : Fin w.length × Bool → Flag n}

theorem seam_all (H : RingFlags M w t) (i : Fin w.length) (b : Bool) :
    S03.seam M (t (i, b)) = t (i, !b) := by
  by_cases h : b = w[i]
  · rw [h]; exact H.seam i
  · have h' : b = !w[i] := by revert h; cases b <;> cases w[i] <;> simp
    rw [h', ← H.seam i, P70.seam_involutive M, Bool.not_not]

theorem link_all (H : RingFlags M w t) (i : Fin w.length) (b : Bool) :
    ∃ y, across M.1.val 1 (t (i, b)) = t y := by
  cases b with
  | true => exact ⟨_, H.link i⟩
  | false =>
    refine ⟨(cyclicPrev i, true), ?_⟩
    have h := H.link (cyclicPrev i)
    rw [P84.next_prev] at h
    rw [← h, P70.across_involutive]

theorem closed (H : RingFlags M w t) {u v : Flag n} (hu : u ∈ range t)
    (h : (interfaceGraph M.1.val M.2).Adj u v) : v ∈ range t := by
  obtain ⟨⟨i, b⟩, rfl⟩ := hu
  have h1 : across M.1.val 1 (t (i, b)) ∈ range t := by
    obtain ⟨y, hy⟩ := H.link_all i b; exact ⟨y, hy.symm⟩
  have h2 : S03.seam M (t (i, b)) ∈ range t := ⟨_, (H.seam_all i b).symm⟩
  rcases h.2 with (h | h) | (h | h)
  · exact h ▸ h1
  · exact h ▸ h2
  · rw [← h, P70.across_involutive] at h1; exact h1
  · have h : S03.seam M v = t (i, b) := h
    rw [← h, P70.seam_involutive] at h2; exact h2

theorem adj_link (H : RingFlags M w t) (i : Fin w.length) :
    (interfaceGraph M.1.val M.2).Adj (t (i, true)) (t (cyclicNext i, false)) := by
  rw [← H.link i]
  exact ⟨(P70.across_ne _ _ _).symm, Or.inl (Or.inl rfl)⟩

theorem adj_seam (H : RingFlags M w t) (i : Fin w.length) :
    (interfaceGraph M.1.val M.2).Adj (t (i, false)) (t (i, true)) := by
  have h := H.seam_all i false
  change _ = t (i, true) at h
  rw [← h]
  exact ⟨(P70.seam_ne _ _).symm, Or.inl (Or.inr rfl)⟩

/-- All flags of the ring are on one interface. -/
theorem same (H : RingFlags M w t) (x : Fin w.length × Bool) :
    (interfaceGraph M.1.val M.2).connectedComponentMk (t x) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (t (⟨0, H.pos⟩, true)) := by
  have hs := fun i => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (H.adj_seam i)
  have hl := fun i => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (H.adj_link i)
  have h : ∀ i, (interfaceGraph M.1.val M.2).connectedComponentMk (t (i, true)) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (t (⟨0, H.pos⟩, true)) :=
    cyclic_ind (i₀ := ⟨0, H.pos⟩) rfl rfl fun i ih => by rw [← hs, ← hl, ih]
  obtain ⟨i, _ | _⟩ := x
  · rw [hs, h]
  · exact h i

/-- The ring is the whole interface. -/
theorem comp_iff (H : RingFlags M w t) (x : Fin w.length × Bool) (u : Flag n) :
    (interfaceGraph M.1.val M.2).connectedComponentMk u =
      (interfaceGraph M.1.val M.2).connectedComponentMk (t x) ↔ u ∈ range t := by
  constructor
  · intro h
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h.symm
    have : ∀ {a b : Flag n}, (interfaceGraph M.1.val M.2).Walk a b → a ∈ range t → b ∈ range t := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (H.closed ha h)
    exact this p ⟨x, rfl⟩
  · rintro ⟨y, rfl⟩
    rw [H.same y, H.same x]

/-- The bit of a link is its second index, up to one global exchange. -/
theorem bits (H : RingFlags M w t) : ∃ c, ∀ i b, (t (i, b)).2 = xor b c := by
  refine ⟨!(t (⟨0, H.pos⟩, true)).2, ?_⟩
  have hs : ∀ i, (t (i, true)).2 = !(t (i, false)).2 := fun i => by
    have h := H.seam_all i false
    change _ = t (i, true) at h
    rw [← h, P70.seam_bit]
  have hl : ∀ i, (t (cyclicNext i, false)).2 = !(t (i, true)).2 := fun i => by
    rw [← H.link, P70.across_bit]
  have h : ∀ i, (t (i, true)).2 = (t (⟨0, H.pos⟩, true)).2 :=
    cyclic_ind (i₀ := ⟨0, H.pos⟩) rfl rfl fun i ih => by rw [hs, hl, ih, Bool.not_not]
  intro i b
  have h1 := h i
  have h2 := hs i
  generalize (t (⟨0, H.pos⟩, true)).2 = c at *
  generalize (t (i, true)).2 = d at *
  cases b
  · generalize (t (i, false)).2 = g at *
    revert h1 h2; cases c <;> cases d <;> cases g <;> simp
  · subst h1; change (t (i, true)).2 = _
    have := h i
    revert h2; simp_all

/-- Blue links are the letters of one kind. -/
theorem blue (H : RingFlags M w t) : ∃ c, ∀ i b, (t (i, b)).1.1 ∈ M.2 ↔ w[i] = c := by
  obtain ⟨c, hc⟩ := H.bits
  refine ⟨c, fun i b => ?_⟩
  have he : (t (i, b)).1.1 = (t (i, w[i])).1.1 := by
    by_cases h : b = w[i]
    · rw [h]
    · have h' : b = !w[i] := by revert h; cases b <;> cases w[i] <;> simp
      rw [h', ← H.seam i, P70.seam_edge]
  have h1 := H.bit i
  rw [hc] at h1
  rw [he]
  by_cases h : (t (i, w[i])).1.1 ∈ M.2
  · simp only [h, not_true_eq_false, decide_false] at h1
    simp only [h, true_iff]
    revert h1; cases w[i] <;> cases c <;> simp
  · simp only [h, not_false_eq_true, decide_true] at h1
    simp only [h, false_iff]
    revert h1; cases w[i] <;> cases c <;> simp

theorem ct_card (w : List Bool) (c : Bool) :
    (Finset.univ.filter fun i : Fin w.length => w[i] = c).card = ct w c w.length := by
  have h : ∀ k (hk : k ≤ w.length),
      (Finset.univ.filter fun i : Fin w.length => i.val < k ∧ w[i] = c).card = ct w c k := by
    intro k
    induction k with
    | zero => intro _; simp [ct]
    | succ k ih =>
      intro hk
      have h1 := ct_succ c (⟨k, hk⟩ : Fin w.length)
      change ct w c (k+1) = ct w c k + _ at h1
      rw [h1, ← ih (by omega)]
      have h2 : (Finset.univ.filter fun i : Fin w.length => i.val < k+1 ∧ w[i] = c) =
          (Finset.univ.filter fun i : Fin w.length => i.val < k ∧ w[i] = c) ∪
          (if w[(⟨k, hk⟩ : Fin w.length)] = c then {⟨k, hk⟩} else ∅) := by
        ext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; split_ifs with h <;> simp <;> simpa using h
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          have h3 : i.val < k+1 ↔ i.val < k := by omega
          split_ifs <;> simp [hi] <;> omega
      rw [h2, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp
  rw [← h _ le_rfl]
  congr 1; ext i; simp

theorem card_links (H : RingFlags M w t) (x : Fin w.length × Bool) (P : Prop → Prop) (c : Bool)
    (hP : ∀ i b, P ((t (i, b)).1.1 ∈ M.2) ↔ w[i] = c) :
    (Finset.univ.filter (fun u : Flag n =>
      (interfaceGraph M.1.val M.2).connectedComponentMk u =
        (interfaceGraph M.1.val M.2).connectedComponentMk (t x) ∧ P (u.1.1 ∈ M.2))).card / 2 =
      ct w c w.length := by
  have h : (Finset.univ.filter (fun u : Flag n =>
      (interfaceGraph M.1.val M.2).connectedComponentMk u =
        (interfaceGraph M.1.val M.2).connectedComponentMk (t x) ∧ P (u.1.1 ∈ M.2))) =
      ((Finset.univ.filter fun i : Fin w.length => w[i] = c) ×ˢ (Finset.univ : Finset Bool)).image t := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, H.comp_iff, Finset.mem_image,
      Finset.mem_product, and_true, mem_range]
    constructor
    · rintro ⟨⟨⟨i, b⟩, rfl⟩, h⟩
      exact ⟨(i, b), (hP i b).1 h, rfl⟩
    · rintro ⟨⟨i, b⟩, h, rfl⟩
      exact ⟨⟨_, rfl⟩, (hP i b).2 h⟩
  rw [h, Finset.card_image_of_injective _ H.inj, Finset.card_product, ct_card]
  simp

/-- The two perimeters are the numbers of letters of the two kinds, in some order. -/
theorem perimeters (H : RingFlags M w t) (x : Fin w.length × Bool) : ∃ c,
    bluePerimeter M ((interfaceGraph M.1.val M.2).connectedComponentMk (t x)) = ct w c w.length ∧
      redPerimeter M ((interfaceGraph M.1.val M.2).connectedComponentMk (t x)) = ct w (!c) w.length := by
  obtain ⟨c, hc⟩ := H.blue
  have hb := H.card_links x (fun p => p) c hc
  have hr := H.card_links x (fun p => ¬p) (!c) (fun i b => by
    rw [hc]; cases w[i] <;> cases c <;> simp)
  refine ⟨c, ?_, ?_⟩
  · rw [← hb]; unfold bluePerimeter; congr!
  · rw [← hr]; unfold redPerimeter; congr!

end RingFlags
end CriticalFK.P1434
