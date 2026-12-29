import CriticalFK.P73TriangleCounts

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv P84 P84.RingData

variable {R I : Type} [Finite R] [Finite I] (G : RingData R I)

theorem ring_outer_cycle (x : R) (hx : ∀ i, G.base i ≠ x) (y : G.Y) :
    G.nextP.SameCycle (.inl x) y ↔ ∃ z, y = .inl z ∧ G.p.SameCycle x z := by
  constructor
  · intro h
    obtain ⟨z, hz, -, hc⟩ := same_forward (p := G.nextP)
      (fun y => ∃ z, y = .inl z ∧ (∀ i, G.base i ≠ z) ∧ G.p.SameCycle x z)
      (by rintro _ ⟨z, rfl, hn, hc⟩
          exact ⟨_, G.gNext_out z hn, G.p_out z hn, hc.apply_right⟩)
      h ⟨x, rfl, hx, .rfl⟩
    exact ⟨z, hz, hc⟩
  · rintro ⟨z, rfl, h⟩
    refine (same_forward (p := G.p)
      (fun z => (∀ i, G.base i ≠ z) ∧ G.nextP.SameCycle (.inl x) (.inl z))
      ?_ h ⟨hx, .rfl⟩).2
    rintro z ⟨hn, hc⟩
    refine ⟨G.p_out z hn, ?_⟩
    have ht := hc.apply_right
    change G.nextP.SameCycle _ (G.gNext (.inl z)) at ht
    rwa [G.gNext_out z hn] at ht

def ringOuterEquiv (x : R) (hx : ∀ i, G.base i ≠ x) :
    {z : R // G.p.SameCycle x z} ≃ {y : G.Y // G.nextP.SameCycle (.inl x) y} :=
  Equiv.ofBijective (fun z => ⟨.inl z.val, (ring_outer_cycle G x hx _).mpr ⟨z.val, rfl, z.property⟩⟩)
    ⟨fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), by
      rintro ⟨y, hy⟩
      obtain ⟨z, rfl, hz⟩ := (ring_outer_cycle G x hx y).mp hy
      exact ⟨⟨z, hz⟩, rfl⟩⟩

theorem ring_outer_period (x : R) (hx : ∀ i, G.base i ≠ x) :
    Function.minimalPeriod G.nextP (.inl x) = Function.minimalPeriod G.p x := by
  simp only [← cycleSize_eq_period, cycleSize]
  exact (Nat.card_congr (ringOuterEquiv G x hx)).symm

theorem ring_tri_except (r : R) (hr : ∀ i, G.base i ≠ r) (cr : G.Y → Prop)
    (hl : ∀ i b, cr (.inr (i, b))) (hb : ∀ i, ¬ cr (.inl (G.base i)))
    (h : ∀ x, (∀ i, G.base i ≠ x) → ¬ G.p.SameCycle r x →
      Tri G.p (fun x => cr (.inl x)) x)
    (y : G.Y) (hy : ¬ G.nextP.SameCycle (.inl r) y) : Tri G.gNext cr y := by
  have hbase : ∀ i, Tri G.gNext cr (.inl (G.base i)) := by
    intro i
    unfold Tri
    rw [G.gNext_base, G.gNext_same, G.gNext_diff]
    exact ⟨rfl, by simp, Or.inl ⟨hb i, hl _ _, hl _ _⟩⟩
  rcases y with x | ⟨i, b⟩
  · by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx; exact hbase i
    · have h1 : ∀ i, G.base i ≠ x := fun i hi => hx ⟨i, hi⟩
      have h2 := G.p_out x h1
      have h3 := G.p_out _ h2
      obtain ⟨t1, t2, t3⟩ := h x h1 (fun hc => hy ((ring_outer_cycle G r hr _).mpr ⟨x, rfl, hc⟩))
      unfold Tri
      rw [G.gNext_out x h1, G.gNext_out _ h2, G.gNext_out _ h3]
      exact ⟨by rw [t1], fun he => t2 (Sum.inl.inj he), t3⟩
  · have h1 := (hbase i).next
    rw [G.gNext_base] at h1
    have h2 := h1.next
    rw [G.gNext_same] at h2
    by_cases hc : b = G.w i
    · rw [hc]; exact h1
    · have : b = !G.w i := by revert hc; cases b <;> cases G.w i <;> simp
      rw [this]; exact h2

theorem ring_coloring (cr : R → Prop) (c : R → Bool)
    (hc : Col G.a G.p cr c) (hb : ∀ i, c (G.base i) = G.w i) :
    Col G.gFlip G.gNext (Sum.elim cr (fun _ => True)) (Sum.elim c Prod.snd) := by
  constructor
  · rintro (x | ⟨i, b⟩)
    · change c (G.a x) = _
      rw [hc.1]
      by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, h1, h2⟩ := G.p_base i
        rw [G.gNext_base, h2, hb, h1]; rfl
      · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]; rfl
    · have h1 : Sum.elim c Prod.snd (G.gFlip (.inr (i, b))) = !b := by cases b <;> rfl
      rw [h1]
      by_cases h : b = G.w i
      · subst h; rw [G.gNext_same]; rfl
      · have : b = !G.w i := by revert h; cases b <;> cases G.w i <;> simp
        subst this
        rw [G.gNext_diff, Bool.not_not]; exact (hb i).symm
  · rintro (x | ⟨i, b⟩)
    · exact hc.2 x
    · refine iff_of_true trivial ?_
      cases b <;> simp [gFlip]

#print axioms ring_outer_cycle
#print axioms ring_tri_except
#print axioms ring_coloring
end CriticalFK.P73
