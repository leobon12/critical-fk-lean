import CriticalFK.P70Flags

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem seam_component {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (interfaceGraph M.1.val M.2).connectedComponentMk (seam M t) =
      (interfaceGraph M.1.val M.2).connectedComponentMk t := by
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact ⟨seam_ne M t, Or.inr (Or.inr rfl)⟩

theorem link_component {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (interfaceGraph M.1.val M.2).connectedComponentMk (across M.1.val 1 t) =
      (interfaceGraph M.1.val M.2).connectedComponentMk t := by
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact ⟨across_ne _ _ _, Or.inr (Or.inl rfl)⟩

/-- A seam-invariant collection has an even number of flags. -/
theorem seam_stable_card {n : ℕ+} (M : Decorated n) (s : Finset (Flag n))
    (hs : ∀ t, seam M t ∈ s ↔ t ∈ s) : s.card = 2 * (s.card / 2) := by
  have he : (s.filter (fun t => t.2 = true)).card =
      (s.filter (fun t => t.2 ≠ true)).card := by
    apply Finset.card_bij (fun t _ => seam M t)
    · intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨(hs t).2 ht.1, by simp [seam_bit, ht.2]⟩
    · intro t ht u hu h
      exact (seam_involutive M).injective h
    · intro t ht
      simp only [Finset.mem_filter] at ht
      refine ⟨seam M t, ?_, seam_involutive M t⟩
      simp only [Finset.mem_filter]
      exact ⟨(hs t).2 ht.1, by
        rw [seam_bit]
        cases hb : t.2 <;> simp_all⟩
  have hh := Finset.card_filter_add_card_filter_not (s := s) (fun t => t.2 = true)
  rw [he] at hh
  have heven : s.card = 2 * (s.filter (fun t => t.2 ≠ true)).card := by
    simpa only [two_mul, ne_eq] using hh.symm
  rw [heven]
  omega

def interfaceFlags {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : Finset (Flag n) :=
  Finset.univ.filter (fun t => (interfaceGraph M.1.val M.2).connectedComponentMk t = L)

theorem interfaceFlags_nonempty {n : ℕ+} (M : Decorated n)
    (L : Interface M.1.val M.2) : (interfaceFlags M L).Nonempty := by
  refine L.ind ?_
  intro t
  exact ⟨t, by simp [interfaceFlags]⟩

theorem interface_flags_count {n : ℕ+} (M : Decorated n)
    (L : Interface M.1.val M.2) :
    (interfaceFlags M L).card = 2 * (bluePerimeter M L + redPerimeter M L) := by
  let blue := (interfaceFlags M L).filter (fun t => t.1.1 ∈ M.2)
  let red := (interfaceFlags M L).filter (fun t => t.1.1 ∉ M.2)
  have hb : blue.card = 2 * (blue.card / 2) := by
    apply seam_stable_card M
    intro t
    simp [blue, interfaceFlags, seam_component, seam_edge]
  have hr : red.card = 2 * (red.card / 2) := by
    apply seam_stable_card M
    intro t
    simp [red, interfaceFlags, seam_component, seam_edge]
  have hsum : blue.card + red.card = (interfaceFlags M L).card :=
    Finset.card_filter_add_card_filter_not (s := interfaceFlags M L) (fun t => t.1.1 ∈ M.2)
  have hblue : blue.card / 2 = bluePerimeter M L := by
    simp only [blue, interfaceFlags, Finset.filter_filter, bluePerimeter]
  have hred : red.card / 2 = redPerimeter M L := by
    simp only [red, interfaceFlags, Finset.filter_filter, redPerimeter]
  omega

theorem interface_perimeter_positive {n : ℕ+} (M : Decorated n)
    (L : Interface M.1.val M.2) : 0 < bluePerimeter M L + redPerimeter M L := by
  have h := Finset.card_pos.mpr (interfaceFlags_nonempty M L)
  rw [interface_flags_count] at h
  omega

#print axioms interface_flags_count
#print axioms interface_perimeter_positive
end CriticalFK.P70
