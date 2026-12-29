import CriticalFK.S48DefsFinite

/-! A run reads only finitely many tape entries. Each peeling step removes
at least two darts, and every child has at most the parent's number of darts. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P492
open S48

theorem diskDart_finite {p : ℕ} (D : S03.Disk p) : Finite (S03.DiskDart D) := by
  cases D <;> dsimp [S03.DiskDart] <;> infer_instance
attribute [local instance] diskDart_finite

def dartCount (D : S08.Filling) : ℕ := Nat.card (S03.DiskDart D.2)

theorem perimeter_le_dartCount (D : S08.Filling) : D.1 ≤ dartCount D := by
  rcases D with ⟨p, u | ⟨e, T, hT⟩⟩
  · simpa [u.property] using (Nat.zero_le (dartCount ⟨p, .inl u⟩))
  · change p ≤ Nat.card (ST1.Dart e)
    rw [← hT.2.1, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _

theorem attach_dartCount {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) : dartCount C.filling + dartCount E.filling + 2 ≤ dartCount D := by
  cases s with
  | bridge a j =>
    cases a with
    | left =>
      obtain ⟨-, E₀, r, e, -⟩ := h
      have hr := Nat.card_congr r
      have he := Nat.card_congr e
      simp only [I01.BridgeDart, Nat.card_sum, show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card]] at he
      change dartCount E.filling = dartCount E₀ at hr
      change dartCount C.filling + dartCount E₀ + 2 = dartCount D at he
      omega
    | right =>
      obtain ⟨-, E₀, r, e, -⟩ := h
      have hr := Nat.card_congr r
      have he := Nat.card_congr e
      simp only [I01.BridgeDart, Nat.card_sum, show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card]] at he
      change dartCount E.filling = dartCount E₀ at hr
      change dartCount E₀ + dartCount C.filling + 2 = dartCount D at he
      omega
  | face a runs =>
    obtain ⟨-, -, E₀, r, e, -⟩ := h
    have hr := Nat.card_congr r
    have he := Nat.card_congr e
    simp only [I01.FaceDart, Nat.card_sum, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card]] at he
    change dartCount E.filling = dartCount E₀ at hr
    change dartCount C.filling + dartCount E₀ + 2 + _ = dartCount D at he
    omega

theorem run_bounds {D : S08.Filling} {E : Piece D} {b w l}
    (h : Run D E b w l) : w.length ≤ dartCount E.filling ∧
      ∀ P ∈ l, dartCount P.filling ≤ dartCount E.filling := by
  induction h with
  | stop E b hb => exact ⟨Nat.zero_le _, by simp⟩
  | step U b c a w l C E hU hc hC ha hr ih =>
    have hcard := attach_dartCount ha
    change w.length ≤ dartCount E.filling ∧ _ at ih
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · change dartCount C.filling ≤ dartCount U.filling
      omega
    · exact (ih.2 P hP).trans (by change dartCount E.filling ≤ dartCount U.filling; omega)

#print axioms run_bounds
end CriticalFK.P492
