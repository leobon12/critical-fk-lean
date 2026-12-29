import CriticalFK.P2254Run
import CriticalFK.P2254Clear
import CriticalFK.P2180Shape

/-! P2254, for `P2180.Gap1`: if the contacts with a number b > 0 are finitely many arcs, each empty or long (`AllLong`), then there are no short arcs,
whatever orientation σ the shape of the contacts allows. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2254
open CriticalFK.P2180 P1647 P1645

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)}

/-- The contacts (d, b) with b > 0 are finitely many arcs over b, each empty or long. -/
def AllLong (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) : Prop := ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
  Runs (fun lo hi => Clear P fun j => hi j - lo j) τ fun j b d => 0 < b ∧ ∃ d' b' : ℕ, Con (S j) (T j) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- One lower bound for the lengths of all arcs which are not empty. -/
theorem least_len (hP : Tendsto P atTop atTop) (L : List Tri) (hL : ∀ a ∈ L, Clear P fun j => a.2.1 j - a.1 j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ L, a.1 j < a.2.1 j → δ * P j ≤ ((a.2.1 j - a.1 j : ℤ) : ℝ) := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a L ih =>
    obtain ⟨δ, h0, h1⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rcases (hL a List.mem_cons_self).len hP with h2 | ⟨δ', h3, h4⟩
    · refine ⟨δ, h0, ?_⟩
      filter_upwards [h1, h2] with j k1 k2 b hb hlt
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact k1 b hb hlt
    · refine ⟨min δ δ', lt_min h0 h3, ?_⟩
      filter_upwards [h1, h4, hP.eventually_gt_atTop 0] with j k1 k2 k3 b hb hlt
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) k3.le).trans k2
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) k3.le).trans (k1 b hb hlt)

/-- Contacts with b > 0 lie in long arcs, in the orientation of the arcs. -/
theorem AllLong.run (hP : Tendsto P atTop atTop) (H : AllLong P S T) : ∃ σ : Bool, NoShort P S T σ := by
  obtain ⟨τ, hτ, L, h1, h2⟩ := H
  obtain ⟨δ, h3, h4⟩ := least_len hP L h1
  refine ⟨decide (τ = -1), fun d b hb => ⟨δ, h3, ?_⟩⟩
  have e : sg (decide (τ = -1)) = τ := by rcases hτ with rfl | rfl <;> simp [sg]
  rw [e]
  filter_upwards [hb, h2, h4] with j ⟨k1, k2⟩ k3 k4
  obtain ⟨a, ha, u1, u2, u3⟩ := (k3 (b j) (d j)).1 ⟨by exact_mod_cast k2, _, _, k1, rfl, rfl⟩
  have k5 := k4 a ha (by omega)
  have arc : ∀ f : ℤ, a.1 j ≤ f → f < a.2.1 j → ∃ d' b' : ℕ, Con (S j) (T j) d' b' ∧ (d' : ℤ) = a.2.2 j + τ * f ∧ (b' : ℤ) = f := fun f v1 v2 =>
    ((k3 f _).2 ⟨a, ha, v1, v2, rfl⟩).2
  obtain ⟨x, -, -, x1, -⟩ := arc (a.1 j) le_rfl (by omega)
  obtain ⟨y, -, -, y1, -⟩ := arc (a.2.1 j - 1) (by omega) (by omega)
  rcases hτ with rfl | rfl
  · refine ⟨x, y + 1, by omega, by omega, ?_, fun e e1 e2 => ?_⟩
    · have : ((y + 1 : ℕ) : ℤ) - x = a.2.1 j - a.1 j := by push_cast; omega
      calc δ * P j ≤ _ := k5
        _ = _ := by rw [← this]; push_cast; ring
    · obtain ⟨d', b', v1, v2, v3⟩ := arc (e - a.2.2 j) (by omega) (by omega)
      obtain rfl : d' = e := by omega
      exact ⟨b', v1, by omega⟩
  · refine ⟨y, x + 1, by omega, by omega, ?_, fun e e1 e2 => ?_⟩
    · have : ((x + 1 : ℕ) : ℤ) - y = a.2.1 j - a.1 j := by push_cast; omega
      calc δ * P j ≤ _ := k5
        _ = _ := by rw [← this]; push_cast; ring
    · obtain ⟨d', b', v1, v2, v3⟩ := arc (a.2.2 j - e) (by omega) (by omega)
      obtain rfl : d' = e := by omega
      exact ⟨b', v1, by omega⟩

/-- A long arc has only one orientation. -/
theorem one_way (hP : Tendsto P atTop atTop) {σ σ' : Bool} (H : Shape P S T σ) {d b : ℕ → ℕ} (h : LongRun P S T σ' d b) : σ' = σ := by
  by_contra hne
  have hs : sg σ' = - sg σ := by cases σ <;> cases σ' <;> first | exact absurd rfl hne | rfl
  obtain ⟨-, -, K, -, -, L, -, h2⟩ := H
  obtain ⟨δ, h3, h4⟩ := h
  obtain ⟨j, k1, ⟨lo, hi, u1, u2, u3, u4⟩, k3⟩ := (h2.and (h4.and (hP.eventually_gt_atTop (L.length / δ)))).exists
  have key : ∀ e : ℕ, ∃ a : Tri, lo ≤ e → e < hi → a ∈ L ∧ (b j : ℤ) + sg σ' * ((e : ℤ) - d j) = a.2.2 j + sg σ * e := fun e => by
    by_cases he : lo ≤ e ∧ e < hi
    · obtain ⟨f, v1, v2⟩ := u4 e he.1 he.2
      obtain ⟨a, ha, -, -, v3⟩ := (k1 e f).1 ⟨e, f, v1, rfl, rfl⟩
      exact ⟨a, fun _ _ => ⟨ha, by rw [← v2, v3]⟩⟩
    · exact ⟨default, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
  choose g hg using key
  have card := Finset.card_le_card_of_injOn (s := Finset.Ico lo hi) (t := L.toFinset) g
    (fun e he => List.mem_toFinset.2 (hg e (Finset.mem_Ico.1 he).1 (Finset.mem_Ico.1 he).2).1) (fun e he e' he' hee => by
      have he := Finset.mem_Ico.1 he
      have he' := Finset.mem_Ico.1 he'
      have v1 := (hg e he.1 he.2).2
      have v2 := (hg e' he'.1 he'.2).2
      rw [hee] at v1
      rw [hs] at v1 v2
      cases σ <;> simp only [sg, Bool.false_eq_true, ite_true, ite_false] at v1 v2 <;> omega)
  rw [Nat.card_Ico] at card
  have c1 : hi - lo ≤ L.length := card.trans (List.toFinset_card_le L)
  have c2 : (hi : ℝ) - lo ≤ L.length := by
    have : (hi : ℤ) - lo ≤ L.length := by omega
    exact_mod_cast this
  rw [div_lt_iff₀ h3] at k3
  linarith [mul_comm δ (P j)]

/-- **No short arcs.** -/
theorem AllLong.noShort (hP : Tendsto P atTop atTop) (H : AllLong P S T) {σ : Bool} (h : Shape P S T σ) : NoShort P S T σ := fun d b hb => by
  obtain ⟨σ', h'⟩ := H.run hP
  have h1 := h' d b hb
  obtain rfl := one_way hP h h1
  exact h1

end CriticalFK.P2254
