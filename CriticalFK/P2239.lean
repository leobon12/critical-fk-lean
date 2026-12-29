import CriticalFK.P2239Count
import CriticalFK.P2239Near
import CriticalFK.P2130Count

/-! P2239: **`P2133.Gap2`**, labels which nobody uses up. An open label near Z which is not used up in the block is used up by no sweep and no terminal at all (`P2239Near`); such
labels are few (`P2239Count`), and a label has at most four places. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2239
open I01 S03 P1856 P2051 P2129 P2133

/-- **Labels which nobody uses up.** -/
theorem Gap2_of : CriticalFK.P2133.Gap2 := by
  refine ⟨fun c => 4 * bound (mosaicRequests c.key.requests), fun S Z δ hδ hF _ hZ hB => ?_⟩
  set A := {a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Used S a} with hA
  set M := ⌈δ * S.real.scale⌉₊ with hM
  rcases A.eq_empty_or_nonempty with h0 | ⟨a₀, h0⟩
  · rw [h0]; simp
  have hP : 0 < δ * S.real.scale := by
    obtain ⟨-, ⟨y, p, t, ht, -⟩, -⟩ := h0
    obtain ⟨i, r, H, -⟩ := num_of_flag ht
    exact mul_pos hδ ((adm hF).valid i r H.2).1
  have hM0 : 0 < M := Nat.ceil_pos.2 hP
  have hT : Thin S.real.sample (rq S) M := hB
  have few := lone_few (adm hF) hM0 hT
  set V := labs S.real.sample fun d => d ∈ Roots S.real.sample ∧ Lone S.real.sample S.real.scale (rq S) S.real.marks d with hV
  have key : ∀ a, ∃ v, a ∈ A → ∃ t, S.flag a = some t ∧ label S t = v ∧ v ∈ V := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨h1, h2, h3⟩ := ha
      obtain ⟨y, p, t, ht, hp⟩ := id h2
      exact ⟨label S t, fun _ => ⟨t, ht, rfl, t, rfl, open_roots hF h2 ht, fun i r hi hr => lone_of hF hZ h1 h2 h3 ht hi hr⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose f hf using key
  have h1 : A.encard ≤ V.encard * 4 := by
    refine P2130.fibre_count f (finite_of_encard_le_coe few) (fun a ha => ?_) fun v _ => ?_
    · obtain ⟨t, -, -, h⟩ := hf a ha; exact h
    · rcases eq_empty_or_nonempty {a ∈ A | f a = v} with h | ⟨a, ha, rfl⟩
      · rw [h]; simp
      obtain ⟨t, -, g1, -⟩ := hf a ha
      have hsub : {a' ∈ A | f a' = f a} ⊆ {a' | S.flag a' = some t} ∪ {a' | S.flag a' = some (seam S.map t)} := by
        rintro a' ⟨ha', e⟩
        obtain ⟨t', g2, g3, -⟩ := hf a' ha'
        rcases label_cases S (g1.trans (e.symm.trans g3.symm)) with rfl | rfl
        · exact .inl g2
        · exact .inr g2
      exact (encard_le_encard hsub).trans ((encard_union_le _ _).trans ((add_le_add (fibre_le hF _) (fibre_le hF _)).trans (by norm_num)))
  have h2 : A.encard ≤ ((4 * bound (rq S) * M : ℕ) : ℕ∞) := by
    refine h1.trans ((mul_le_mul_left few 4).trans ?_)
    exact_mod_cast (by ring_nf; exact le_rfl : bound (rq S) * M * 4 ≤ 4 * bound (rq S) * M)
  have h3 : (A.encard : ℝ≥0∞) ≤ ((4 * bound (rq S) * M : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
  refine h3.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hP.le).le (Nat.cast_nonneg _)

end CriticalFK.P2239
#print axioms CriticalFK.P2239.Gap2_of
