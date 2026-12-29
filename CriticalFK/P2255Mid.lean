import CriticalFK.P2180Shape

/-! P2255, part 5: a long arc of contacts contains two neighbouring contacts which are far from both ends of both interfaces (`mid_of`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2255
open P2180 (Lim LongRun Con sg)

/-- The numbers of F are different; there is no gap in them below its length, up to a small part of the scale; F has the length L. -/
structure Whole (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) (L : ℝ) : Prop where
  sorted : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2
  size : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)
  full : ∀ ψ < L, ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * P j → ∃ v, (v,n) ∈ F j

variable {P : ℕ → ℝ} {S T F : ℕ → List (ℕ × ℕ)} {L M : ℝ}

/-- A long interval of numbers of F begins far below the end of F. -/
theorem Whole.low (hP : Tendsto P atTop atTop) (H : Whole P F L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ u N : ℕ, (∀ e, u ≤ e → e < u + N → ∃ v, (v,e) ∈ F j) → η * P j ≤ N → (u : ℝ) ≤ (L - η / 2) * P j := by
  filter_upwards [H.sorted, H.full (L - η / 2) (by linarith), H.size.eventually_lt_const (show L < L + η / 4 by linarith), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (4 / η)] with j k1 k2 k3 k0 k4 u N h hN
  by_contra hu
  push Not at hu
  rw [div_lt_iff₀ k0] at k3
  rw [div_lt_iff₀ hη] at k4
  set m := ⌊(L - η / 2) * P j⌋₊ with hm
  have m1 : (L - η / 2) * P j < m + 1 := Nat.lt_floor_add_one _
  have hsub : List.range' 1 m ++ List.range' u N ⊆ (F j).map Prod.snd := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · rw [List.mem_range'_1] at hd
      have h0 : 0 < m := by omega
      have h2 : (d : ℝ) ≤ (L - η / 2) * P j := le_trans (by exact_mod_cast (show d ≤ m by omega)) (Nat.floor_le (Nat.pos_of_floor_pos h0).le)
      obtain ⟨v, hv⟩ := k2 d (by omega) h2
      exact List.mem_map.2 ⟨_, hv, rfl⟩
    · rw [List.mem_range'_1] at hd
      obtain ⟨v, hv⟩ := h d hd.1 hd.2
      exact List.mem_map.2 ⟨_, hv, rfl⟩
  have nd : (List.range' 1 m ++ List.range' u N).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range', List.nodup_range', fun a ha b hb e => ?_⟩
    rw [List.mem_range'_1] at ha hb
    have h0 : 0 < m := by omega
    have h2 : (m : ℝ) ≤ (L - η / 2) * P j := Nat.floor_le (Nat.pos_of_floor_pos h0).le
    have : m < u := by exact_mod_cast h2.trans_lt hu
    omega
  have h1 := (List.subperm_of_subset nd hsub).length_le
  rw [List.length_append, List.length_range', List.length_range', List.length_map] at h1
  have h2 : (m : ℝ) + N ≤ (F j).length := by exact_mod_cast h1
  nlinarith

/-- Two neighbouring contacts between α and β, on the line of the contact (d,b), and all contacts between them and (d,b). -/
def Mid (S T : List (ℕ × ℕ)) (σ : Bool) (α β α' β' : ℝ) (d b : ℕ) : Prop :=
  ∃ e₁ f₁ f₂ : ℕ, Con S T e₁ f₁ ∧ Con S T (e₁ + 1) f₂ ∧ (f₁ : ℤ) = b + sg σ * ((e₁ : ℤ) - d) ∧ (f₂ : ℤ) = f₁ + sg σ ∧ α ≤ e₁ ∧ (e₁ : ℝ) + 1 ≤ β ∧ α' ≤ f₁ ∧ (f₁ : ℝ) ≤ β' ∧ α' ≤ f₂ ∧ (f₂ : ℝ) ≤ β' ∧
    ∀ e : ℕ, min d e₁ ≤ e → e ≤ max d e₁ → ∃ f, Con S T e f ∧ (f : ℤ) = b + sg σ * ((e : ℤ) - d)

theorem mid_of (hP : Tendsto P atTop atTop) (HS : Whole P S L) (HT : Whole P T M) {σ : Bool} {d b : ℕ → ℕ} (h : LongRun P S T σ d b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, Mid (S j) (T j) σ (η * P j) ((L - η) * P j) (η * P j) ((M - η) * P j) (d j) (b j) := by
  obtain ⟨δ, d0, h⟩ := h
  refine ⟨δ / 8, by linarith, ?_⟩
  filter_upwards [h, HS.low hP (show 0 < δ / 4 by linarith), HT.low hP (show 0 < δ / 4 by linarith), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (32 / δ)] with j ⟨lo, hi, h1, h2, h3, H⟩ kS kT k0 k1
  rw [div_lt_iff₀ d0] at k1
  have big : (32 : ℝ) < (hi : ℝ) - lo := by linarith
  have big' : lo + 32 < hi := by
    have : ((lo + 32 : ℕ) : ℝ) < hi := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, hi = lo + 2 * m ∨ hi = lo + 2 * m + 1 := ⟨(hi - lo) / 2, by omega⟩
  have hm' : (hi : ℝ) ≤ lo + 2 * m + 1 := by
    have : hi ≤ lo + 2 * m + 1 := by omega
    exact_mod_cast this
  have M1 : δ / 4 * P j ≤ ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hm2 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
  obtain ⟨f₁, a1, a2⟩ := H (lo + m) (by omega) (by omega)
  obtain ⟨f₂, b1, b2⟩ := H (lo + m + 1) (by omega) (by omega)
  -- the consuming side
  have side : δ / 4 * P j ≤ f₁ ∧ δ / 4 * P j ≤ f₂ ∧ (f₁ : ℝ) ≤ (M - δ / 4 / 2) * P j ∧ (f₂ : ℝ) ≤ (M - δ / 4 / 2) * P j := by
    obtain ⟨g₀, c1, c2⟩ := H lo le_rfl (by omega)
    obtain ⟨g₁, d1, d2⟩ := H (lo + 2 * m - 1) (by omega) (by omega)
    have num : ∀ e : ℕ, lo ≤ e → e < hi → ∀ f : ℕ, (f : ℤ) = b j + sg σ * ((e : ℤ) - d j) → ∃ v, (v,f) ∈ T j := fun e e1 e2 f hf => by
      obtain ⟨f', ⟨v, -, q1⟩, q2⟩ := H e e1 e2
      obtain rfl : f' = f := by exact_mod_cast q2.trans hf.symm
      exact ⟨v, q1⟩
    cases σ
    · simp only [sg, Bool.false_eq_true, ite_false, one_mul] at a2 b2 c2 d2 num
      refine ⟨M1.trans (by exact_mod_cast (show m - 1 ≤ f₁ by omega)), M1.trans (by exact_mod_cast (show m - 1 ≤ f₂ by omega)), ?_, ?_⟩
      · exact kT f₁ (m - 1) (fun e e1 e2 => num (lo + m + (e - f₁)) (by omega) (by omega) e (by push_cast; omega)) M1
      · exact kT f₂ (m - 1) (fun e e1 e2 => num (lo + m + 1 + (e - f₂)) (by omega) (by omega) e (by push_cast; omega)) M1
    · simp only [sg, ite_true] at a2 b2 c2 d2 num
      refine ⟨M1.trans (by exact_mod_cast (show m - 1 ≤ f₁ by omega)), ?_, ?_, ?_⟩
      · have : m - 2 ≤ f₂ := by omega
        have h5 : ((m - 2 : ℕ) : ℝ) ≤ f₂ := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at h5
        push_cast at h5
        linarith
      · exact kT f₁ (m - 1) (fun e e1 e2 => num (lo + m - (e - f₁)) (by omega) (by omega) e (by push_cast [Nat.cast_sub (show e - f₁ ≤ lo + m by omega), Nat.cast_sub e1]; omega)) M1
      · exact kT f₂ (m - 1) (fun e e1 e2 => num (lo + m + 1 - (e - f₂)) (by omega) (by omega) e (by push_cast [Nat.cast_sub (show e - f₂ ≤ lo + m + 1 by omega), Nat.cast_sub e1]; omega)) M1
  have pos := mul_pos d0 k0
  have up : ((lo + m + 1 : ℕ) : ℝ) ≤ (L - δ / 4 / 2) * P j := kS (lo + m + 1) (m - 1) (fun e e1 e2 => by
    obtain ⟨f, ⟨v, q, -⟩, -⟩ := H e (by omega) (by omega)
    exact ⟨v, q⟩) M1
  have lo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
  have e8 : δ / 4 / 2 = δ / 8 := by ring
  rw [e8] at up side
  obtain ⟨s1, s2, s3, s4⟩ := side
  refine ⟨lo + m, f₁, f₂, a1, b1, a2, ?_, ?_, ?_, ?_, s3, ?_, s4, fun e e1 e2 => H e (by omega) (by omega)⟩
  · rw [b2, a2]; push_cast; ring
  · push_cast; linarith
  · push_cast at up ⊢; exact up
  · linarith
  · linarith

end CriticalFK.P2255
