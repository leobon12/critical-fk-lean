import CriticalFK.P560Runs
import CriticalFK.P1159Axes

/-! P1693: ranks in sorted lists, and the jumps of a limit of paths. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159

section lists
variable {A : Type*}

/-- In a list with decreasing sizes the large members come first. -/
theorem filter_prefix (f : A → ℕ) (κ : ℝ) : ∀ {l : List A}, l.Pairwise (fun a b => f a ≥ f b) → ∀ {r : ℕ},
    r < (l.filter fun a => decide (κ < f a)).length → l[r]? = (l.filter fun a => decide (κ < f a))[r]?
  | [], _, r, h => by simp at h
  | a :: l, hl, r, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    by_cases ha : κ < f a
    · rw [List.filter_cons_of_pos (by simpa using ha)] at h ⊢
      cases r with
      | zero => rfl
      | succ r => simpa using filter_prefix f κ h2 (r := r) (by simpa using h)
    · have h3 : l.filter (fun a => decide (κ < f a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have h4 : (f b : ℝ) ≤ f a := by exact_mod_cast h1 b hb
        simp only [decide_eq_true_eq]; linarith
      rw [List.filter_cons_of_neg (by simpa using ha), h3] at h
      simp at h

theorem sorted_size (f : A → ℕ) (l : List A) : (l.mergeSort fun a b => decide (f a ≥ f b)).Pairwise fun a b => f a ≥ f b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (f a ≥ f b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact h.imp fun h => by simpa using h

/-- **Ranks**: the list l, sorted by size, begins with the members of k, if the large members of l are those of k. -/
theorem rank_eq (f : A → ℕ) (κ : ℝ) {l k : List A} (h : (l.filter fun a => decide (κ < f a)).Perm k)
    (hk : k.Pairwise fun a b => a = b ∨ f a > f b) {r : ℕ} (hr : r < k.length) :
    (l.mergeSort fun a b => decide (f a ≥ f b))[r]? = k[r]? := by
  set s := l.mergeSort fun a b => decide (f a ≥ f b) with hs
  have h1 : (s.filter fun a => decide (κ < f a)).Perm k := ((List.mergeSort_perm l _).filter _).trans h
  have h2 : s.filter (fun a => decide (κ < f a)) = k := by
    have k1 : k.Pairwise fun a b => f a ≥ f b := hk.imp fun h => h.elim (fun h => h ▸ le_rfl) le_of_lt
    have k2 : ∀ a ∈ k, ∀ b ∈ k, f a = f b → a = b := by
      intro a ha b hb hab
      by_contra hne
      have k3 : k.Pairwise fun a b => f a = f b → a = b := hk.imp fun h h' => h.resolve_right (by omega)
      exact hne (k3.forall_of_forall_of_flip (fun _ _ _ => rfl) (k3.imp fun h h' => (h h'.symm).symm |>.symm ▸ rfl) ha hb hab)
    refine h1.eq_of_pairwise (le := fun a b => f a ≥ f b) (fun a b ha hb h3 h4 => ?_) ((sorted_size f l).filter _) k1
    exact k2 a (h1.mem_iff.1 ha) b hb (le_antisymm h4 h3)
  rw [filter_prefix f κ (sorted_size f l) (by rw [← hs, h2]; exact hr), ← hs, h2]

end lists

/-- **A jump of size g**: it is in the limit exactly if it is there from some size on; otherwise it is absent from some size on. -/
theorem jump_iff {W : ℕ → S12.SidePath} {w : S12.SidePath} (h : Tendsto W atTop (𝓝 w)) {g : ℝ} (hg : 0 < g)
    {q : ℕ → Prop} (K : ℝ≥0) (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, q j → ∃ θ ≤ K, abs (|G (W j) θ| - g) ≤ ε)
    (hB : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ θ, abs (|G (W j) θ| - g) ≤ ε → q j) :
    ((∃ σ, |G w σ| = g) ∧ ∀ᶠ j in atTop, q j) ∨ ((¬ ∃ σ, |G w σ| = g) ∧ ∀ᶠ j in atTop, ¬ q j) := by
  have near := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h
  by_cases hs : ∃ σ, |G w σ| = g
  · refine Or.inl ⟨hs, ?_⟩
    obtain ⟨σ, hs⟩ := hs
    obtain ⟨ε, he, hB⟩ := hB
    filter_upwards [hB, near (ε / 4) (by positivity) σ] with j h1 ⟨l, _, h2⟩
    refine h1 (l σ) ?_
    rw [← hs]
    exact (abs_abs_sub_abs_le _ _).trans ((jump_near (by positivity) h2 le_rfl).trans (by linarith))
  · refine Or.inr ⟨hs, ?_⟩
    push Not at hs
    have hfin := finite_big w (K + 1) (half_pos hg)
    obtain ⟨δ, hd, hδ⟩ := finset_gap hfin.toFinset fun σ => |G w σ| - g
    set ε : ℝ := min (min (δ / 6) (g / 12)) 1 with hε
    have he : 0 < ε := by positivity
    have e1 : ε ≤ δ / 6 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : ε ≤ g / 12 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : ε ≤ 1 := min_le_right _ _
    filter_upwards [hA ε he, near ε he (K + 1)] with j h1 ⟨l, h2, h3⟩ hq
    obtain ⟨θ, h4, h5⟩ := h1 hq
    obtain ⟨σ, rfl⟩ := l.surjective θ
    have h6 : σ ≤ K + 1 := by
      have h7 := (abs_le.1 (h2 σ)).1
      have h8 : (l σ : ℝ) ≤ K := by exact_mod_cast h4
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h7 : abs (|G w σ| - g) ≤ 5 * ε := by
      have h8 := (abs_abs_sub_abs_le _ _).trans (jump_near he.le h3 h6)
      rw [abs_le] at h5 h8 ⊢
      constructor <;> linarith [h5.1, h5.2, h8.1, h8.2]
    have h8 := hδ σ (hfin.mem_toFinset.2 ⟨h6, by linarith [(abs_le.1 h7).1]⟩) (sub_ne_zero.2 (hs σ))
    linarith

end CriticalFK.P1693
#print axioms CriticalFK.P1693.rank_eq
#print axioms CriticalFK.P1693.jump_iff
