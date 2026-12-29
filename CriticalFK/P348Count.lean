import CriticalFK.P348Auto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! P348, deterministic part: the charges count all levels which have no good hit. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P348.Par
variable {P : Par}

/-- The states along a sequence of noises. -/
def path (P : Par) (s : St) (ξ Y : ℕ → ℝ) : ℕ → St
  | 0 => s
  | j + 1 => P.next (path P s ξ Y j) (ξ j) (Y j)

/-- Level l is met well before time m: small overshoot, small errors, the trial does not fail, and no early near miss. -/
def Hit (P : Par) (s : St) (ξ Y : ℕ → ℝ) (φ : ℕ → Prop) (m l : ℕ) : Prop :=
  ∃ j < m, (P.path s ξ Y j).l = l + 1 ∧ |(P.path s ξ Y j).x - P.u l| ≤ P.w / 8 ∧ P.e (P.path s ξ Y j) (Y j) ≤ P.w / 8 ∧
    ¬ φ j ∧ ∀ j', j' + P.L < j → (P.path s ξ Y j').x + P.e (P.path s ξ Y j') (Y j') < P.u l - P.w / 4

/-- The levels spoiled in one step. -/
def kill (P : Par) (s : St) (ξ Y : ℝ) (φ : Prop) : Finset ℕ :=
  if P.n ≤ s.l then ∅ else
    (if P.big s Y then {s.l - 1} ∪ (Finset.Icc (s.l + 1) (s.l + ⌊P.e s Y / P.w + 1 / 4⌋₊)) else ∅) ∪
    (if P.w / 8 ≤ ξ - P.d s then Finset.Ico s.l (P.next s ξ Y).l else ∅) ∪
    (if P.d s ≤ ξ ∧ P.L < s.a + 1 then {s.l} else ∅) ∪ (if s.fr ∧ φ then {s.l - 1} else ∅)

theorem u_sub (l l' : ℕ) : P.u l' - P.u l = P.w * ((l' : ℝ) - l) := by unfold u; ring

theorem card_kill (h : P.Ok) {s : St} (hs : P.Inv s) {ξ Y : ℝ} (hY : 0 ≤ Y) (φ : Prop) :
    ((P.kill s ξ Y φ).card : ℝ) ≤ P.ch s ξ Y φ := by
  have hw : 0 < P.w := by linarith [h.w]
  have he : 0 ≤ P.e s Y := mul_nonneg (by linarith [h.C0]) (add_nonneg hs.2.1 hY)
  unfold kill ch
  by_cases hn : P.n ≤ s.l
  · simp [hn]
  rw [if_neg hn, if_neg hn]
  refine (Nat.cast_le.2 ((Finset.card_union_le _ _).trans (add_le_add_left ((Finset.card_union_le _ _).trans
    (add_le_add_left (Finset.card_union_le _ _) _)) _))).trans ?_
  push_cast
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · split_ifs
    · refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
      rw [Finset.card_singleton, Nat.card_Icc]
      have h1 := Nat.floor_le (show 0 ≤ P.e s Y / P.w + 1 / 4 by positivity)
      have h2 : s.l + ⌊P.e s Y / P.w + 1 / 4⌋₊ + 1 - (s.l + 1) = ⌊P.e s Y / P.w + 1 / 4⌋₊ := by omega
      rw [h2]; push_cast; linarith
    · simp
  · split_ifs with h1
    · have hp : P.d s ≤ ξ := by linarith
      have hξ : 0 ≤ ξ := by linarith [hs.1]
      rw [next_eq_pass Y hp, Nat.card_Ico]
      have h3 := Nat.floor_le (show 0 ≤ (ξ - P.d s) / P.w from div_nonneg (by linarith) hw.le)
      have h4 : (ξ - P.d s) / P.w ≤ ξ / P.w := div_le_div_of_nonneg_right (by linarith [hs.1]) hw.le
      have h2 : s.l + 1 + ⌊(ξ - P.d s) / P.w⌋₊ - s.l = 1 + ⌊(ξ - P.d s) / P.w⌋₊ := by omega
      simp only [h2]; push_cast; linarith
    · simp
  · split_ifs <;> simp
  · split_ifs <;> simp

section Path
variable {s : St} {ξ Y : ℕ → ℝ}

theorem path_inv (h : P.Ok) (hs : P.Inv s) (hY : ∀ j, 0 ≤ Y j) (j : ℕ) : P.Inv (P.path s ξ Y j) := by
  induction j with
  | zero => exact hs
  | succ j ih => exact next_inv (by linarith [h.w]) ih (hY j)

theorem l_step (j : ℕ) : (P.path s ξ Y j).l ≤ (P.path s ξ Y (j + 1)).l := by
  change _ ≤ (P.next _ _ _).l
  by_cases hp : P.d (P.path s ξ Y j) ≤ ξ j
  · rw [next_eq_pass _ hp]; simp only; omega
  · rw [next_eq_stay _ hp]

theorem l_mono : Monotone fun j => (P.path s ξ Y j).l := monotone_nat_of_le_succ l_step

/-- Before the last pass fewer levels were passed. -/
theorem age (h0 : s.a = 0) (j : ℕ) : ∀ j', j' + (P.path s ξ Y j).a < j → (P.path s ξ Y j').l < (P.path s ξ Y j).l := by
  induction j with
  | zero => intro j' h; omega
  | succ j ih =>
    intro j' h
    change j' + (P.next _ _ _).a < _ at h
    change _ < (P.next _ _ _).l
    by_cases hp : P.d (P.path s ξ Y j) ≤ ξ j
    · rw [next_eq_pass _ hp] at h ⊢
      have := l_mono (P := P) (s := s) (ξ := ξ) (Y := Y) (show j' ≤ j by simp only at h; omega)
      simp only at this ⊢; omega
    · rw [next_eq_stay _ hp] at h ⊢
      exact ih j' (by simp only at h; omega)

theorem hit_or_kill (h : P.Ok) (hs : P.Inv s) (hl : s.l = 0) (ha : s.a = 0) (hY : ∀ j, 0 ≤ Y j) (φ : ℕ → Prop)
    {m l : ℕ} (hm : P.n ≤ (P.path s ξ Y m).l) (hln : l + 1 < P.n)
    (hk : ∀ j < m, l ∉ P.kill (P.path s ξ Y j) (ξ j) (Y j) (φ j)) : P.Hit s ξ Y φ m l := by
  have hw : 0 < P.w := by linarith [h.w]
  have hex : ∃ J, l < (P.path s ξ Y J).l := ⟨m, by omega⟩
  set J := Nat.find hex with hJ
  have hJl : l < (P.path s ξ Y J).l := Nat.find_spec hex
  have hJm : J ≤ m := Nat.find_min' hex (by omega)
  have hJ0 : J ≠ 0 := by
    intro h0; rw [h0] at hJl; change l < s.l at hJl; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
  have hjl : (P.path s ξ Y j).l ≤ l := not_lt.1 (Nat.find_min hex (show j < J by omega))
  rw [hj] at hJl hJm
  have hjm : j < m := hJm
  set σ := P.path s ξ Y j with hσ
  have hnl : ¬ P.n ≤ σ.l := by omega
  have hkj := hk j hjm
  have hnext : P.path s ξ Y (j + 1) = P.next σ (ξ j) (Y j) := rfl
  have hJl' : l < (P.next σ (ξ j) (Y j)).l := hJl
  have hp : P.d σ ≤ ξ j := by
    by_contra hp; rw [next_eq_stay _ hp] at hJl'; simp only at hJl'; omega
  rw [← hσ, kill, if_neg hnl] at hkj
  simp only [Finset.mem_union, not_or] at hkj
  obtain ⟨⟨⟨-, k2⟩, k3⟩, -⟩ := hkj
  have ho : ¬ P.w / 8 ≤ ξ j - P.d σ := by
    intro ho; rw [if_pos ho, Finset.mem_Ico] at k2; exact k2 ⟨hjl, hJl'⟩
  have hfl : ⌊(ξ j - P.d σ) / P.w⌋₊ = 0 := Nat.floor_eq_zero.2 (by rw [div_lt_one hw]; linarith)
  have hnx := next_eq_pass (Y j) hp
  rw [hfl] at hnx
  have hle : l = σ.l := by rw [hnx] at hJl'; simp only at hJl'; omega
  have hτ : P.path s ξ Y (j + 1) = ⟨σ.x + ξ j, σ.p / 2 + Y j, σ.l + 1 + 0, 0, ξ j - P.d σ < P.w / 8⟩ := hnext.trans hnx
  have hage : σ.a + 1 ≤ P.L := by
    by_contra hh; rw [if_pos ⟨hp, by omega⟩, Finset.mem_singleton] at k3; exact k3 hle
  have hJm' : j + 1 < m := by
    rcases Nat.lt_or_ge (j + 1) m with h1 | h1
    · exact h1
    · have : m = j + 1 := by omega
      rw [this, hτ] at hm; simp only at hm; omega
  have hkJ := hk (j + 1) hJm'
  have hfr : (P.path s ξ Y (j + 1)).fr := by rw [hτ]; exact not_le.1 ho
  have hlJ : (P.path s ξ Y (j + 1)).l = l + 1 := by rw [hτ, hle]
  rw [kill, if_neg (by rw [hlJ]; omega)] at hkJ
  simp only [Finset.mem_union, not_or, hlJ, Nat.add_sub_cancel] at hkJ
  obtain ⟨⟨⟨q1, -⟩, -⟩, q4⟩ := hkJ
  have hnb : ¬ P.big (P.path s ξ Y (j + 1)) (Y (j + 1)) := by
    intro hb; rw [if_pos hb] at q1; exact q1 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hnφ : ¬ φ (j + 1) := by
    intro hf; rw [if_pos ⟨hfr, hf⟩] at q4; exact q4 (Finset.mem_singleton_self _)
  refine ⟨j + 1, hJm', hlJ, ?_, ?_, hnφ, ?_⟩
  · rw [hτ, hle]
    have : σ.x + ξ j - P.u σ.l = ξ j - P.d σ := by unfold d; ring
    simp only [this]
    rw [abs_of_nonneg (by linarith)]; linarith
  · by_contra hh; exact hnb (Or.inl ⟨hfr, not_le.1 hh⟩)
  · intro j' hj'
    have h1 := age (P := P) (s := s) (ξ := ξ) (Y := Y) ha j j' (by rw [← hσ]; omega)
    rw [← hσ, ← hle] at h1
    by_contra hh
    have hh := not_lt.1 hh
    have hj'm : j' < m := by omega
    have hk' := hk j' hj'm
    set τ := P.path s ξ Y j' with hτ'
    have hu : P.u l - τ.x = P.d τ + P.w * ((l:ℝ) - τ.l) := by unfold d; linarith [u_sub (P := P) τ.l l]
    have h2 : (τ.l : ℝ) + 1 ≤ l := by exact_mod_cast h1
    have h3 : P.w * 1 ≤ P.w * ((l:ℝ) - τ.l) := mul_le_mul_of_nonneg_left (by linarith) hw.le
    have hd : 0 < P.d τ := (path_inv (ξ := ξ) h hs hY j').1
    have hb : P.big τ (Y j') := Or.inr (by linarith)
    rw [kill, if_neg (by omega), if_pos hb] at hk'
    refine hk' (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨h1, ?_⟩)))))
    have h4 : (l:ℝ) - τ.l ≤ P.e τ (Y j') / P.w + 1 / 4 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hw]; nlinarith
    have h5 : ((l - τ.l : ℕ) : ℝ) ≤ P.e τ (Y j') / P.w + 1 / 4 := by rw [Nat.cast_sub h1.le]; exact h4
    have := Nat.le_floor h5
    omega

/-- **The count.** At most 1 + (sum of the charges) levels are not met well. -/
theorem count (h : P.Ok) (hs : P.Inv s) (hl : s.l = 0) (ha : s.a = 0) (hY : ∀ j, 0 ≤ Y j) (φ : ℕ → Prop)
    {m : ℕ} (hm : P.n ≤ (P.path s ξ Y m).l) :
    (((Finset.range P.n).filter fun l => ¬ P.Hit s ξ Y φ m l).card : ℝ) ≤
      1 + ∑ j ∈ Finset.range m, P.ch (P.path s ξ Y j) (ξ j) (Y j) (φ j) := by
  have hsub : (Finset.range P.n).filter (fun l => ¬ P.Hit s ξ Y φ m l) ⊆
      {P.n - 1} ∪ (Finset.range m).biUnion fun j => P.kill (P.path s ξ Y j) (ξ j) (Y j) (φ j) := by
    intro l hl'
    rw [Finset.mem_filter, Finset.mem_range] at hl'
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    by_contra hh
    rw [not_or] at hh
    refine hl'.2 (hit_or_kill h hs hl ha hY φ hm (by omega) fun j hj hjk => hh.2 ⟨j, Finset.mem_range.2 hj, hjk⟩)
  calc _ ≤ (((({P.n - 1} : Finset ℕ) ∪ (Finset.range m).biUnion fun j => P.kill (P.path s ξ Y j) (ξ j) (Y j) (φ j)).card : ℕ) : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ 1 + ∑ j ∈ Finset.range m, ((P.kill (P.path s ξ Y j) (ξ j) (Y j) (φ j)).card : ℝ) := by
        refine (Nat.cast_le.2 ((Finset.card_union_le _ _).trans (add_le_add_right Finset.card_biUnion_le _))).trans ?_
        push_cast; simp
    _ ≤ _ := by
        refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
        exact card_kill h (path_inv h hs hY j) (hY j) _

/-- The walk value at time m says that all levels are passed. -/
theorem all_passed (h : P.Ok) (hs : P.Inv s) (hY : ∀ j, 0 ≤ Y j) {m : ℕ} (hx : P.u P.n - P.w ≤ (P.path s ξ Y m).x) :
    P.n ≤ (P.path s ξ Y m).l := by
  have hw : 0 < P.w := by linarith [h.w]
  have h1 := (path_inv (ξ := ξ) h hs hY m).1
  unfold d at h1
  by_contra hh
  have h2 : ((P.path s ξ Y m).l : ℝ) + 1 ≤ P.n := by exact_mod_cast not_le.1 hh
  have h3 := u_sub (P := P) (P.path s ξ Y m).l P.n
  nlinarith

end Path
end CriticalFK.P348.Par
