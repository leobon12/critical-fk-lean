import CriticalFK.P1335Facts

/-! P1335: counting loops of bounded depth with a large volume behind them. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P1335
open I01

variable {x : PalmSample}

theorem sep_center (A : Loop x) : ¬ Sep x A (center x) := fun h => h.2.2 x.2.2 rfl (SimpleGraph.Reachable.refl _)

theorem center_sep (A : Loop x) : ¬ Sep x (center x) A := fun h => h.2.1 rfl

theorem depth_lt (H : OrderFact) {A B : Loop x} (h : Sep x A B) : depth x A < depth x B := by
  obtain ⟨h1, h2, -, -⟩ := H x
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun D hD => ?_) |>.2 ⟨A, ?_, ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 D A B (Finset.mem_filter.1 hD).2 h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · exact fun hA => (Finset.mem_filter.1 hA).2.1 rfl

/-- Among the ancestors of one loop the depth names the loop. -/
theorem above_card (H : OrderFact) (B : Loop x) (S : Finset (Loop x)) {h : ℕ} (hS : ∀ L ∈ S, depth x L ≤ h) :
    (S.filter fun L => Sep x L B).card ≤ h + 1 := by
  rw [← Finset.card_range (h + 1)]
  refine Finset.card_le_card_of_injOn (depth x) (fun L hL => ?_) fun A hA D hD he => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hS L (Finset.mem_filter.1 hL).1)))
  · rcases (H x).2.2.1 A D B (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hD).2 with h | h | h
    · exact h
    · exact absurd he (depth_lt H h).ne
    · exact absurd he (depth_lt H h).ne'

theorem vol_sum (H : OrderFact) (S : Finset (Loop x)) {h : ℕ} (hS : ∀ L ∈ S, depth x L ≤ h) :
    ∑ L ∈ S, vol x L ≤ (h + 1) * (2 * (x.1 + 1)) := by
  rw [← (H x).2.2.2, Finset.mul_sum]
  unfold vol
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (above_card H B S hS)

/-- There are few loops of bounded depth with a large volume behind them. -/
theorem many (H : OrderFact) (S : Finset (Loop x)) {h : ℕ} {V N : ℝ} (hV : 0 < V) (hS : ∀ L ∈ S, depth x L ≤ h)
    (hv : ∀ L ∈ S, V ≤ vol x L) (hN : 2 * ((x.1 : ℝ) + 1) ≤ N) : (S.card : ℝ) ≤ (h + 1) * N / V := by
  rw [le_div_iff₀ hV]
  calc (S.card : ℝ) * V = ∑ _L ∈ S, V := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ L ∈ S, (vol x L : ℝ) := Finset.sum_le_sum hv
    _ = ((∑ L ∈ S, vol x L : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (((h + 1) * (2 * (x.1 + 1)) : ℕ) : ℝ) := by exact_mod_cast vol_sum H S hS
    _ = (h + 1) * (2 * ((x.1 : ℝ) + 1)) := by push_cast; ring
    _ ≤ (h + 1) * N := by gcongr

/-- The volume is in front, on the loop, or behind it. -/
theorem total (H : OrderFact) (L : Loop x) : ∑ A ∈ front x L, size x A + size x L + vol x L = 2 * (x.1 + 1) := by
  rw [← (H x).2.2.2]
  unfold vol front
  have e1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun A => Sep x L A) (size x)
  have e2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun A => ¬ Sep x L A) (fun A => A = L) (size x)
  have e3 : ((Finset.univ.filter fun A => ¬ Sep x L A).filter fun A => A = L) = {L} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => h'.1 h.symm, h⟩⟩
  have e4 : ((Finset.univ.filter fun A => ¬ Sep x L A).filter fun A => ¬ A = L) = Finset.univ.filter fun A => A ≠ L ∧ ¬ Sep x L A := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [e3, e4, Finset.sum_singleton] at e2
  omega

theorem near_far (L : Loop x) : near x L + far x L = size x L := by
  unfold near far size
  split_ifs <;> omega

/-! ## Read off the reading in front -/

def frontVol (ρ : Reading) : ℕ := (ρ.2.2.map fun e => e.1.1 + e.1.2).sum
def above (ρ : Reading) : ℕ := (ρ.2.2.filter fun e => e.2.2 = none).card

theorem frontVol_read (L : Loop x) : frontVol (nearRead x L) = ∑ A ∈ front x L, size x A := by
  unfold frontVol nearRead
  rw [Multiset.map_map]; rfl

theorem above_read (H : OrderFact) (L : Loop x) : above (nearRead x L) = depth x L := by
  unfold above nearRead depth
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  change Finset.card _ = _
  congr 1
  ext A
  simp only [front, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, entry, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, (H x).2.1 _ _ h⟩, h⟩⟩

/-- The perimeters of the loops in front which count: the marked loop, and long loops with a volume behind them (or the loop itself). -/
def Cand (δ P V : ℝ) (h : ℕ) (e : Entry) : Prop :=
  (δ * P ≤ e.1.1 ∧ (e.1.1 : ℝ) ≤ P / δ) ∧ (δ * P ≤ e.1.2 ∧ (e.1.2 : ℝ) ≤ P / δ) ∧ e.2.1 ≤ h ∧ (e.2.2 = none ∨ ∃ w, e.2.2 = some w ∧ V ≤ (w : ℝ))

def cand (δ P V : ℝ) (h : ℕ) (ρ : Reading) : Finset (ℕ × ℕ) := insert ρ.2.1 ((ρ.2.2.filter (Cand δ P V h)).map Prod.fst).toFinset

theorem mem_cand (H : OrderFact) {δ P V : ℝ} {h : ℕ} {L A : Loop x} (hA : A = center x ∨ Big δ P h x A) (hAL : A ≠ L) (hd : depth x A ≤ depth x L)
    (hv : A = center x ∨ V ≤ vol x A) : (blue x A, red x A) ∈ cand δ P V h (nearRead x L) := by
  unfold cand
  by_cases hc : A = center x
  · rw [hc]; exact Finset.mem_insert_self _ _
  · have hB := hA.resolve_left hc
    have hV := hv.resolve_left hc
    refine Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨entry x L A, Multiset.mem_filter.2 ⟨?_, ?_⟩, rfl⟩))
    · exact Multiset.mem_map_of_mem _ (show A ∈ (front x L).val from Finset.mem_filter.2 ⟨Finset.mem_univ _, hAL, fun h' => by have := depth_lt H h'; omega⟩)
    · refine ⟨hB.2.1, hB.2.2.1, hB.2.2.2, ?_⟩
      unfold entry
      split_ifs
      · exact .inl rfl
      · exact .inr ⟨_, rfl, hV⟩

theorem cand_card (H : OrderFact) {δ P V N : ℝ} {h : ℕ} (hV : 0 < V) (L : Loop x) (hL : depth x L ≤ h) (hN : 2 * ((x.1 : ℝ) + 1) ≤ N) :
    ((cand δ P V h (nearRead x L)).card : ℝ) ≤ 1 + h + (h + 1) * N / V := by
  set S₁ := Finset.univ.filter fun A => Sep x A L
  set S₂ := Finset.univ.filter fun A => depth x A ≤ h ∧ V ≤ vol x A
  have h1 : cand δ P V h (nearRead x L) ⊆ insert (blue x (center x), red x (center x)) ((S₁ ∪ S₂).image fun A => (blue x A, red x A)) := by
    refine Finset.insert_subset_insert _ fun q hq => ?_
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hq)
    obtain ⟨he1, he2⟩ := Multiset.mem_filter.1 he
    obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.1 he1
    refine Finset.mem_image.2 ⟨A, ?_, rfl⟩
    obtain ⟨-, -, h3, h4⟩ := he2
    by_cases hs : Sep x A L
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, ?_⟩)
      simp only [entry, ite_eq_right hs] at h4
      obtain h4 | ⟨w, h4, h5⟩ := h4
      · cases h4
      · cases h4; exact h5
  have h2 : (cand δ P V h (nearRead x L)).card ≤ S₁.card + S₂.card + 1 :=
    (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_union_le _ _))))
  have h3 : (S₂.card : ℝ) ≤ (h + 1) * N / V := many H S₂ hV (fun A hA => (Finset.mem_filter.1 hA).2.1) (fun A hA => (Finset.mem_filter.1 hA).2.2) hN
  have h4 : (S₁.card : ℝ) ≤ h := by exact_mod_cast hL
  have h5 : ((cand δ P V h (nearRead x L)).card : ℝ) ≤ S₁.card + S₂.card + 1 := by exact_mod_cast h2
  linarith

end CriticalFK.P1335
