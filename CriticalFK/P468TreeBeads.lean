import CriticalFK.P468TreeRegions

/-! Addresses of the alternating beads and their old-side disks. -/
set_option autoImplicit false
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P468
open P25

def beadAddress (s : Side) : List ℕ → Nd
  | [] => []
  | k :: σ => (if σ = [] then s else s.opp, k) :: beadAddress s σ

theorem beadAddress_length (s : Side) (σ : List ℕ) : (beadAddress s σ).length = σ.length := by
  induction σ with
  | nil => rfl
  | cons k σ ih => simp only [beadAddress, List.length_cons, ih]

theorem beadAddress_injective (s : Side) : Function.Injective (beadAddress s) := by
  intro σ τ h
  induction σ generalizing τ with
  | nil =>
      cases τ with
      | nil => rfl
      | cons k τ => simp [beadAddress] at h
  | cons k σ ih =>
      cases τ with
      | nil => simp [beadAddress] at h
      | cons l τ =>
          obtain ⟨hk, ht⟩ := List.cons.inj h
          exact congrArg₂ List.cons (congrArg Prod.snd hk) (ih ht)

theorem beadAddress_state (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    cutState (beadAddress s σ) = .bead s (decide (Even σ.length)) := by
  induction σ with
  | nil => exact (hσ rfl).elim
  | cons k σ ih =>
      by_cases he : σ = []
      · subst σ
        simp [beadAddress, cutState, PrefixState.next]
      · have hpar : decide (Even (k :: σ).length) = !(decide (Even σ.length)) := by
          simp only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd, decide_not]
        rw [beadAddress, ite_eq_right he, cutState, ih he, hpar]
        cases s <;> simp [PrefixState.next, Side.opp]

theorem beadAddress_split (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    cuttingTree.S (beadAddress s σ) = beadSplit s (decide (Even σ.length)) := by
  change (cutState (beadAddress s σ)).split true = _
  rw [beadAddress_state s hσ]
  rfl

theorem beadAddress_old (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) :
    cutState ((s, k) :: beadAddress s σ) = .standard (oldType s (decide (Even σ.length))) := by
  rw [cutState, beadAddress_state s hσ]
  simp [PrefixState.next]

theorem oldType_leaf (s : Side) (e : Bool) : criticalPm.Leaf (oldType s e) ↔ e = true := by
  have h := lm4_pos
  cases s <;> cases e <;> simp [oldType, Pm.Leaf, criticalPm, Side.sign] <;> linarith

theorem beadAddress_even_leaf (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (k : ℕ) :
    criticalPm.Leaf (cutState ((s, k) :: beadAddress s σ)).ty ↔ Even σ.length := by
  rw [beadAddress_old s hσ]
  simpa only [PrefixState.ty, oldType_leaf, decide_eq_true_eq]

theorem beadAddress_interior (s : Side) (σ : List ℕ) (N : ℕ) :
    beadAddress s σ ∈ cuttingInterior N := by
  intro h
  by_cases he : σ = []
  · subst σ
    simpa [beadAddress] using h.1
  · have hl := h.2
    rw [beadAddress_state s he] at hl
    have hn (t : Side) (e : Bool) : ¬ criticalPm.Leaf (beadType t e) := by
      cases t <;> cases e <;> simp [beadType, Pm.Leaf]
    exact hn s _ hl

theorem beadAddress_tl (s : Side) (σ : List ℕ) (N : ℕ) :
    Tr.tl (cuttingInterior N) (beadAddress s σ) := by
  induction σ with
  | nil => trivial
  | cons k σ ih => exact ⟨ih, beadAddress_interior s σ N⟩

theorem beadAddress_old_bd (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length)
    (k : ℕ) {ω : Om} (hω : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    cuttingTree.bd (cuttingInterior 0) ω ((s, k) :: beadAddress s σ) := by
  refine ⟨⟨⟨beadAddress_tl s σ 0, beadAddress_interior s σ 0⟩, ?_⟩, hω⟩
  intro hi
  exact hi ⟨by simp, (beadAddress_even_leaf s hσ k).2 he⟩

theorem beadAddress_classify {ν : Nd} {s : Side} {e : Bool}
    (hν : cutState ν = .bead s e) :
    ∃ σ : List ℕ, σ ≠ [] ∧ ν = beadAddress s σ ∧ e = decide (Even σ.length) := by
  induction ν generalizing s e with
  | nil => simp [cutState] at hν
  | cons i ν ih =>
      cases hv : cutState ν with
      | root =>
          have hn : ν = [] := by
            cases ν with
            | nil => rfl
            | cons j μ => exact (PrefixState.next_not_root true (cutState μ) j.1 hv).elim
          subst ν
          have hh : i.1 = s ∧ e = false := by simpa [cutState, PrefixState.next] using hν
          obtain ⟨hs, he⟩ := hh
          refine ⟨[i.2], by simp, ?_, ?_⟩
          · cases i; simp_all [beadAddress]
          · simpa using he
      | standard t => simp [cutState, hv, PrefixState.next] at hν
      | bead t d =>
          by_cases hi : i.1 = t
          · simp [cutState, hv, PrefixState.next, hi] at hν
          · have hh : t = s ∧ d = (!e) := by simpa [cutState, hv, PrefixState.next, hi] using hν
            obtain ⟨rfl, hd'⟩ := hh
            obtain ⟨σ, hσ, rfl, hd⟩ := ih hv
            refine ⟨i.2 :: σ, by simp, ?_, ?_⟩
            · rw [beadAddress, ite_eq_right hσ]
              congr 1
              rcases i with ⟨u, k⟩
              cases t <;> cases u <;> simp_all [Side.opp]
            · have he : e = (!d) := by rw [hd']; simp
              rw [he, hd]
              simp only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd, decide_not]

end CriticalFK.P468

#print axioms CriticalFK.P468.beadAddress_classify
