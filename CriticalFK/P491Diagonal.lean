import CriticalFK.P491RingProbe

/-! Diagonal selection along an ultrafilter for decreasing finite exclusions. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P491

lemma diagonal {Y : ℕ → Type*} (hY : ∀ n, Nonempty (Y n)) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {Q : ℕ → ∀ n, Y n → Prop}
    (hQ : ∀ k n y, Q (k+1) n y → Q k n y)
    (h : ∀ k, ∀ᶠ n in U, ∃ y, Q k n y) :
    ∃ y : ∀ n, Y n, ∀ k, ∀ᶠ n in U, Q k n (y n) := by
  have hanti : ∀ n y k k', k ≤ k' → Q k' n y → Q k n y := by
    intro n y k k' hk
    induction k', hk using Nat.le_induction with
    | base => exact id
    | succ k' _ ih => exact fun h => ih (hQ _ _ _ h)
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ y, Q k n y) n
  refine ⟨fun n => if h : ∃ y, Q (g n) n y then h.choose else (hY n).some, fun k => ?_⟩
  filter_upwards [h k, hU (eventually_ge_atTop k)] with n h1 h2
  have h3 : ∃ y, Q (g n) n y := Nat.findGreatest_spec (P := fun k => ∃ y, Q k n y) h2 h1
  simp only [h3, dite_true]
  exact hanti _ _ _ _ (Nat.le_findGreatest h2 h1) h3.choose_spec

lemma diagonal_frequently {Y : ℕ → Type*} (hY : ∀ n, Nonempty (Y n))
    {Q : ℕ → ∀ n, Y n → Prop} (hQ : ∀ k n y, Q (k+1) n y → Q k n y)
    (h : ∀ k, ∃ᶠ n in atTop, ∃ y, Q k n y) :
    ∃ (U : Ultrafilter ℕ) (y : ∀ n, Y n), (U : Filter ℕ) ≤ atTop ∧
      ∀ k, ∀ᶠ n in U, Q k n (y n) := by
  obtain ⟨φ,hφ,hφQ⟩ := extraction_forall_of_frequently h
  let U := Ultrafilter.of (map φ atTop)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans hφ.tendsto_atTop
  have hanti : ∀ n y k k', k ≤ k' → Q k' n y → Q k n y := by
    intro n y k k' hk
    induction k', hk using Nat.le_induction with
    | base => exact id
    | succ k' _ ih => exact fun h => ih (hQ _ _ _ h)
  have he : ∀ k, ∀ᶠ n in U, ∃ y, Q k n y := by
    intro k
    apply Ultrafilter.of_le _
    change ∀ᶠ n in atTop, ∃ y, Q k (φ n) y
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨y,hy⟩ := hφQ n
    exact ⟨y,hanti _ _ _ _ hn hy⟩
  obtain ⟨y,hy⟩ := diagonal hY hU hQ he
  exact ⟨U,y,hU,hy⟩

end CriticalFK.P491
