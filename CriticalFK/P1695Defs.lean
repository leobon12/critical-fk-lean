import CriticalFK.P560Plan
import CriticalFK.P1160Quiet

/-! P1695: `P560.Gap6` is not provable as stated. A run may have a chart in which a named caller has no stop, marks which
meet each other or a jump time in the limit, and jumps of the route at a running minimum of a side. Here: the clauses which exclude this, for
almost every limit, and the repaired statement `Gap6'`. A repaired run is a run, so each rule which holds for runs holds for repaired runs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

/-- Just before a jump down no side length is at a running minimum. -/
def Low (t : S12.PrimaryInput) : Prop :=
  ∀ a v, t a = .inr v → ∀ τ : ℝ≥0, G (path v) τ < 0 → ∀ u < τ, ∀ i : Fin 2,
    ∃ σ, u < σ ∧ σ < τ ∧ path v σ i < Function.leftLim (fun r => path v r i) τ

/-- The marks and the tree are in general position: no mark is a jump time or a lifetime, 0 or 1, and different marks have different values. -/
structure Tame (t : S12.PrimaryInput) (u : MosaicMarks) : Prop where
  quiet : P1160.Quiet (P1159.limitOf t) u
  inner : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime u (.mark lo hi k) ≠ 0 ∧ mosaicTime u (.mark lo hi k) ≠ 1
  apart : ∀ (lo hi lo' hi' : ℚ) (k k' : ℕ), lo < hi → lo' < hi' →
    mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k') → lo = lo' ∧ hi = hi' ∧ k = k'

/-- A run whose marks converge to marks in general position. -/
structure Run' (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput)
    (C : ChartCut c) : Prop where
  run : Run c P x m t C
  low : Low t
  marks : ∃ u : MosaicMarks, (∀ᶠ n in atTop, (m n).2 = u.2) ∧ Tendsto (fun n => (m n).1) atTop (𝓝 u.1) ∧ Tame t u

def Rebuilds' {B : Type} (K : S12.PrimaryInput → S12.PrimaryInput → Prop) (q : S12.PrimaryInput → B) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ e P x m P' x' m' t t' C f f', Twin c e P x m P' x' m' t t' C f f' →
    Run' c P x m t C → Run' c P' x' m' t' C → K (subtree (f e) t) (subtree (f' e) t') → q (subtree (f e) t) = q (subtree (f' e) t')

/-- **The repaired statement.** -/
def Gap6' : Prop := Gap1 → Rebuilds' (fun _ _ => True) fun T => (headOf T, pathOf T)

theorem Rebuilds'.of {B : Type} {K} {q : S12.PrimaryInput → B} (h : Rebuilds K q) : Rebuilds' K q :=
  fun c hc e P x m P' x' m' t t' C f f' tw _ _ k => h c hc e P x m P' x' m' t t' C f f' tw k

/-- The typical limit trees have one more property. -/
def FineTrees' : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Kind p →
    ∃ D : Set S12.PrimaryInput, MeasurableSet D ∧ (∀ t ∈ D, Extra t ∧ Low t) ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ D

theorem FineTrees'.fine (h : FineTrees') : FineTrees := fun Ω _ p hp => by
  obtain ⟨D, h1, h2, h3⟩ := h Ω p hp
  exact ⟨D, h1, fun t ht => (h2 t ht).1, h3⟩

/-- **Reconstruction from repaired runs.** -/
theorem rebuild_unique' (h1 : Rebuilds' (fun _ _ => True) fun T => (headOf T, pathOf T))
    (h2 : Rebuilds' (fun T T' => pathOf T = pathOf T') childrenOf)
    (h3 : Rebuilds' (fun T T' => headOf T = headOf T' ∧ pathOf T = pathOf T' ∧ childrenOf T = childrenOf T') labelsOf)
    {c : FiniteChartCode} (hc : c.Separable) {P x m P' x' m' t t' C}
    (r : Run' c P x m t C) (r' : Run' c P' x' m' t' C) : t = t' := by
  have h := r.run
  have h' := r'.run
  obtain ⟨f, f0, f1, hf⟩ := h.places
  obtain ⟨f', f0', f1', hf'⟩ := h'.places
  obtain ⟨K, hK⟩ : ∃ K, ∀ e ∈ names c, e.length ≤ K :=
    ⟨(names c).sup List.length, fun e he => Finset.le_sup (f := List.length) he⟩
  have key : ∀ k, ∀ e ∈ names c, K - e.length ≤ k → subtree (f e) t = subtree (f' e) t' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e he hk
      have tw : Twin c e P x m P' x' m' t t' C f f' := ⟨h, h', he, hf, hf', fun g hg hab => by
        have l1 := above_length hab
        have l2 := hK g hg
        exact ih (K - g.length) (by omega) g hg le_rfl⟩
      have r1 := h1 c hc e P x m P' x' m' t t' C f f' tw r r' trivial
      obtain ⟨r1, r2⟩ := Prod.mk.inj r1
      have r3 := h2 c hc e P x m P' x' m' t t' C f f' tw r r' r2
      have r4 := h3 c hc e P x m P' x' m' t t' C f f' tw r r' ⟨r1, r2, r3⟩
      rw [← rebuild_eq _ (h.fine.area (f e)), ← rebuild_eq _ (h'.fine.area (f' e)), r1, r2, r3, r4]
  have e0 := key _ [] (nil_mem c) le_rfl
  have e1 := key _ [0] (red_mem c) le_rfl
  rw [f0, f0'] at e0
  rw [f1, f1'] at e1
  rw [← joinCentral_subtrees t h.births, ← joinCentral_subtrees t' h'.births, e0, e1]

end CriticalFK.P1695
#print axioms CriticalFK.P1695.rebuild_unique'
