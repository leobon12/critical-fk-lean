import CriticalFK.P1552Defs

/-! P1552: the cell of a child is the closed piece of the jump (`core_of`). This needs only the tour. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data)

theorem core_of {w : Full} {V : Visits} (h : Tour w V) {a : S12.Address} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (hi : (V a).Cut w.2.1 i (u,σ)) :
    P598.core .marks w.1.1 (P598.kid a i) = closure (piece w.2 (V a).caller (V a).goal σ u) := by
  obtain ⟨j,hj,hc⟩ := h.1.children a i
  obtain rfl := K13.cut_unique hi hj
  refine ((h.2 (K13.kid a i)).2.1).trans (congrArg closure ?_)
  obtain ⟨c,hc1,hc⟩ := hc
  have e : piece w.2 (V a).caller (V a).goal σ u = (K13.quantum w.2.1 (V a).caller).embed '' (c.chart '' Metric.ball 0 1) := by
    have hc1' : S07.jumpComponent (K13.branchOf w.2.1 (V a).caller (V a).goal) u σ = some c := hc1
    unfold piece
    rw [hc1']
  rw [e]
  dsimp only at hc
  split_ifs at hc with h1 h2
  · obtain ⟨n,hn,he⟩ := hc
    rw [he.caller, he.part]
    exact hn.1.2.2
  · rw [hc]
  · obtain ⟨n,hn,he⟩ := hc
    rw [he.caller, he.part]
    exact hn.1.2.2

/-- The clauses of `Births` which need the law. -/
structure Marks (w : Full) (V : Visits) : Prop where
  source : ∀ a p, P598.nodeAt w.1.1 a = some p → (P598.sourceOf p = 0 ↔ (V a).start ≠ 0)
  born : ∀ a i k (τ : ℝ≥0), P598.BornAt w.1.1 a i k τ ↔ (V a).Cut w.2.1 i ((V a).start + τ,sideIx k)
  all : ∀ a u σ, (V a).Later w.2.1 (u,σ) → ∃ i, (V a).Cut w.2.1 i (u,σ)
  sign : ∀ a i u σ, (V a).Cut w.2.1 i (u,σ) → (P598.nodeAt w.1.1 (P598.kid a i)).map P598.signOf =
    some (if 0 < jump w.2 (V a).caller (V a).goal σ u then (true,S07.toBool σ) else (false,false))
  trunk : ∀ a (s t : ℝ≥0), s < t → (((V a).start + t : ℝ≥0) : ℝ≥0∞) < life w.2 (V a).caller (V a).goal →
    P598.trunk .marks w.1.1 a s t = track w.2 (V a).caller (V a).goal '' Icc ((V a).start + s) ((V a).start + t)

theorem Marks.births {w : Full} {V : Visits} (hT : Tour w V) (h : Marks w V) : Births w V :=
  ⟨h.source,h.born,h.all,fun _ _ _ _ hi => core_of hT hi,h.sign,h.trunk⟩

end CriticalFK.P1552
#print axioms CriticalFK.P1552.core_of
