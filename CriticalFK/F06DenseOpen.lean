import CriticalFK.F06Definitions
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # Uniform eventual hits of finitely many open target sets -/

namespace CriticalFK.F06

open Set Metric

theorem dense_hits_open {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y) (hdense : DenseImages G)
    {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, (G n ⁻¹' U).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hy
  obtain ⟨N, hN⟩ := hdense r hr
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨x, hx⟩ := hN n hn y
  exact ⟨x,hball hx⟩

theorem dense_hits_finite_opens {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y I : Type*} [MetricSpace Y] [Finite I] (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (U : I → Set Y) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, (G n ⁻¹' U i).Nonempty := by
  classical
  let := Fintype.ofFinite I
  choose N hN using fun i => dense_hits_open G hdense (hU i) (hne i)
  exact ⟨Finset.univ.sup N, fun n hn i =>
    hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)⟩

end CriticalFK.F06
