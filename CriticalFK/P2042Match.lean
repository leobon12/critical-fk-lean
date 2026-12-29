import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Basic.ENNReal.Basic

/-! P2042, part 1: **two simple curves with one past in an open set O run through one arc in the same order** (`arc_match`): if the arc of the first lies in O and the two arcs have the same ends,
every time of the one arc has exactly one time of the other with the same point. Topology only. -/
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P2042

variable {X : Type*} {L L' : ℝ≥0∞} {T T' : ℝ≥0 → X} {O : Set X} {r ρ : ℝ≥0}

/-- The curve T of life L visits x not later than y. -/
def Bef (L : ℝ≥0∞) (T : ℝ≥0 → X) (x y : X) : Prop := ∃ u u' : ℝ≥0, u ≤ u' ∧ (u' : ℝ≥0∞) < L ∧ T u = x ∧ T u' = y

/-- Two curves which end at the times r and ρ at one point and have the same past in O. -/
structure Two (L L' : ℝ≥0∞) (T T' : ℝ≥0 → X) (O : Set X) (r ρ : ℝ≥0) : Prop where
  inj : InjOn T {u | (u : ℝ≥0∞) < L}
  inj' : InjOn T' {u | (u : ℝ≥0∞) < L'}
  alive : (r : ℝ≥0∞) < L
  alive' : (ρ : ℝ≥0∞) < L'
  point : T r = T' ρ
  past : ∀ x ∈ O, ∀ y ∈ O, (Bef L T x y ∧ Bef L T y (T r)) ↔ (Bef L' T' x y ∧ Bef L' T' y (T r))

theorem Two.symm (h : Two L L' T T' O r ρ) : Two L' L T' T O ρ r :=
  ⟨h.inj', h.inj, h.alive', h.alive, h.point.symm, fun x hx y hy => by rw [← h.point]; exact (h.past x hx y hy).symm⟩

theorem lt_life {s r : ℝ≥0} (h : s ≤ r) (hr : (r : ℝ≥0∞) < L) : (s : ℝ≥0∞) < L := (ENNReal.coe_le_coe.2 h).trans_lt hr

/-- Two ordered times of the first curve have ordered partners. -/
theorem Two.pair (h : Two L L' T T' O r ρ) {s t : ℝ≥0} (hst : s ≤ t) (htr : t ≤ r) (hs : T s ∈ O) (ht : T t ∈ O) :
    ∃ s' t' : ℝ≥0, s' ≤ t' ∧ t' ≤ ρ ∧ T' s' = T s ∧ T' t' = T t := by
  obtain ⟨⟨s', t', a1, a2, a3, a4⟩, t'', ρ', b1, b2, b3, b4⟩ := (h.past _ hs _ ht).1 ⟨⟨s, t, hst, lt_life htr h.alive, rfl, rfl⟩, t, r, htr, h.alive, rfl, rfl⟩
  have e1 : ρ' = ρ := h.inj' b2 h.alive' (b4.trans h.point)
  have e2 : t'' = t' := h.inj' (lt_life b1 b2) a2 (b3.trans a4.symm)
  exact ⟨s', t', a1, by rw [← e2, ← e1]; exact b1, a3, a4⟩

/-- The order of two times is the order of their partners. -/
theorem Two.mono (h : Two L L' T T' O r ρ) {s t s' t' : ℝ≥0} (hst : s ≤ t) (htr : t ≤ r) (hs : T s ∈ O) (ht : T t ∈ O) (hs' : s' ≤ ρ) (ht' : t' ≤ ρ)
    (es : T' s' = T s) (et : T' t' = T t) : s' ≤ t' := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h.pair hst htr hs ht
  have e1 : a = s' := h.inj' (lt_life (h1.trans h2) h.alive') (lt_life hs' h.alive') (h3.trans es.symm)
  have e2 : b = t' := h.inj' (lt_life h2 h.alive') (lt_life ht' h.alive') (h4.trans et.symm)
  rwa [← e1, ← e2]

variable [TopologicalSpace X] [T2Space X]

/-- A closed subset of an interval which contains the left end and is open in the interval is the interval. -/
theorem all_of {a b : ℝ≥0} {S : Set ℝ≥0} (hS : IsClosed S) (hab : a ≤ b) (ha : a ∈ S)
    (ho : ∀ s ∈ S, s ∈ Icc a b → ∀ᶠ t in 𝓝 s, t ∈ Icc a b → t ∈ S) : Icc a b ⊆ S := by
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hS.inter isClosed_Icc) ha fun x hx => ?_
  have h1 := ho x hx.1 ⟨hx.2.1, hx.2.2.le⟩
  have h2 : ∀ᶠ t in 𝓝[>] x, t ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2.2)] with t h1 h2
    exact ⟨hx.2.1.trans (le_of_lt h1), le_of_lt h2⟩
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2] with t a b using a b

/-- **One arc, two clocks**: every time of the second arc has a partner in the first. -/
theorem Two.back (h : Two L L' T T' O r ρ) (hO : IsOpen O) (hc : ContinuousOn T {u | (u : ℝ≥0∞) < L}) (hc' : ContinuousOn T' {u | (u : ℝ≥0∞) < L'})
    {u v γ δ : ℝ≥0} (huv : u ≤ v) (hv : v ≤ r) (hγδ : γ ≤ δ) (hδ : δ ≤ ρ) (e1 : T u = T' γ) (e2 : T v = T' δ) (ha : ∀ x ∈ Icc u v, T x ∈ O) :
    ∀ s ∈ Icc γ δ, ∃ t ∈ Icc u v, T t = T' s := by
  have hK : IsCompact (T '' Icc u v) := isCompact_Icc.image_of_continuousOn (hc.mono fun x hx => lt_life (hx.2.trans hv) h.alive)
  have hd : ∀ s ∈ Icc γ δ, (s : ℝ≥0∞) < L' := fun s hs => lt_life (hs.2.trans hδ) h.alive'
  have hc1 : ContinuousOn T' (Icc γ δ) := hc'.mono hd
  have hcl : IsClosed (Icc γ δ ∩ T' ⁻¹' (T '' Icc u v)) := hc1.preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed
  have key := all_of hcl hγδ ⟨left_mem_Icc.2 hγδ, u, left_mem_Icc.2 huv, e1⟩ (fun s hs hsI => by
    obtain ⟨-, t, ht, et⟩ := hs
    have h1 : ∀ᶠ s' in 𝓝[Icc γ δ] s, T' s' ∈ O := (hc1 s hsI).eventually (hO.mem_nhds (et ▸ ha t ht))
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with s' h2 h3
    have h2 := h2 h3
    refine ⟨h3, ?_⟩
    obtain ⟨t', t'', a1, a2, a3, -⟩ := h.symm.pair le_rfl (h3.2.trans hδ) h2 h2
    have hu : T' γ ∈ O := e1 ▸ ha u (left_mem_Icc.2 huv)
    have hv' : T' δ ∈ O := e2 ▸ ha v (right_mem_Icc.2 huv)
    exact ⟨t', ⟨h.symm.mono h3.1 (h3.2.trans hδ) hu h2 (huv.trans hv) (a1.trans a2) e1 a3, h.symm.mono h3.2 hδ h2 hv' (a1.trans a2) hv a3 e2⟩, a3⟩)
  exact fun s hs => (key hs).2

/-- Every time of the first arc has a partner in the second. -/
theorem Two.forth (h : Two L L' T T' O r ρ) {u v γ δ : ℝ≥0} (hv : v ≤ r) (hδ : δ ≤ ρ) (e1 : T u = T' γ) (e2 : T v = T' δ)
    (hγδ : γ ≤ δ) (ha : ∀ x ∈ Icc u v, T x ∈ O) : ∀ t ∈ Icc u v, ∃ s ∈ Icc γ δ, T t = T' s := by
  intro t ht
  have huv := ht.1.trans ht.2
  obtain ⟨s, s', a1, a2, a3, -⟩ := h.pair le_rfl (ht.2.trans hv) (ha t ht) (ha t ht)
  exact ⟨s, ⟨h.mono ht.1 (ht.2.trans hv) (ha u (left_mem_Icc.2 huv)) (ha t ht) (hγδ.trans hδ) (a1.trans a2) e1.symm a3,
    h.mono ht.2 hv (ha t ht) (ha v (right_mem_Icc.2 huv)) (a1.trans a2) hδ a3 e2.symm⟩, a3.symm⟩

end CriticalFK.P2042
#print axioms CriticalFK.P2042.Two.back
