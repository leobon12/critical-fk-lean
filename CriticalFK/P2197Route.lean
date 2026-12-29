import CriticalFK.P1772Cut
import CriticalFK.P1624Defs
import CriticalFK.P2080

/-! P2197, part 1 (no chart): a route along a window of a path has the length of the window and its jumps (`route_life`, `route_jump`); a child of a lies in the closure of the children born in Q exactly if it is one of them (`core_iff`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2197
open I01 S08 P1153 P966 P1772 P1624

variable {C : ℝ} {own : Set ℕ} {pos : ℕ → Prop} {p : ℕ → ℝ} {ζ : ℝ≥0} {γ : S12.SidePath} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2}

theorem route_jump (I : IsRoute C own pos p ζ γ τ σ) {i : ℕ} (hi : i ∈ own) : V γ (τ i) = EuclideanSpace.single (σ i) (signed (pos i) (p i)) := by
  have : (𝓝[<] (τ i)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, (I.inside i hi).1⟩
  unfold V
  rw [tendsto_nhds_unique (lft_tendsto γ (τ i)) (I.jump i hi), sub_sub_cancel]

theorem signed_ne {q : Prop} {r : ℝ} (h : 0 < r) : signed q r ≠ 0 := by
  unfold signed; split_ifs
  exacts [h.ne', neg_ne_zero.2 h.ne']

theorem signed_abs {q : Prop} {r : ℝ} (h : 0 < r) : |signed q r| = r := by
  unfold signed; split_ifs
  exacts [abs_of_pos h, by rw [abs_neg, abs_of_pos h]]

theorem single_sum (k : Fin 2) (r : ℝ) : (EuclideanSpace.single k r : E2) 0 + (EuclideanSpace.single k r : E2) 1 = r := by
  fin_cases k <;> simp

theorem route_G (I : IsRoute C own pos p ζ γ τ σ) {i : ℕ} (hi : i ∈ own) : G γ (τ i) = signed (pos i) (p i) := by
  rw [G_eq, route_jump I hi, single_sum]

/-- The jumps of the entries are inside the window. -/
theorem route_in {w : S12.SidePath} {s t : ℝ≥0} (I : IsRoute C own pos p ζ (cutPath w s t) τ σ) {i : ℕ} (hi : i ∈ own) : s + τ i < t := by
  have h := route_G I hi
  exact (cut_G (by rw [h]; exact signed_ne (I.size i hi))).2.1

/-- **The length of the route is the length of the window**, when the jumps of the path come up to the end of the window. -/
theorem route_life {w : S12.SidePath} {s t : ℝ≥0} (I : IsRoute C own pos p ζ (cutPath w s t) τ σ) (hst : s < t) (hw : ∀ u, s ≤ u → u < t → ∃ θ, u < θ ∧ θ < t ∧ G w θ ≠ 0) : s + ζ = t := by
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · obtain ⟨i, hi, h1, -⟩ := I.dense (t - s) (by rwa [tsub_lt_iff_left hst.le]) ζ (by rwa [gt_iff_lt, tsub_lt_iff_left hst.le])
    exact absurd ((tsub_lt_iff_left hst.le).1 h1) (route_in I hi).not_gt
  · obtain ⟨θ, h1, h2, h3⟩ := hw _ le_self_add h
    have hs : s < θ := le_self_add.trans_lt h1
    have hζ : ζ < θ - s := lt_tsub_iff_left.2 h1
    have : (𝓝[<] (θ - s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨ζ, hζ⟩
    rw [← cut_G' hs h2, G_eq] at h3
    refine h3 ?_
    have h0 : V (cutPath w s t) (θ - s) = 0 := by
      unfold V
      rw [sub_eq_zero, I.stops _ hζ.le]
      refine (tendsto_nhds_unique (lft_tendsto (cutPath w s t) (θ - s)) (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [(lt_mem_nhds hζ).filter_mono nhdsWithin_le_nhds] with r hr
      exact (I.stops r (le_of_lt hr)).symm
    rw [h0]; simp

section cells
open P2080 P2111 P1587
open S48 (sideAddress)
open P598 (core kid BornAt)
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **A child lies in the closure of some children exactly if it is one of them.** -/
theorem core_iff (O : Ok x ω) {a : S12.Address} {i : ℕ} {T : Set ℕ} : core .marks (surfaceInput x ω) (kid a i) ⊆ closure (⋃ j ∈ T, core .marks (surfaceInput x ω) (kid a j)) ↔ i ∈ T := by
  refine ⟨fun h => ?_, fun h => (subset_biUnion_of_mem (u := fun j => core .marks (surfaceInput x ω) (kid a j)) h).trans subset_closure⟩
  have e : closure (⋃ j ∈ T, core .marks (surfaceInput x ω) (kid a j)) = gaugeMap .marks (surfaceInput x ω).2.1.1.1 '' cells x ω (P661.sideOf a).1 (P661.sideOf a).2 T := by
    unfold cells
    rw [Homeomorph.image_closure, image_iUnion₂]
    simp only [core_eq, P2066.kid_child, ← P1479.child_address, P661.sideAddress_sideOf]
  have e' : core .marks (surfaceInput x ω) (kid a i) = gaugeMap .marks (surfaceInput x ω).2.1.1.1 '' rawCore (surfaceInput x ω) (sideAddress (P661.sideOf a).1 ((P661.sideOf a).2 ++ [i])) := by
    simp only [core_eq, P2066.kid_child, ← P1479.child_address, P661.sideAddress_sideOf]
  rw [e, e', image_subset_image_iff (gaugeMap .marks (surfaceInput x ω).2.1.1.1).injective] at h
  obtain ⟨-, f, j, hj, h3⟩ := cover O h
  rw [List.append_assoc, List.prefix_append_right_inj] at h3
  obtain rfl : j = i := by simpa using h3
  exact hj
end cells

end CriticalFK.P2197
