import CriticalFK.P615Same
import CriticalFK.P613Transport

/-! P939, 2: injective maps of a ring `r < |u| < 1` into the punctured disk which keep the unit circle: what they cover, and bounds. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint
namespace CriticalFK.P939
open CriticalFK.S49 CriticalFK.P615

/-- An injective map of the ring into the punctured disk which keeps the circle and 1. -/
structure Edge (r : ℝ) (P : ℂ → ℂ) : Prop where
  rad : 0 ≤ r ∧ r < 1
  hol : DifferentiableOn ℂ P (ring r)
  cont : ContinuousOn P (ring r ∪ S04.boundaryCircle)
  inj : InjOn P (ring r ∪ S04.boundaryCircle)
  maps : MapsTo P (ring r) (ring 0)
  edge : P '' S04.boundaryCircle = S04.boundaryCircle
  root : P 1 = 1

namespace Edge
variable {r : ℝ} {P : ℂ → ℂ}

theorem on_circle (h : Edge r P) {u : ℂ} (hu : ‖u‖ = 1) : ‖P u‖ = 1 := by
  have : P u ∈ S04.boundaryCircle := h.edge ▸ mem_image_of_mem P hu
  exact this

theorem sub (_ : Edge r P) {t : ℝ} (ht : r < t) : cring t ⊆ ring r ∪ S04.boundaryCircle := fun z hz => by
  rcases hz.2.lt_or_eq with h | h
  · exact Or.inl ⟨ht.trans_le hz.1, h⟩
  · exact Or.inr h

theorem ne_zero (h : Edge r P) {u : ℂ} (hu : u ∈ ring r ∪ S04.boundaryCircle) : P u ≠ 0 := by
  rcases hu with hu | hu
  · exact norm_pos_iff.1 (h.maps hu).1
  · exact norm_pos_iff.1 ((h.on_circle hu).symm ▸ one_pos)

theorem norm_le (h : Edge r P) {u : ℂ} (hu : u ∈ ring r ∪ S04.boundaryCircle) : ‖P u‖ ≤ 1 := by
  rcases hu with hu | hu
  · exact (h.maps hu).2.le
  · exact (h.on_circle hu).le

/-- Points of the ring with images near a given point of the circle. -/
theorem near (h : Edge r P) {t : ℝ} (ht : r < t) (t1 : t < 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ring t, dist (P z) ξ < ε := by
  obtain ⟨ζ, hζ, rfl⟩ : ξ ∈ P '' S04.boundaryCircle := by rw [h.edge]; exact hξ
  have hζ' : ‖ζ‖ = 1 := hζ
  have hc : ContinuousWithinAt P (ring r ∪ S04.boundaryCircle) ζ := h.cont ζ (Or.inr hζ)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  have t0 : 0 < t := h.rad.1.trans_lt ht
  set s := max ((1 + t) / 2) (1 - δ / 2) with hs
  have s1 : s < 1 := max_lt (by linarith) (by linarith)
  have st : t < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have s0 : 0 < s := t0.trans st
  have hn : ‖(s : ℂ) * ζ‖ = s := by rw [norm_mul, hζ', mul_one, Complex.norm_real, Real.norm_of_nonneg s0.le]
  have hz : (s : ℂ) * ζ ∈ ring t := ⟨by rw [hn]; exact st, by rw [hn]; exact s1⟩
  refine ⟨_, hz, hδ (Or.inl ⟨ht.trans hz.1, hz.2⟩) ?_⟩
  have e : (s : ℂ) * ζ - ζ = ((s - 1 : ℝ) : ℂ) * ζ := by push_cast; ring
  rw [dist_eq_norm, e, norm_mul, hζ', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith [le_max_right ((1 + t) / 2) (1 - δ / 2)]

/-- A connected part of the disk which misses the image of `|u| = t` and meets the image of `t < |u| < 1` is covered. -/
theorem cover (h : Edge r P) {t : ℝ} (ht : r < t) {V : Set ℂ} (hV : IsPreconnected V) (h1 : ∀ v ∈ V, ‖v‖ < 1)
    (hm : ∀ u : ℂ, ‖u‖ = t → P u ∉ V) (hn : ∃ z ∈ ring t, P z ∈ V) : V ⊆ P '' ring t := by
  have hsub : ring t ⊆ ring r := fun z hz => ⟨ht.trans hz.1, hz.2⟩
  have ho : IsOpen (P '' ring t) := (Lib.N79_1Cut.isOpen_image_and_inverse (isOpen_ring t) (h.hol.mono hsub)
    (h.inj.mono (hsub.trans subset_union_left))).1
  have hc : IsClosed (P '' cring t) := ((isCompact_cring t).image_of_continuousOn (h.cont.mono (h.sub ht))).isClosed
  refine hV.subset_left_of_subset_union ho hc.isOpen_compl ?_ ?_ ?_
  · rw [disjoint_compl_right_iff_subset]
    exact image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩
  · intro v hv
    by_cases hc : v ∈ P '' cring t
    · obtain ⟨u, hu, rfl⟩ := hc
      rcases hu.1.eq_or_lt with e | e
      · exact absurd hv (hm u e.symm)
      rcases hu.2.eq_or_lt with e' | e'
      · exact absurd (h1 _ hv) (by rw [h.on_circle e']; exact lt_irrefl _)
      · exact Or.inl ⟨u, ⟨e, e'⟩, rfl⟩
    · exact Or.inr hc
  · obtain ⟨z, hz, hzV⟩ := hn
    exact ⟨P z, hzV, z, hz, rfl⟩

/-- The ring outside the image of `|u| = t` is covered. -/
theorem cover_ring (h : Edge r P) {t m : ℝ} (ht : r < t) (t1 : t < 1) (m0 : 0 ≤ m) (m1 : m < 1)
    (hm : ∀ u : ℂ, ‖u‖ = t → ‖P u‖ ≤ m) : ring m ⊆ P '' ring t := by
  refine h.cover ht (ring_connected m0 m1).isPreconnected (fun v hv => hv.2) (fun u hu hv => absurd hv.1 (not_lt.2 (hm u hu))) ?_
  obtain ⟨z, hz, hd⟩ := h.near ht t1 (ξ := 1) (by simp) (sub_pos.2 m1)
  refine ⟨z, hz, ?_, (h.maps ⟨ht.trans hz.1, hz.2⟩).2⟩
  have := norm_sub_norm_le (1 : ℂ) (P z)
  rw [dist_comm, dist_eq_norm] at hd
  rw [norm_one] at this
  linarith

/-- The image of the circle `|u| = t` reaches at least to `|v| = t`. -/
theorem max_ge (h : Edge r P) {t m : ℝ} (ht : r < t) (t1 : t < 1) (hm : ∀ u : ℂ, ‖u‖ = t → ‖P u‖ ≤ m) : t ≤ m := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have t0 : 0 < t := h.rad.1.trans_lt ht
  have hsub : ring t ⊆ ring r := fun z hz => ⟨ht.trans hz.1, hz.2⟩
  have m0 : 0 < m := by
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg t0.le]
    exact (norm_pos_iff.2 (h.ne_zero (Or.inl ⟨by rw [hn]; exact ht, by rw [hn]; exact t1⟩))).trans_le (hm _ hn)
  have hcov := h.cover_ring ht t1 m0.le (hlt.trans t1) hm
  have hi : InjOn P (ring t) := h.inj.mono (hsub.trans subset_union_left)
  set k := Function.invFunOn P (ring t) with hk
  have hkd : DifferentiableOn ℂ k (ring m) :=
    (P613.inverse_hol (isOpen_ring t) Subset.rfl (h.hol.mono hsub) hi).mono hcov
  have hkm : MapsTo k (ring m) (ring t) := fun v hv => Function.invFunOn_mem (hcov hv)
  have hkP : ∀ v ∈ ring m, P (k v) = v := fun v hv => Function.invFunOn_eq (hcov hv)
  refine absurd (grow_pos m0 (hlt.trans t1) t0 hkd hkm fun ε hε => ?_).1 (not_le.2 hlt)
  set S := cring t ∩ {u | ‖u‖ ≤ 1 - ε} with hS
  have hSc : IsCompact S := (isCompact_cring t).inter_right (isClosed_le continuous_norm continuous_const)
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨0, one_pos, fun v hv _ => ?_⟩
    by_contra hcon
    exact (he ▸ (⟨⟨(hkm hv).1.le, (hkm hv).2.le⟩, not_lt.1 hcon⟩ : k v ∈ S) : k v ∈ (∅ : Set ℂ))
  · obtain ⟨w, hw, hmax⟩ := hSc.exists_isMaxOn hne ((h.cont.mono (h.sub ht)).mono inter_subset_left).norm
    have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw.2 (by linarith)
    refine ⟨‖P w‖, (h.maps ⟨ht.trans_le hw.1.1, hw1⟩).2, fun v hv hlt' => ?_⟩
    by_contra hcon
    have : ‖P (k v)‖ ≤ ‖P w‖ := hmax (⟨⟨(hkm hv).1.le, (hkm hv).2.le⟩, not_lt.1 hcon⟩ : k v ∈ S)
    rw [hkP v hv] at this
    exact absurd hlt' (not_lt.2 this)

theorem frontier_ring (t : ℝ) : closure (ring t) ⊆ cring t ∧ frontier (ring t) ⊆ {u | ‖u‖ = t ∨ ‖u‖ = 1} := by
  have h1 : closure (ring t) ⊆ cring t :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) (isCompact_cring t).isClosed
  refine ⟨h1, fun z hz => ?_⟩
  rw [(isOpen_ring t).frontier_eq] at hz
  have h2 := h1 hz.1
  by_contra hcon
  rw [mem_setOf_eq, not_or] at hcon
  exact hz.2 ⟨lt_of_le_of_ne h2.1 (Ne.symm hcon.1), lt_of_le_of_ne h2.2 hcon.2⟩

/-- Minimum principle. -/
theorem min_ge (h : Edge r P) {t c : ℝ} (ht : r < t) (c0 : 0 < c) (c1 : c ≤ 1) (hm : ∀ u : ℂ, ‖u‖ = t → c ≤ ‖P u‖)
    {u : ℂ} (hu : u ∈ cring t) : c ≤ ‖P u‖ := by
  rcases hu.1.eq_or_lt with e | e
  · exact hm u e.symm
  rcases hu.2.eq_or_lt with e' | e'
  · rw [h.on_circle e']; exact c1
  have hsub : ring t ⊆ ring r := fun z hz => ⟨ht.trans hz.1, hz.2⟩
  have hd : DiffContOnCl ℂ (fun z => (P z)⁻¹) (ring t) :=
    ⟨(h.hol.mono hsub).inv fun z hz => h.ne_zero (Or.inl (hsub hz)),
      ((h.cont.mono (h.sub ht)).mono (frontier_ring t).1).inv₀ fun z hz => h.ne_zero (h.sub ht ((frontier_ring t).1 hz))⟩
  have hb : Bornology.IsBounded (ring t) := isBounded_ball.subset fun z hz => (by simpa using hz.2 : z ∈ ball (0 : ℂ) 1)
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd (C := c⁻¹) (fun z hz => by
    rw [norm_inv]
    rcases (frontier_ring t).2 hz with e | e
    · exact inv_anti₀ c0 (hm z e)
    · rw [h.on_circle e, inv_one]; exact (one_le_inv₀ c0).2 c1) (subset_closure ⟨e, e'⟩ : u ∈ closure (ring t))
  rw [norm_inv] at this
  exact (inv_le_inv₀ (norm_pos_iff.2 (h.ne_zero (h.sub ht hu))) c0).1 this

end Edge
end CriticalFK.P939
